"""Crowd-velocity ladder bot for the pump.fun 6h paper replay.

Idea: the coins that run to completion do it in minutes on a broad crowd
of distinct buyers, not on one whale. So the bot only buys a coin while
its recent window shows many distinct buyers, buy flow dominating sell
flow, and reserves already lifted off the floor but far from completion.
It then ladders in with cap-sized adds while that crowd stays hot, and
leaves on a trailing stop, a flow reversal, a hard stop, or a time stop.
A small filler sleeve rotates tiny round trips so the 20-coin guardrail
is met even in a quiet window. Everything is deterministic: decisions
depend only on batch contents and slots, never on the clock or random.
"""

import os
import sys
from collections import deque

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "vendor"))
import makefun_bot

SOL = 1_000_000_000

# --- entry signal (recent window) ---
WINDOW_SEC = 120          # flow window length
ENTRY_MODE = "mom"        # "dip", "mom" or "both"
MIN_BUYERS = 70           # distinct buyers inside the window
MIN_NET_SOL = 5.0         # net buy flow inside the window, SOL
MIN_BUY_SELL = 6.0        # buy SOL / sell SOL inside the window
MAX_WHALE_SHARE = 0.45    # biggest single buyer share of window buys
MIN_REAL_SOL = 4.0        # real quote reserves floor
MAX_REAL_SOL = 60.0       # real quote reserves ceiling (completion ~85)
MAX_AGE_SEC = 2700        # only young coins
MIN_TRADES = 60
DIP_FRAC = 0.68           # dip entry: price at most this share of peak
DIP_MIN_PEAK_REAL = 14.0  # peak real reserves the coin must have reached

# --- sizing ---
TARGET_FRAC = 0.32        # target cost per coin, fraction of equity
TARGET_CAP_SOL = 2.5
DEPLOY_FRAC = 0.88        # max share of equity deployed at once
ADD_EVERY_SLOTS = 15      # throttle ladder adds (tx fees are per order)
ADD_MIN_GAIN = 1.03       # pyramid only while price above avg cost x this
MIN_ADD_SOL = 0.04

# --- exits ---
TRAIL_FRAC = 0.88         # sell all below this share of peak since entry
STOP_FRAC = 0.92          # sell all below this share of average cost
HARVEST_MULT = 1.35       # first harvest multiple of average cost
HARVEST_SHARE = 0.60
HARVEST2_MULT = 2.0       # second harvest multiple
HARVEST2_SHARE = 0.50
MAX_HOLD_SEC = 1800       # time stop when not running
FLOW_DEAD_BUYERS = 4      # window buyers below this = crowd gone

# --- filler sleeve (guardrail: >=20 coins, round trip >= 0.01 SOL) ---
FILLER_SOL = 0.03
FILLER_HOLD_SEC = 75
FILLER_MIN_BUYERS = 6
FILLER_MIN_REAL_SOL = 1.0


class Coin:
    __slots__ = ("mint", "created_ts", "creator", "trades", "flow",
                 "peak_price", "first_buy_price", "entry_ts", "last_add_slot",
                 "harvested", "filler", "complete", "peak_all", "peak_real",
                 "creator_sold", "last_price")

    def __init__(self, mint):
        self.mint = mint
        self.created_ts = None
        self.creator = None
        self.trades = 0
        self.flow = deque()          # (ts, user, signed_sol)
        self.peak_price = 0.0
        self.first_buy_price = 0.0
        self.entry_ts = None
        self.last_add_slot = -10**9
        self.harvested = 0
        self.filler = False
        self.complete = False
        self.peak_all = 0.0
        self.peak_real = 0.0
        self.creator_sold = 0.0
        self.last_price = 0.0


class Strategy:
    def __init__(self):
        self.coins = {}
        self.now = 0
        self.start_ts = None
        self.traded = set()          # mints we have sent a buy for
        self.pending_sell = set()

    # ---------- bookkeeping ----------
    def coin(self, mint):
        c = self.coins.get(mint)
        if c is None:
            c = self.coins[mint] = Coin(mint)
        return c

    def ingest(self, batch):
        touched = []
        for e in batch["events"]:
            kind = e["event"]
            ts = int(e.get("timestamp") or 0)
            if ts > self.now:
                self.now = ts
            if self.start_ts is None and ts:
                self.start_ts = ts
            c = self.coin(e["mint"])
            if kind == "CreateEvent":
                c.created_ts = ts
                c.creator = e.get("creator")
            elif kind == "TradeEvent":
                c.trades += 1
                sol = int(e["sol_amount"]) / SOL
                c.flow.append((ts, e["user"], sol if e["is_buy"] else -sol))
                if e["user"] == c.creator and not e["is_buy"]:
                    c.creator_sold += sol
                vt = int(e["virtual_token_reserves"])
                if vt > 0:
                    c.last_price = int(e["virtual_quote_reserves"]) / vt
                    if c.last_price > c.peak_all:
                        c.peak_all = c.last_price
                real = int(e["real_quote_reserves"]) / SOL
                if real > c.peak_real:
                    c.peak_real = real
                touched.append(c)
            else:
                c.complete = True
        # prune old flow on touched coins
        cutoff = self.now - WINDOW_SEC
        for c in touched:
            while c.flow and c.flow[0][0] < cutoff:
                c.flow.popleft()
        return touched

    def window_stats(self, c):
        buyers = {}
        buy = sell = 0.0
        for _ts, user, sol in c.flow:
            if sol > 0:
                buy += sol
                buyers[user] = buyers.get(user, 0.0) + sol
            else:
                sell -= sol
        whale = max(buyers.values()) / buy if buy > 0 and buyers else 1.0
        return len(buyers), buy, sell, whale

    @staticmethod
    def price_of(curve):
        if curve is None or curve.virtual_token_reserves <= 0:
            return 0.0
        return curve.virtual_quote_reserves / curve.virtual_token_reserves

    def equity(self, state):
        total = state.cash
        for mint, hold in state.positions.items():
            total += hold.token_amount * self.price_of(state.curves.get(mint))
        return total

    def deployed(self, state):
        return sum(h.cost_lamports for h in state.positions.values())

    # ---------- signals ----------
    def hot(self, state, c, strict=True):
        curve = state.curves.get(c.mint)
        if curve is None or c.complete or c.created_ts is None:
            return False
        real = curve.real_quote_reserves / SOL
        if not (MIN_REAL_SOL <= real <= MAX_REAL_SOL):
            return False
        if self.now - c.created_ts > MAX_AGE_SEC or c.trades < MIN_TRADES:
            return False
        buyers, buy, sell, whale = self.window_stats(c)
        need = MIN_BUYERS if strict else MIN_BUYERS * 2 // 3
        if buyers < need or buy - sell < MIN_NET_SOL:
            return False
        if buy < MIN_BUY_SELL * max(sell, 0.05):
            return False
        if whale > MAX_WHALE_SHARE:
            return False
        if ENTRY_MODE in ("dip", "both") and strict:
            price = self.price_of(curve)
            dipped = (c.peak_real >= DIP_MIN_PEAK_REAL and c.peak_all > 0
                      and price <= DIP_FRAC * c.peak_all)
            if ENTRY_MODE == "dip" and not dipped:
                return False
            if ENTRY_MODE == "both" and not dipped and real > 25.0:
                return False
        return True

    def score(self, state, c):
        buyers, buy, sell, whale = self.window_stats(c)
        real = state.curves[c.mint].real_quote_reserves / SOL
        return buyers * (buy - sell) / (1.0 + real) * (1.0 - whale)

    # ---------- main ----------
    def on_batch(self, state, batch):
        touched = self.ingest(batch)
        orders = []
        slot = batch["slot"]
        equity = max(self.equity(state), 1)
        held = set(state.positions)
        for mint in list(self.pending_sell):
            if mint not in held:
                self.pending_sell.discard(mint)

        # exits first: free slots and cash before any new buy
        for mint in sorted(held):
            c = self.coin(mint)
            curve = state.curves.get(mint)
            price = self.price_of(curve)
            hold = state.positions[mint]
            if price <= 0 or hold.token_amount <= 0:
                continue
            if price > c.peak_price:
                c.peak_price = price
            avg_cost = hold.cost_lamports / max(hold.token_amount, 1)
            age_held = self.now - (c.entry_ts or self.now)
            buyers, buy, sell, _w = self.window_stats(c)
            sell_all = False
            if c.filler and age_held >= FILLER_HOLD_SEC:
                sell_all = True
            elif price < STOP_FRAC * avg_cost and age_held > 20:
                sell_all = True
            elif c.peak_price > 0 and price < TRAIL_FRAC * c.peak_price \
                    and price < 1.6 * avg_cost:
                sell_all = True
            elif age_held > MAX_HOLD_SEC and price < 1.8 * avg_cost:
                sell_all = True
            elif age_held > 240 and buyers <= FLOW_DEAD_BUYERS \
                    and price < 1.3 * avg_cost:
                sell_all = True
            if sell_all and mint not in self.pending_sell:
                orders.append({"side": "sell", "mint": mint,
                               "token_amount": hold.token_amount,
                               "max_slippage_bps": 2500})
                self.pending_sell.add(mint)
                continue
            stage = 0
            if c.harvested == 0 and price >= HARVEST_MULT * avg_cost:
                stage, share = 1, HARVEST_SHARE
            elif c.harvested == 1 and price >= HARVEST2_MULT * avg_cost:
                stage, share = 2, HARVEST2_SHARE
            if stage and not c.filler and mint not in self.pending_sell:
                amount = int(hold.token_amount * share)
                if amount > 0:
                    orders.append({"side": "sell", "mint": mint,
                                   "token_amount": amount,
                                   "max_slippage_bps": 2500})
                    c.harvested = stage

        # ladder adds on held hot coins, throttled by slot
        free_cash = state.free_cash_lamports()
        for mint in sorted(held):
            if mint in self.pending_sell:
                continue
            c = self.coin(mint)
            if c.filler or slot - c.last_add_slot < ADD_EVERY_SLOTS:
                continue
            hold = state.positions[mint]
            target = min(TARGET_CAP_SOL * SOL, TARGET_FRAC * equity)
            if hold.cost_lamports >= target:
                continue
            if self.deployed(state) > DEPLOY_FRAC * equity:
                break
            price = self.price_of(state.curves.get(mint))
            avg_cost = hold.cost_lamports / max(hold.token_amount, 1)
            if price < ADD_MIN_GAIN * avg_cost:
                continue
            if not self.hot(state, c, strict=False):
                continue
            cap = state.max_buy_lamports(mint)
            amount = int(min(cap, target - hold.cost_lamports,
                             max(free_cash - SOL // 5, 0)))
            if amount >= MIN_ADD_SOL * SOL:
                orders.append({"side": "buy", "mint": mint,
                               "quote_lamports": amount,
                               "max_slippage_bps": 2000})
                c.last_add_slot = slot
                free_cash -= amount

        # new entries from touched coins, best score first
        slots_free = 5 - state.committed_position_count()
        if slots_free > 0 and self.deployed(state) < DEPLOY_FRAC * equity:
            cands = [c for c in touched
                     if c.mint not in held and c.mint not in self.pending_sell
                     and self.hot(state, c)]
            # de-duplicate while keeping order, then rank
            seen, uniq = set(), []
            for c in cands:
                if c.mint not in seen:
                    seen.add(c.mint)
                    uniq.append(c)
            uniq.sort(key=lambda c: -self.score(state, c))
            for c in uniq[:slots_free]:
                cap = state.max_buy_lamports(c.mint)
                target = min(TARGET_CAP_SOL * SOL, TARGET_FRAC * equity)
                amount = int(min(cap, target, max(free_cash - SOL // 5, 0)))
                if amount < MIN_ADD_SOL * SOL:
                    continue
                orders.append({"side": "buy", "mint": c.mint,
                               "quote_lamports": amount,
                               "max_slippage_bps": 2000})
                c.entry_ts = self.now
                c.filler = False
                c.harvested = 0
                c.peak_price = self.price_of(state.curves.get(c.mint))
                c.last_add_slot = slot
                self.traded.add(c.mint)
                free_cash -= amount
                slots_free -= 1

        # filler sleeve: keep distinct-coin pace for the guardrail
        if slots_free > 0 and self.start_ts:
            elapsed_h = (self.now - self.start_ts) / 3600.0
            pace_need = int(4 + elapsed_h * 4)
            if len(self.traded) < pace_need:
                for c in touched:
                    if c.mint in held or c.mint in self.traded or c.complete:
                        continue
                    curve = state.curves.get(c.mint)
                    if curve is None:
                        continue
                    if curve.real_quote_reserves < FILLER_MIN_REAL_SOL * SOL:
                        continue
                    buyers, buy, sell, _w = self.window_stats(c)
                    if buyers < FILLER_MIN_BUYERS or buy <= sell:
                        continue
                    cap = state.max_buy_lamports(c.mint)
                    amount = int(min(cap, FILLER_SOL * SOL))
                    if amount < 12_000_000:   # stay above 0.01 SOL round trip
                        continue
                    orders.append({"side": "buy", "mint": c.mint,
                                   "quote_lamports": amount,
                                   "max_slippage_bps": 1500})
                    c.entry_ts = self.now
                    c.filler = True
                    c.peak_price = self.price_of(curve)
                    self.traded.add(c.mint)
                    break

        return orders[:16]


_strategy = Strategy()


def on_batch(state, batch):
    return _strategy.on_batch(state, batch)


if __name__ == "__main__":
    makefun_bot.run(on_batch)
