"""M140. Replay Q1 on common nodes, optionally comparing with the original model."""
import argparse
from bisect import bisect_right
from decimal import Decimal as D, getcontext
from functools import cache
import json
from math import ceil
from pathlib import Path
import sys

getcontext().prec = 45
UP, DOWN, V = D(".022"), D(".014"), D("1.3")
H = [D(".2") / (2**i) for i in range(5)]
X0 = 25 - V * (D(143) / 148).ln() / UP
STOP = (D("635.5") - X0) / V
# Consecutive equal-temperature zones coalesced. No entry jump after clock start.
KNOTS = [D(x) for x in ("197.5", "202.5", "233", "238", "268.5", "273.5", "339.5", "344.5")]
TIMES = [D(0)] + [(x - X0) / V for x in KNOTS] + [STOP + H[0]]
ENV = [173, 173, 198, 198, 230, 230, 257, 257, 25, 25]
SLOPE = [(b - a) * V / (y - x) for x, y, a, b in
         zip([X0] + KNOTS, KNOTS + [D("636")], ENV, ENV[1:])]
P = max(map(abs, SLOPE))
J = sum(abs(a - b) for a, b in zip(SLOPE, SLOPE[1:]))
B_ENV, B_SWITCH = UP * J / 8, (UP - DOWN) * P / 2
B_PAIR = B_ENV + D("1.25") * B_SWITCH
C = H[0] * B_PAIR
LOG_VALUE = D("0.00200209790983763")


@cache
def decay(k, h):
    return (-k * h).exp()


def advance(temp, env, slope, h, split):
    """Integrate the gap d = E-T, d' = slope-k*d. Optional event at d=0."""
    d = env - temp
    k = UP if d > 0 else DOWN
    q = slope / k
    end = q + (d - q) * decay(k, h)
    event = None
    if split and d > 0 > end:
        event = (1 - d / q).ln() / k
        end = slope / DOWN * (1 - decay(DOWN, h - event))
    return env + slope * h - end, event


def grid(h):
    """X freezes k. Y uses the same chord as X and splits at the sign change."""
    x, y = [D(30)], [D(30)]
    a = D(ENV[0])
    changes = []
    for i in range(1, ceil(STOP / h) + 1):
        t = i * h
        j = bisect_right(TIMES, t) - 1
        b = ENV[j] + SLOPE[j] * (t - TIMES[j])
        slope = (b - a) / h
        x.append(advance(x[-1], a, slope, h, False)[0])
        y.append(advance(y[-1], a, slope, h, True)[0])
        if a > x[-2] and b <= x[-1]:
            changes.append((i - 1) * h)
        a = b
    if len(changes) != 1:
        raise ValueError("Q1 requires exactly one switch")
    return x, y, changes[0]


def reference():
    """True ambient knots and analytic switch, independent of sampling grid."""
    temp = D(30)
    for start, stop, a, slope in zip(TIMES, TIMES[1:], ENV, SLOPE):
        at_left = temp
        temp, event = advance(temp, a, slope, stop - start, True)
        if event is not None:
            peak_time = start + event
            peak = a + slope * event
            sample_errors = []
            for h in H[:-1]:
                left = (peak_time // h) * h
                if not start <= left < left + h <= stop:
                    raise ValueError("Peak-adjacent nodes straddle an ambient knot")
                samples = [advance(at_left, a, slope, t - start, True)[0]
                           for t in (left, left + h)]
                sample_errors.append(peak - max(samples))
            return peak_time, peak, sample_errors
    raise ValueError("Missing peak")


def event_grid(h):
    """Control: split at both the physical knots and the exact sign change."""
    states = [D(30)]
    j = 0
    for i in range(ceil(STOP / h)):
        t, stop = i * h, (i + 1) * h
        temp = states[-1]
        while t < stop:
            end = min(stop, TIMES[j + 1])
            a = ENV[j] + SLOPE[j] * (t - TIMES[j])
            temp = advance(temp, a, SLOPE[j], end - t, True)[0]
            t = end
            if t == TIMES[j + 1]:
                j += 1
        states.append(temp)
    return states


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Original lesson 2 directory")
    source = parser.parse_args().source
    data = [grid(h) for h in H]
    controls = [event_grid(h) for h in H]
    t_peak, peak, errors = reference()
    out = dict(precision=getcontext().prec, P=P, J=J, B_env=B_ENV, B_switch=B_SWITCH,
               B_pair=B_PAIR, C=C, peak_time=t_peak, peak=peak, rows=[])
    if source:
        import numpy as np
        sys.dont_write_bytecode = True
        sys.path.insert(0, str(source / "code"))
        import model
        if Path(model.__file__).resolve() != (source / "code/model.py").resolve():
            raise ValueError("Unexpected model")
        logged = json.loads((source / "results/log.json").read_text(encoding="utf-8"),
                            parse_float=D)["step_check_maxdiff"]
        if logged != LOG_VALUE:
            raise ValueError("Different original log")
        temps = model.default_temps(173, 198, 230, 257)
        old = [model.simulate(temps, 78, .022, .014, dt=float(h)) for h in H]
        residuals = []
        for (_, values, _), (x, _, _) in zip(old, data):
            if len(values) != len(x):
                raise ValueError("Different grid sizes")
            residuals.append(float(np.max(np.abs(values - np.array(x, dtype=float)))))
        if not max(residuals) < 1e-8:
            raise ArithmeticError("Original and decimal trajectories disagree")
        out["original"] = dict(numpy=np.__version__, python=sys.version.split()[0],
                               logged=logged, max_node_discrepancy=residuals)
    for r, h in enumerate(H[:-1]):
        x, y, switch = data[r]
        u, v, fine_switch = data[r + 1]
        n = min(len(x), (len(u) + 1) // 2)
        i = max(range(n), key=lambda j: abs(x[j] - u[2*j]))
        diff = x[i] - u[2*i]
        chord = y[i] - v[2*i]
        frozen = (x[i] - y[i]) - (u[2*i] - v[2*i])
        control = max(abs(a-b) for a,b in zip(controls[r], controls[r+1][::2]))
        if not (control < D("1e-36") and
                abs(peak - max(controls[r]) - errors[r]) < D("1e-36") and
                abs(chord + frozen - diff) < D("1e-38") and
                max(abs(y[j] - v[2*j]) for j in range(n)) <= B_ENV * h*h and
                max(abs(a - b) for a, b in zip(x, y)) <= B_SWITCH * h*h and
                max(abs(a - b) for a, b in zip(u, v)) <= B_SWITCH * (h/2)**2 and
                abs(diff) <= B_PAIR*h*h <= C*h and 0 <= errors[r] <= UP*232*h):
            raise ArithmeticError("Q1 bound or signed decomposition failed")
        if h == D(".1") and abs(abs(diff) - LOG_VALUE) >= D("1e-8"):
            raise ArithmeticError("Historical observation mismatch")
        row = dict(h=h, h_fine=h/2, n=n, index=i, t=i*h, switch_left=switch,
                   fine_switch_left=fine_switch, coarse=x[i], fine=u[2*i],
                   maxdiff=abs(diff), chord_signed=chord, frozen_signed=frozen,
                   local_bound=B_PAIR*h*h, linear_bound=C*h, pure_peak_error=errors[r],
                   pure_peak_bound=UP*232*h, control_maxdiff=control)
        if source:
            t, t1, _ = old[r]
            s, t2, _ = old[r+1]
            if not np.array_equal(t[:n], s[::2][:n]):
                raise ValueError("Unmatched timestamps")
            delta = np.abs(t1[:n] - t2[::2][:n])
            value = float(np.max(delta))
            if (int(np.argmax(delta)) != i or not value <= float(C*h) or
                    (h == D(".1") and abs(value - float(logged)) > 1e-8)):
                raise ArithmeticError("Original comparison failed")
            row["original_maxdiff"] = value
        out["rows"].append(row)
    print(json.dumps(out, default=str, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
