"""The exact two-scale identity for a single spin +1 or -1: averaged flux = averaged response + two error terms."""
from style import *
from scipy.linalg import solve_banded
N = 6001; e = np.linspace(-9, 9, N); d = e[1] - e[0]; tanh, lch = np.tanh(e), np.log(np.cosh(e))
grad = lambda f: np.gradient(f, d)


def slow(h, S, k):
    """Law of the observation, slow part U and fast part Y for the source h, the mobility S and the rate k."""
    w = lch - (e - h) ** 2 / (2 * S); m = np.exp(w - w.max()); m /= m.sum(); X = e - (m * e).sum()
    c = S * np.exp((w[1:] - w[:-1]) / 2) / d**2; c2 = S * np.exp((w[:-1] - w[1:]) / 2) / d**2     # (k - L) U = k X
    M = np.zeros((3, N)); M[1] = k; M[1, :-1] += c; M[1, 1:] += c2; M[0, 1:] = -c; M[2, :-1] = -c2
    U = solve_banded((1, 1), M, k * X); return m, U, X - U, (m * X * (X - U)).sum()


def terms(dr, k, hs, dR=0.02):
    SR, Sr = 1 - dR, 1 - dr; _, U, _, G = slow(0.0, SR, k); g = grad(U); out = []
    for h in hs:
        m, V, Y, Gh = slow(h, Sr, k); z = (h - (dr - dR) / (1 - dR) * e) * SR / Sr
        out.append([(m * SR * g).sum(), k * Gh, (dr - dR) * (m * grad(V) * g).sum(), -(m * Y * z * g).sum()])
    return np.array(out).T, k * G


hs, k = np.linspace(-1.5, 1.5, 121), 0.4
fig, ax = plt.subplots(1, 2, figsize=(11, 4.2), sharey=True)
for a, dr, t in zip(ax, (0.4, 0.05), ("observation at a short length", "observation at a long length")):
    (fl, re, mob, no), tot = terms(dr, k, hs * (dr if dr < 0.2 else 1) ** 0.5 * (2.2 if dr < 0.2 else 1.6)); x = np.linspace(-1, 1, len(hs))
    print("largest error of the identity:", np.abs(fl - re - mob - no).max(), " response:", tot, " mean error terms:", (mob + no)[60]); assert np.abs(fl - re - mob - no).max() < 2e-4
    a.plot(x, fl, color=ORANGE, lw=2.8, label="average flux, given the observation"); a.plot(x, re, color=BLUE, lw=2.2, label="response, given the observation")
    a.plot(x, mob, color=AQUA, lw=1.5, label="first error term: mobility"); a.plot(x, no, color=SOFT, lw=1.5, ls=(0, (4, 2)), label="second error term: motion of the observation")
    a.axhline(0, color=LINE, lw=0.8); a.set_title(t); a.set_xlabel("observation"); a.set_xticks([]); bare(a)
fig.legend(*ax[0].get_legend_handles_labels(), frameon=False, fontsize=10.5, loc="lower center", ncol=2)
fig.tight_layout(w_pad=3, rect=(0, 0.13, 1, 1)); save(fig, "../two-scale.svg")
