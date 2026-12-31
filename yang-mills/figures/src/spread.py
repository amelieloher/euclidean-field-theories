"""The best fine field for a given average, in the linear model: a field in the direction 2 which depends on x_1 only, and whose average after j steps is concentrated at one place."""
from style import *
from numpy import pi
r, b = 4, 3; N = 2**17; p = (np.arange(N) + 0.5) * 2 * pi / N - pi


def K(m, t):
    G = 0 * t
    for j in range(m + 1):
        l = b**j; last = j == m
        for z in range(l): q = (t + 2 * pi * z) / l; h = (np.sin(t / 2) / (l * np.sin(q / 2))) ** (2 * r) / l**2; G = G + (h / (4 * np.sin(q / 2) ** 2) if last else h)
    return 1 / G


fig, ax = plt.subplots(1, 2, figsize=(11, 4), gridspec_kw={"width_ratios": [1.35, 1]}); cols = [SOFT, ORANGE, AQUA, BLUE]; A, C = [], []
for j in range(4):
    l = b**j; t = (l * p + pi) % (2 * pi) - pi; f = K(j, t) * (np.sin(l * p / 2) / (l * np.sin(p / 2))) ** r / (4 * np.sin(p / 2) ** 2) / l**2; x = np.arange(-5 * l, 5 * l + 1); a = np.array([(f * np.cos(p * y)).mean() for y in x]); A.append(np.abs(a).max()), C.append(np.abs(np.diff(a)).max())
    ax[0].plot(x / l, l * a, "o-", color=cols[j], lw=1.8, ms=5 if j < 2 else 2, label="%d step%s" % (j, "" if j == 1 else "s"))
print("values", A, "differences", C); L = b ** np.arange(4.0); ax[0].set_title("best fine field, in the units of the coarse one"); ax[0].set_xlabel("position, in blocks"); ax[0].legend(frameon=False); ax[0].set_xlim(-4, 4)
ax[1].loglog(L, A, "o-", color=BLUE, ms=7, label="its size"); ax[1].loglog(L, C, "o-", color=ORANGE, ms=7, label="its curl"); ax[1].plot(L, A[-1] * L[-1] / L, color=INK, lw=0.8, ls=(0, (3, 3))); ax[1].plot(L, C[-1] * L[-1] ** 2 / L**2, color=INK, lw=0.8, ls=(0, (3, 3))); ax[1].set_xticks(L, ["1", "3", "9", "27"]); ax[1].minorticks_off(); ax[1].set_xlabel("side of the block"), ax[1].set_title("size and curl"); ax[1].legend(frameon=False)
[bare(a) for a in ax]; fig.tight_layout(w_pad=3); save(fig, "../spread.svg")
