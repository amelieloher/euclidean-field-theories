"""The integral over one shell of distances which gives the second coefficient, for three cutoffs: the integrands differ, the integrals do not."""
from style import *
from numpy.polynomial import polynomial as pl
from math import comb
s = np.linspace(0, np.log(2), 4001); u = np.exp(2 * s); x = (4 - u) / 3; fig, ax = plt.subplots(1, 2, figsize=(11, 4))
for n, c in ((3, ORANGE), (6, AQUA), (12, BLUE)):
    p = np.zeros(2 * n + 2); p[n + 1 :] = [comb(n + k, k) * comb(2 * n + 1, n - k) * (-1) ** k for k in range(n + 1)]; d1, d2 = pl.polyval(x, pl.polyder(p)) * (-1 / 3), pl.polyval(x, pl.polyder(p, 2)) / 9     # smoothstep in u
    f = u * d1 * (2 * s + 13 / 3) + u**2 * d2 * (2 * s + 0.5); F = np.r_[0, np.cumsum((f[1:] + f[:-1]) / 2 * np.diff(s))]; print(n, F[-1], -17 / 12)
    ax[0].plot(np.exp(s), f, color=c), ax[1].plot(np.exp(s), F, color=c)
ax[1].axhline(-17 / 12, color=INK, lw=1.2, ls=(0, (4, 2))); ax[1].text(1.02, -17 / 12 - 0.09, r"$-\frac{17}{12}$", va="top", fontsize=15)
for a, t in zip(ax, ("contribution of each distance", "sum up to this distance")): a.set_title(t); a.set_xlim(1, 2); a.set_xticks([1, 1.5, 2], ["$R$", "$1.5R$", "$2R$"]); a.set_xlabel("distance"); a.axhline(0, color=LINE, lw=0.8); bare(a)
fig.tight_layout(w_pad=3); save(fig, "../universal.svg")
