"""Why the coupling grows. The fluctuations in a uniform magnetic field, to second order in the field: magnetic moment 4, orbital motion -1/3."""
from style import *
fig, ax = plt.subplots(1, 2, figsize=(11, 4.2), gridspec_kw={"width_ratios": [1, 1.15]}); a = ax[0]
for i, (s, c, t) in enumerate(((0, SOFT, "no spin"), (2, BLUE, "spin against\nthe field"), (-2, ORANGE, "spin along\nthe field"))):
    for n in range(4): a.plot([i - 0.32, i + 0.32], [2 * n + 1 + s] * 2, color=c, lw=3)
    a.text(i, -2.35, t, ha="center", va="top", fontsize=11)
a.axhline(0, color=INK, lw=1, ls=(0, (4, 2))); a.set_ylim(-2, 9.6), a.set_xlim(-0.6, 2.6); a.set_xticks([]), a.set_yticks([0]); a.set_title("energy levels in a magnetic field"); bare(a); a.spines["bottom"].set_visible(False)
a = ax[1]; u = np.linspace(1e-6, 0.75, 300); orb, mom = 2 * u / np.sinh(u) - 2, 2 * u * (np.cosh(2 * u) - 1) / np.sinh(u); print("coefficients", (orb / u**2)[1], (mom / u**2)[1])
a.plot(u, mom, color=ORANGE, label=r"magnetic moment, $4u^2$"); a.plot(u, orb, color=SOFT, label=r"orbital motion, $-\frac{1}{3}u^2$"); a.plot(u, mom + orb, color=BLUE, lw=3, label=r"sum, $\frac{11}{3}u^2$"); a.axhline(0, color=LINE, lw=0.8)
for k in (4, -1 / 3, 11 / 3): a.plot(u, k * u * u, color=INK, lw=0.8, ls=(0, (2, 2)))
a.set_xlim(0, 0.75), a.set_ylim(-0.4, 2.6); a.set_yticks([0, 1, 2]), a.set_xticks([0, 0.25, 0.5, 0.75]); a.set_xlabel("strength $u$ of the magnetic field"), a.set_title("change of the fluctuations"); a.legend(frameon=False, loc="upper left"); bare(a); fig.tight_layout(w_pad=3, rect=(0, 0.06, 1, 1)); save(fig, "../landau.svg")
