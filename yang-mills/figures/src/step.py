"""One exact step for one link of SU(2) with noise: the new coefficient is a mean minus a variance, and minus the variance is the least energy of the operator."""
from style import *
from scipy.special import ive
al = 8.0; th = np.linspace(1e-6, np.pi, 600); z = 2 * al * np.cos(th / 2) + 1e-12; m = ive(2, z) / ive(1, z); mp = 1 - m**2 - 3 * m / z
mean, tot = z * m / 2, z * m / 4 - mp * al**2 * np.sin(th / 2) ** 2; print("at the flat field", tot[0], "expected about", al / 2 - 3 / 8, " far away", tot[-1], "expected", -al**2 / 4)
fig, ax = plt.subplots(figsize=(8.2, 4.3)); ax.plot(th, mean, color=AQUA, label="mean second derivative"); ax.plot(th, tot - mean, color=ORANGE, label="least energy of the operator"); ax.plot(th, tot, color=BLUE, lw=3, label="their sum: the new coefficient")
ax.axhline(al, color=SOFT, lw=1.1, ls=(0, (4, 2))); ax.text(np.pi, al + 0.4, "upper bound", ha="right", color=SOFT, fontsize=11); ax.axhline(0, color=LINE, lw=0.8); ax.set_xlim(0, np.pi), ax.set_ylim(-17.5, 10.5); ax.set_xticks([0, np.pi / 2, np.pi], ["flat", "", "opposite"]); ax.set_xlabel("observed value of the link"); ax.legend(frameon=False, loc="lower left"); bare(ax); fig.tight_layout(); save(fig, "../step.svg")
