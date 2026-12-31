"""The remaining stiffness B(r), and the three quantities which it determines, for n = 3, 4, 6."""
from style import *
beta = 12.0; Phi = lambda b: 2 * np.pi * b - np.log(b)
b = np.linspace(0.6, beta, 4000)
fig, ax = plt.subplots(1, 3, figsize=(11, 3.9), sharey=True)
for a, n in zip(ax, (3, 4, 6)):
    x = (Phi(beta) - Phi(b)) / Phi(beta); t = b / beta; ok = b > 2                                     # x = log r / log r_beta
    for y, c, l in ((t, ORANGE, "cost of a rotation"), (t ** ((n - 1) / (n - 2)), AQUA, "squared length of the mean spin"), (t ** (1 / (n - 2)), BLUE, "mobility")):
        a.plot(x[ok], y[ok], color=c, lw=4.5 if n == 3 and c == ORANGE else 2.2, label=l); a.plot(x[~ok], y[~ok], color=c, lw=1.2, ls=(0, (2, 2)))
    a.set_title("$n=%d$" % n); a.set_xlim(0, 1.02), a.set_ylim(0, 1.03); a.set_xticks([0, 0.5, 1], ["$1$", r"$\sqrt{r_\beta}$", r"$r_\beta$"]); a.set_yticks([0, 0.5, 1]); a.set_xlabel("length $r$ (logarithmic scale)"); bare(a)
fig.legend(*ax[1].get_legend_handles_labels(), frameon=False, fontsize=11, loc="lower center", ncol=3)
fig.tight_layout(w_pad=2, rect=(0, 0.08, 1, 1)); save(fig, "../flow.svg")
