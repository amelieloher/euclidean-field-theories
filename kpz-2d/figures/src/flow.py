"""flow.svg: the inverse coupling at all radii, and the flow without a beginning in the critical window."""
from style import *

fig, (l, r) = plt.subplots(1, 2, figsize=(10.2, 4.1))
dec = np.linspace(0, 40, 400)
line = np.maximum(10 - np.log(10) * dec / (2 * np.pi), 0)
l.fill_between(dec, np.maximum(line - 0.5, 0.12), line + 0.7, color=BLUE, alpha=0.18, lw=0)
l.plot(dec, line, color=BLUE, lw=2)
star = 10 * 2 * np.pi / np.log(10)
l.axvline(star, color=SOFT, lw=1, ls=(0, (4, 2))), l.text(star + 0.6, 9.6, "$R_*$", color=SOFT)
l.text(4.6, 9.2, r"slope $-\frac{1}{2\pi}$", color=BLUE), l.text(34, 1.35, "strong\ncoupling", ha="center", color=ORANGE, fontsize=11), l.text(10, 3.2, "weak\ncoupling", ha="center", color=AQUA, fontsize=11)
l.set_xlim(0, 40), l.set_ylim(0, 10.8), l.set_yticks([0, 10], ["0", r"$\frac{1}{v}$"])
l.set_xticks([0, 10, 20, 30, 40], ["1", "$10^{10}$", "$10^{20}$", "$10^{30}$", "$10^{40}$"]), l.set_xlabel(r"radius $R/\varepsilon$"), l.set_ylabel("inverse coupling $1/g_R$")
l.set_title("$v=0.1$")
for v, c in ((0.5, AQUA), (0.25, ORANGE), (0.125, BLUE)):
    e = -2 * np.pi / v / np.log(10)
    x = np.array([e, 0])
    r.plot(x, [1 / v, 0], color=c, lw=2), r.plot([e], [1 / v], "o", color=c, ms=8), r.text(e + 0.9, 1 / v + 0.12, f"$v={v}$", color=c, fontsize=11)
r.plot([-24, 4], [24 * np.log(10) / (2 * np.pi), -4 * np.log(10) / (2 * np.pi)], color=LINE, lw=1, zorder=0), r.plot([0, 4], [0, 0], color=INK, lw=2)
r.set_xlim(-24, 4), r.set_ylim(0, 9.2), r.set_yticks([0, 2, 4, 8]), r.set_xticks([-20, -10, 0], ["$10^{-20}$", "$10^{-10}$", "1"])
r.set_xlabel("radius $R/R_*$"), r.set_title("the start of the flow moves away")
bare(l), bare(r), fig.tight_layout(), save(fig, "../flow.svg")
