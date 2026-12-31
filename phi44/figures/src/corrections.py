"""Leading terms of Proposition 1.3: stiffness, mobility and diffusivity at the length R, relative to their limits."""
from style import *
l = np.linspace(1.5, 12, 300); x = l * np.log(10); q = np.log(4 / 3); fig, a = plt.subplots(figsize=(8.2, 3.7))
for y, c, t, v in ((q / 9, ORANGE, "mobility", 0.02), ((6 * q - 1) / 54, INK, "mobility × stiffness", 0.03), (-1 / 54, BLUE, "stiffness", -0.05)):
    a.plot(l, 100 * y / x, color=c, lw=2.4)
for X, Y, t in ((3.0, 0.52, "mobility"), (4.6, 0.02, "mobility × stiffness"), (3.0, -0.4, "stiffness")):
    a.text(X, Y, t, fontsize=11)
a.axhline(0, color=LINE, lw=1); a.set_xticks([2, 4, 6, 8, 10, 12], [f"$10^{{{k}}}$" for k in (2, 4, 6, 8, 10, 12)]); a.set_xlabel("length $R$"), a.set_ylabel("distance from the limit, in %"); bare(a); fig.tight_layout(); save(fig, "../corrections.svg")
