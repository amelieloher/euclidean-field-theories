"""The running coupling: forgetting the start, and being held at a positive value."""
from style import *
b, eps = 9 / (2 * np.pi**2), 0.05; T = np.linspace(0, 250, 1200)
fig, a = plt.subplots(figsize=(8.6, 4.3))
for i, g in enumerate((0.003, 0.03, 0.11, 0.3, 1.0)):
    a.plot(T, eps / (b + (eps / g - b) * np.exp(-eps * T)), color=BLUE, lw=2, label="$\\varepsilon=0.05$, five couplings at the start" if i == 0 else None)
a.plot(T, 1 / (1 + b * T), color=SOFT, lw=1.6, ls=(0, (4, 2)), label="$\\varepsilon=0$: the critical dimension")
a.axhline(eps / b, color=ORANGE, lw=1.4); a.text(251, eps / b, " $\\frac{2\\pi^2}{9}\\varepsilon$", color=INK, va="center", fontsize=15)
a.set_yscale("log"); a.set_ylim(2.5e-3, 1.2); a.set_xlim(0, 250); a.set_xlabel("logarithm of the length"); a.set_ylabel("coupling $g_R$"); a.legend(frameon=False, fontsize=11); bare(a)
fig.tight_layout(); save(fig, "../coupling.svg")
