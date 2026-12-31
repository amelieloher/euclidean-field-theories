"""The running couplings of the five theories, leading order (for KPZ and beyond the exit radius: schematic, marked in the figure)."""
from style import *
fig, ax = plt.subplots(1, 5, figsize=(14.4, 3.5))
B4 = 9 / (8 * np.pi**2)
x = np.linspace(0, 60, 400)
for g in (0.25, 0.5, 1.0):
    ax[0].plot(x, 1 / (1 / g + B4 * x), color=BLUE)
ax[0].plot(x[40:], 1 / (B4 * x[40:]), color=SOFT, lw=1.3, ls=(0, (4, 3)))
ax[0].set_title("$\\varphi^4$ in dimension four"), ax[0].set_ylim(0, 1.15), ax[0].text(59, 0.62, "tends to zero,\nlike $1/\\log R$", ha="right", color=SOFT, fontsize=10.5)
eps, b3 = 0.2, 9 / (2 * np.pi**2)
x = np.linspace(0, 45, 400)
for g in (0.03, 0.12, 0.8, 1.4):
    ax[1].plot(x, eps / (b3 + (eps / g - b3) * np.exp(-eps * x)), color=BLUE)
ax[1].axhline(eps / b3, color=ORANGE, lw=1.6, ls=(0, (4, 3))), ax[1].text(44, eps / b3 + 0.05, "fixed point", ha="right", color=INK, fontsize=10.5)
ax[1].set_title("long-range $\\varphi^4$"), ax[1].set_ylim(0, 1.45)
for a, t, c in ((ax[2], "$O(n)$ in dimension two", 0.5), (ax[3], "Yang–Mills in dimension four", 0.5), (ax[4], "KPZ in dimension two", 0.5)):
    X = 20.0
    x = np.linspace(0, X - 1.7, 300)
    g = 1 / (X - x)
    a.plot(x, g, color=BLUE)
    a.axvline(X, color=ORANGE, lw=1.4, ls=(0, (4, 3)))
    a.set_title(t), a.set_ylim(0, 0.95), a.set_xlim(0, 30)
    if "KPZ" in t:
        u = np.linspace(0, 1, 60)
        y = np.linspace(X - 1.7, 30, 80)
        a.set_xlim(0, 33)
        a.fill_between(np.linspace(X - 1.7, 33, 80), 0.42, 0.78, color=BLUE, alpha=0.16, lw=0)
        a.text(26.8, 0.6, "stays of\norder one", ha="center", va="center", fontsize=10.5, color=INK)
    else:
        a.text(20.8, 0.58, "correlation\nlength" if "O(n)" in t else "end of the\nweak regime", fontsize=10.5, color=INK, va="center")
for a in ax:
    bare(a), a.set_xticks([]), a.set_yticks([0]), a.set_xlabel("$\\log R$")
ax[0].set_ylabel("coupling at the length $R$")
fig.tight_layout(w_pad=1.4)
save(fig, "../flows.svg")

