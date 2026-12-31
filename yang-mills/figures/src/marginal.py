"""The quadratic form of a free field after m averages, for a field in the direction 2 which depends on x_1 only. Block side 3, smoothing of order 4."""
from style import *
r, b = 4, 3; t = np.linspace(1e-3, np.pi, 500)


def K(m):
    ratio = lambda l: np.array([np.sin(t / 2) / (l * np.sin((t + 2 * np.pi * z) / (2 * l))) for z in range(l)]) ** (2 * r); l = b**m
    G = sum((ratio(b**j).sum(0) / b ** (2 * j) for j in range(m)), 0 * t) + (ratio(l) / (4 * np.sin((t + 2 * np.pi * np.arange(l)[:, None]) / (2 * l)) ** 2)).sum(0) / l**2; return 1 / G


fig, ax = plt.subplots(1, 2, figsize=(11, 4.1)); cols = [SOFT, ORANGE, "#c0508f", AQUA, BLUE]
for m in range(5): k = K(m); print(m, k[0] / t[0] ** 2, k[-1]); ax[0].plot(t, k, color=cols[m], lw=2.2, label="no average" if m == 0 else "%d averages" % m if m > 1 else "1 average"); ax[1].plot(t, k / t**2, color=cols[m], lw=2.2)
for a, s in zip(ax, ("energy of a wave", "the same, divided by the square of the wave number")): a.set_title(s); a.set_xlim(0, np.pi), a.set_ylim(0, None); a.set_xticks([0, np.pi / 2, np.pi], ["0", r"$\pi/2$", r"$\pi$"]); a.set_xlabel("wave number"); bare(a)
ax[0].legend(frameon=False); fig.tight_layout(w_pad=3); save(fig, "../marginal.svg")
