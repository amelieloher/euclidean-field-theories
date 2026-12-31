"""For n = 3 the field can wrap around the sphere inside a small disk. Left: such a field. Right: its energy on the lattice for growing sizes."""
from style import *
prof = lambda x, y, t: np.stack([2 * t * x, 2 * t * y, x**2 + y**2 - t**2], -1) / (x**2 + y**2 + t**2)[..., None]


def energy(t, M):
    x = np.arange(-M, M) + 0.5; X, Y = np.meshgrid(x, x, indexing="ij"); p = X**2 + Y**2 + t * t; return (2 * t * t / (p[1:] * p[:-1])).sum() + (2 * t * t / (p[:, 1:] * p[:, :-1])).sum()


fig, ax = plt.subplots(1, 2, figsize=(11, 4.4), gridspec_kw={"width_ratios": [1, 1.25]}); a = ax[0]; M = 9; x = np.arange(-M, M) + 0.5; X, Y = np.meshgrid(x, x); q = prof(X, Y, 3.2)
im = a.quiver(X - q[..., 0] * 0.42, Y - q[..., 1] * 0.42, q[..., 0], q[..., 1], q[..., 2], cmap=FIELD.reversed(), scale=1.15, scale_units="xy", width=0.0062, headwidth=4.2, clim=(-1, 1)); a.set_aspect("equal"), empty(a), a.set_title("a field which wraps around the sphere")
c = fig.colorbar(im, ax=a, shrink=0.75, ticks=[-1, 0, 1], pad=0.02); c.ax.set_yticklabels(["down", "0", "up"]); c.outline.set_visible(False)
t = np.geomspace(0.2, 24, 40); E = [energy(s, int(60 * max(s, 1))) for s in t]; tail = [2 * (np.pi + 2) * s * s / int(60 * max(s, 1)) ** 2 for s in t]; E = np.array(E) + tail; print(np.round(E[-5:] / (4 * np.pi), 4), (E < 4 * np.pi).all())
a = ax[1]; a.semilogx(t, E, color=ORANGE, lw=2.6); a.axhline(4 * np.pi, color=INK, lw=1.2, ls=(0, (4, 2))); a.text(0.21, 4 * np.pi + 0.25, r"$4\pi$", fontsize=14); a.set_ylim(0, 14.2), a.set_xlim(0.2, 24); a.set_xticks([0.2, 1, 5, 20], ["0.2", "1", "5", "20"]); a.set_xlabel("size of the bubble, in lattice units"), a.set_title(r"its energy, divided by $\beta$"); bare(a)
fig.tight_layout(w_pad=3); save(fig, "../bubble.svg")
