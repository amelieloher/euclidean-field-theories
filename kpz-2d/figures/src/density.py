"""density.gif: the density m_s for growing smoothing times s, and pairs of points drawn from it."""
from style import *
from kpz import KPZ

N = 256
k = KPZ(N, 1.5, 3).run(1200)
x = np.arange(N) - N // 2
r2 = x[:, None] ** 2 + x[None, :] ** 2
H = k.H
ims = []
for s in np.geomspace(12, 1500, 40):
    m = np.exp(-r2 / (2 * s) + H - H.max())
    m /= m.sum()
    fig, axs = plt.subplots(1, 2, figsize=(8.6, 4.55))
    axs[0].imshow(H, cmap=FIELD, vmin=-3 * H.std(), vmax=3 * H.std(), interpolation="bilinear")
    axs[1].imshow(np.sqrt(m / m.max()), cmap=HEAT, vmin=0, vmax=1, interpolation="bilinear")
    for ax, t, c in zip(axs, ("the height", "the density"), (INK, "white")):
        ax.add_patch(plt.Circle((N / 2, N / 2), np.sqrt(2 * s), fill=False, color=c, lw=1.3))
        ax.set_title(t)
        empty(ax)
    fig.subplots_adjust(left=0.01, right=0.99, top=0.92, bottom=0.01, wspace=0.03)
    ims.append(frame(fig))
gif(ims, "../density.gif", 110, last=2000, colors=160, ref=len(ims) // 2)
