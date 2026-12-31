"""zoom.png: the density e^H of the stationary height, in windows of three sizes relative to the length R_*.

The window has 256 points in all three pictures, and the noise is the same. The strength v decides the size of R_*."""
from concurrent.futures import ProcessPoolExecutor
from style import *
from kpz import KPZ, SIGMA

N = 256


def height(v):
    return KPZ(N, v, 4).run(900).smooth(6)


if __name__ == "__main__":
    vs = (0.45, 1.8, 40.0)
    with ProcessPoolExecutor(3) as ex:
        hs = list(ex.map(height, vs))
    fig, axs = plt.subplots(1, 3, figsize=(9.9, 3.75))
    for ax, v, h, name in zip(axs, vs, hs, ("far below $R_*$", "near $R_*$", "far above $R_*$")):
        m = np.exp(h - h.max())
        ax.imshow(m, cmap=HEAT, vmin=0, vmax=1, interpolation="bilinear")
        ax.set_title(name)
        empty(ax)
        q = np.sort(m.ravel())[::-1].cumsum()
        print(v, "window / R_* =", N / (2 * SIGMA * np.exp(-np.euler_gamma / 2 + 2 * np.pi / v)), "area with half of the mass", np.searchsorted(q, q[-1] / 2) / N ** 2)
    fig.subplots_adjust(left=0.01, right=0.99, top=0.9, bottom=0.01, wspace=0.03)
    save(fig, "../zoom.png")
