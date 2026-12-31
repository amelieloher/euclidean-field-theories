"""Averages of the spins of the O(3) model over larger and larger squares. A cluster simulation on a torus of side 512 at beta = 1.8. About one minute."""
from style import *
from spins import equilibrium
from scipy.ndimage import uniform_filter1d
n, beta, P = 512, 1.8, 36; q = equilibrium(n, beta, 260, 5)
print("energy per bond", (q * np.roll(q, -1, 0)).sum(-1).mean())


ANCHOR = np.array([[int(c[i : i + 2], 16) / 255 for i in (1, 3, 5)] for c in (ORANGE, AQUA, "#f7d9a0", BLUE, "#c0508f", "#1c2a55", "#ececef")])


def col(w):                                                                    # the color shows the direction and fades with the length
    p = np.concatenate([np.maximum(w, 0) ** 2, np.maximum(-w, 0) ** 2], axis=-1); return np.clip(np.concatenate([p, np.maximum(1 - p.sum(-1, keepdims=True), 0)], axis=-1) @ ANCHOR, 0, 1)


def mean(R):                                                                   # averages over squares of side R, linear in R between integers
    lo, hi = int(np.floor(R)), int(np.ceil(R)); f = lambda k: uniform_filter1d(uniform_filter1d(q, k, axis=0, mode="wrap"), k, axis=1, mode="wrap")
    return f(lo) if lo == hi else (hi - R) * f(lo) + (R - lo) * f(hi)


Rs = 2 ** np.linspace(0, np.log2(n / P), 12); ims = []; L2 = []
for R in Rs:
    m = mean(R); L2.append((m**2).sum(-1).mean()); g = (np.arange(P) * R).astype(int) % n; v = m[np.ix_(g, g)]; print("side %.1f" % R, "mean square length %.3f" % L2[-1])
    fig = plt.figure(figsize=(9.6, 4.9)); a = fig.add_axes((0.02, 0.05, 0.44, 0.86))
    a.imshow(col(v), interpolation="nearest"); empty(a); a.set_title("averages over squares of side %.0f" % R)
    b = fig.add_axes((0.48, 0.0, 0.52, 1.0), projection="3d"); w = v.reshape(-1, 3); b.scatter(*w.T, c=col(w), s=10, depthshade=False, linewidths=0)
    u, z = np.meshgrid(np.linspace(0, 2 * np.pi, 49), np.linspace(-0.96, 0.96, 9)); rho = np.sqrt(1 - z**2); b.plot_wireframe(rho * np.cos(u), rho * np.sin(u), z, color=LINE, lw=0.4, rcount=9, ccount=12)
    b.set_axis_off(), b.set_box_aspect((1, 1, 1), zoom=1.3), b.view_init(18, 35); [f(-1, 1) for f in (b.set_xlim, b.set_ylim, b.set_zlim)]; fig.text(0.74, 0.93, "the same averages as vectors in the unit ball", ha="center", fontsize=12.5)
    ims.append(frame(fig))
gif(ims + ims[-2:0:-1], "../blocks.gif", [1500] + [330] * (len(ims) - 2) + [1700] + [200] * (len(ims) - 2), colors=200, ref=0)
