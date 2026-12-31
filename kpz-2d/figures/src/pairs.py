"""pairs.svg: close pairs drawn from the density m_s are more frequent than for free particles.

Dots: measured in a simulation of the stationary height, averaged over all points of observation and over time.
Lines: the first-order formula of the paper, 1 + u a, with u = u_R."""
import sys
from concurrent.futures import ProcessPoolExecutor
from style import *
from kpz import KPZ, SIGMA

N, S = 256, 256.0                                                  # side of the torus, smoothing time R^2 with R = 16
E1 = np.unique(np.round(np.geomspace(1, 22, 13)).astype(int))      # half distances


def one(job):
    v, seed = job
    k = KPZ(N, v, seed, dt=1.0).run(400)
    out = []
    for _ in range(28):
        k.run(40)
        z = np.exp(k.H - k.H.max())
        g = k.conv(1 / k.conv(z, np.exp(-k.k2 * S / 2)) ** 2, np.exp(-k.k2 * S / 4))
        row = []
        for e in E1:
            row.append(np.mean([np.mean(np.roll(z, e, ax) * np.roll(z, -e, ax) * g) for ax in (0, 1)]))
        out.append(row)
    return v, np.mean(out, axis=0)


def torus(t, x, y):
    """Heat kernel of the torus at time t, at the point (x, y)."""
    def one_dim(c):
        if t < N * N / 6:
            j = np.arange(-4, 5)
            return np.sum(np.exp(-(c + j * N) ** 2 / (2 * t))) / np.sqrt(2 * np.pi * t)
        q = 2 * np.pi * np.arange(1, 12) / N
        return (1 + 2 * np.sum(np.exp(-q ** 2 * t / 2) * np.cos(q * c))) / N
    return one_dim(x) * one_dim(y)


def first_order(d):
    """The integral of p_{2(t-s)}(d) - 4 p_{2t-s/2}(d/2) + 3 p_{2t}(0) over t > s."""
    t = np.concatenate([S + np.geomspace(1e-3, S, 240), np.geomspace(2 * S, 12 * N * N, 240)[1:]])
    f = np.array([torus(2 * (x - S) + 2 * SIGMA ** 2 * 0.5, d, 0) - 4 * torus(2 * x - S / 2, d / 2, 0) + 3 * torus(2 * x, 0, 0) for x in t])
    return float(np.sum((f[1:] + f[:-1]) / 2 * np.diff(t)))


if __name__ == "__main__":
    vs = (0.25, 0.5, 1.0)
    jobs = [(v, 10 * j + i) for i, v in enumerate(vs) for j in range(4)]
    with ProcessPoolExecutor(4) as ex:
        res = list(ex.map(one, jobs))
    d = np.geomspace(1.6, 46, 60)
    a = np.array([first_order(x) for x in d])
    fig, ax = plt.subplots(figsize=(8.2, 4.4))
    for v, c in zip(vs, (AQUA, BLUE, ORANGE)):
        r = np.array([x for w, x in res if w == v])
        u = 1 / (1 / v - (np.log(np.sqrt(S) / (2 * SIGMA)) + np.euler_gamma / 2) / (2 * np.pi))
        ax.plot(d / 16, 1 + u * a, color=c, lw=1.8)
        ax.errorbar(2 * E1 / 16, r.mean(0), r.std(0) / np.sqrt(len(r)), fmt="o", color=c, ms=5.5, lw=1.2, label=f"$v={v}$")
        print(v, "u_R =", round(u, 3), "measured", np.round(r.mean(0), 3), "formula", np.round(1 + u * np.interp(2 * E1, d, a), 3), "err", np.round(r.std(0) / np.sqrt(len(r)), 3))
    ax.axhline(1, color=SOFT, lw=1, ls=(0, (4, 2)))
    ax.text(2.85, 1.015, "free particles", ha="right", color=SOFT, fontsize=11)
    ax.set_xscale("log"), ax.set_xticks([0.125, 0.25, 0.5, 1, 2], ["1/8", "1/4", "1/2", "1", "2"]), ax.minorticks_off()
    ax.set_xlabel("distance of the two particles, in units of $R$"), ax.set_ylabel("number of pairs, relative to free particles")
    ax.legend(frameon=False)
    bare(ax), fig.tight_layout(), save(fig, "../pairs.svg")
