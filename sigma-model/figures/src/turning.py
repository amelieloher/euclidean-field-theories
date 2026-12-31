"""The Langevin dynamics of the O(3) model on a torus of side 128 at beta = 1.8: one spin, and the averages over squares of side 8 and 32. About half a minute."""
from style import *
from spins import equilibrium
n, beta = 128, 1.8; dt = np.float32(0.02 / beta); q = equilibrium(n, beta, 200, 4).astype(np.float32); r = np.random.default_rng(1); F, every = 150, 24; tr = []
for f in range(F * every):
    if f % every == 0: tr.append([q[40, 40], q[36:44, 36:44].mean((0, 1)), q[24:56, 24:56].mean((0, 1))])
    q = q + dt * beta * (np.roll(q, 1, 0) + np.roll(q, -1, 0) + np.roll(q, 1, 1) + np.roll(q, -1, 1)) + np.sqrt(2 * dt) * r.standard_normal(q.shape, dtype=np.float32); q /= np.sqrt((q * q).sum(-1, keepdims=True))      # Euler step, then back to the sphere
tr = np.array(tr); print("energy per bond", (q * np.roll(q, -1, 0)).sum(-1).mean(), "total time", F * every * dt); u, z = np.meshgrid(np.linspace(0, 2 * np.pi, 49), np.linspace(-0.96, 0.96, 9)); w = np.sqrt(1 - z**2); ims = []
for f in range(1, F):
    fig = plt.figure(figsize=(9.6, 3.7))
    for i, (c, t) in enumerate(((ORANGE, "one spin"), (AQUA, "average over a square of side 8"), (BLUE, "average over a square of side 32"))):
        a = fig.add_axes((0.005 + 0.33 * i, 0.0, 0.33, 0.9), projection="3d"); a.plot_wireframe(w * np.cos(u), w * np.sin(u), z, color=LINE, lw=0.4, rcount=9, ccount=12); m = tr[: f + 1, i]
        a.plot(*m.T, color=c, lw=0.7, alpha=0.45); a.plot(*m[-14:].T, color=c, lw=2); a.plot(*np.c_[np.zeros(3), m[-1]], color=INK, lw=2.4); a.scatter(*m[-1], color=INK, s=16, depthshade=False)
        a.set_axis_off(), a.view_init(18, 35), a.set_box_aspect((1, 1, 1), zoom=1.38); [g(-1, 1) for g in (a.set_xlim, a.set_ylim, a.set_zlim)]; fig.text(0.17 + 0.33 * i, 0.92, t, ha="center", fontsize=12)
    ims.append(frame(fig))
gif(ims, "../turning.gif", 70, last=1800, colors=160)
