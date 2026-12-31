"""Which part of a rotation must be kept. Left: it moves the observed spin. Middle: it fixes the observed spin. Right: the part which is kept in one group of steps."""
from style import *
fig = plt.figure(figsize=(11, 4)); e = np.array([0, 0, 1.0]); th = np.linspace(0, 2 * np.pi, 200); r = np.random.default_rng(2)
R = lambda ax, t: np.eye(3) * np.cos(t) + np.sin(t) * np.cross(np.eye(3), -np.array(ax)) + (1 - np.cos(t)) * np.outer(ax, ax)
q = r.standard_normal((40, 3)) * [0.42, 0.42, 0] + e; q /= np.linalg.norm(q, axis=1, keepdims=True)
for i, (ax, t) in enumerate((((1.0, 0, 0), "this part moves the observed spin:\nkeep it"), ((0, 0, 1.0), "this part fixes the observed spin:\ngradients do not see it"))):
    a = fig.add_axes((0.0 + 0.3 * i, 0.0, 0.31, 0.86), projection="3d"); u, z = np.meshgrid(np.linspace(0, 2 * np.pi, 49), np.linspace(-0.96, 0.96, 9)); w = np.sqrt(1 - z**2)
    a.plot_wireframe(w * np.cos(u), w * np.sin(u), z, color=LINE, lw=0.5, rcount=9, ccount=12)
    for p in q: s = np.array([R(ax, v) @ p for v in np.linspace(0, 0.33, 8)]); a.plot(*s.T, color=BLUE if i else ORANGE, lw=1.3); a.scatter(*s[-1], color=BLUE if i else ORANGE, s=7, depthshade=False)
    a.quiver(0, 0, 0, 0, 0, 1.0, color=INK, lw=2.2, arrow_length_ratio=0.12); a.quiver(0, 0, 0, *(np.array(ax) * 1.32), color=SOFT, lw=1, arrow_length_ratio=0.06, ls=(0, (4, 2)))
    if i == 0: s = np.array([R(ax, v) @ e for v in np.linspace(0, 0.33, 8)]); a.plot(*(s * 1.02).T, color=INK, lw=3)
    a.set_axis_off(), a.view_init(32, 28), a.set_box_aspect((1, 1, 1), zoom=1.35); [f(-0.95, 0.95) for f in (a.set_xlim, a.set_ylim, a.set_zlim)]; fig.text(0.155 + 0.3 * i, 0.885, t, ha="center", fontsize=11.5)
a = fig.add_axes((0.69, 0.15, 0.29, 0.7)); x = np.linspace(0, 1, 300)
for n, c in ((3, ORANGE), (4, AQUA), (8, BLUE)): a.plot(x, 1 - (n - 2) / n * (1 - x ** (n / (n - 2))), color=c, label="$n=%d$" % n)
a.plot(x, x, color=INK, lw=1.2, ls=(0, (4, 2))); a.set_xlim(0, 1), a.set_ylim(0, 1.02), a.set_xticks([0, 0.5, 1]), a.set_yticks([0, 0.5, 1]); a.set_xlabel("ratio of the two stiffnesses"), a.set_title("part of the rotation which is kept", fontsize=11.5); a.legend(frameon=False, loc="upper left"); bare(a); save(fig, "../rotation.svg")
