"""forget.gif: two solutions with the same noise and different initial heights, at strong coupling, and their difference."""
from style import *
from kpz import KPZ

N = 256
a, b = KPZ(N, 40.0, 11), KPZ(N, 40.0, 12)
b.H = 0.9 * b.linear(40.0)
a.H = 0.0 * a.H
rng = np.random.default_rng(7)
ims, t = [], 0.0
times = np.concatenate([[1, 2, 4, 7, 10], np.geomspace(15, 2600, 26)])
for goal in times:
    while t < goal:
        g = rng.standard_normal((N, N))
        a.step(g), b.step(g)
        t += a.dt
    d = (b.H - a.H) - np.median(b.H - a.H)
    fig, axs = plt.subplots(1, 3, figsize=(8.7, 3.2))
    for ax, h, name, m in zip(axs, (a.smooth(4), b.smooth(4), d), ("first height", "second height", "their difference"), (12, 12, 12)):
        ax.imshow(h - np.median(h), cmap=FIELD, vmin=-m, vmax=m, interpolation="bilinear")
        ax.set_title(name)
        empty(ax)
    fig.subplots_adjust(left=0.01, right=0.99, top=0.9, bottom=0.01, wspace=0.03)
    ims.append(frame(fig))
print("spread of the difference at the end", d.std(), "of the height", a.H.std())
gif(ims, "../forget.gif", 170, last=2200, colors=128, ref=4)
