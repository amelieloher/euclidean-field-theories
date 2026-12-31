"""interface.gif: two growing interfaces, one at weak and one at strong coupling, driven by the same noise."""
from PIL import Image
from matplotlib.colors import LightSource
from style import *
from kpz import KPZ

N, T, FRAMES = 256, 210, 30
a, b = KPZ(N, 0.2, 1), KPZ(N, 40.0, 1)
rng = np.random.default_rng(5)


def both(t):
    for _ in range(int(t / a.dt)):
        g = rng.standard_normal((N, N))
        a.step(g), b.step(g)


both(1000)
light = LightSource(azdeg=315, altdeg=42)
scale = [a.smooth(6).std(), b.smooth(6).std()]
ims = []
for i in range(FRAMES):
    both(T / FRAMES)
    fig, axs = plt.subplots(1, 2, figsize=(7.4, 3.95))
    for ax, s, c, name in zip(axs, (a, b), scale, ("weak coupling", "strong coupling")):
        h = np.clip(s.smooth(6) / c, -3.2, 3.2)
        ax.imshow(light.shade(h, cmap=FIELD, vmin=-3.4, vmax=3.4, vert_exag=7, blend_mode="soft"), interpolation="bilinear")
        ax.set_title(name)
        empty(ax)
    fig.subplots_adjust(left=0.01, right=0.99, top=0.92, bottom=0.01, wspace=0.03)
    ims.append(frame(fig))
sheet = np.concatenate([np.asarray(i)[::2, ::2] for i in ims[::6]])
gif(ims, "../interface.gif", 130, last=130, colors=200, palette=Image.fromarray(sheet))
