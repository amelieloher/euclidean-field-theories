"""Small still pictures for the table of the front page, cut from the animations of the five guides."""
from PIL import Image
CUTS = {"phi44": ("phi44/figures/coefficient.gif", 9, (0.035, 0.115, 0.575, 0.985)),
        "phi44ep": ("phi44ep/figures/alike.gif", 7, (0.389, 0.1, 0.676, 0.885)),
        "sigma-model": ("sigma-model/figures/blocks.gif", 6, (0.02, 0.09, 0.46, 0.95)),
        "yang-mills": ("yang-mills/figures/average.gif", 13, (0.045, 0.08, 0.42, 0.86)),
        "kpz-2d": ("kpz-2d/figures/interface.gif", 20, (0.508, 0.08, 0.985, 0.985))}
for name, (path, frame, (x0, y0, x1, y1)) in CUTS.items():
    im = Image.open("../../" + path)
    im.seek(frame)
    w, h = im.size
    im = im.convert("RGB").crop((int(x0 * w), int(y0 * h), int(x1 * w), int(y1 * h)))
    im.thumbnail((300, 300))
    print(name, im.size)
    im.save(f"../thumbs/{name}.png", optimize=True)
