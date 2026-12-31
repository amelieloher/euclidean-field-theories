# Figures

The figures of this page and of the five guides are made by the programs in the folders `src`:

| Folder | Figures for |
|---|---|
| [`figures/src`](src) | the [front page](../README.md) |
| [`phi44/figures/src`](../phi44/figures/src) | the [φ⁴ model in dimension four](../phi44/README.md) |
| [`phi44ep/figures/src`](../phi44ep/figures/src) | the [long-range φ⁴ model](../phi44ep/README.md) |
| [`sigma-model/figures/src`](../sigma-model/figures/src) | the [O(n) model](../sigma-model/README.md) |
| [`yang-mills/figures/src`](../yang-mills/figures/src) | [Yang–Mills theory](../yang-mills/README.md) |
| [`kpz-2d/figures/src`](../kpz-2d/figures/src) | the [KPZ equation](../kpz-2d/README.md) |

Each program draws one figure, and its first line says which one and what it computes. They need Python with NumPy, SciPy, Matplotlib and Pillow. The programs for Yang–Mills also need a C compiler, and one program needs SymPy. The common style is in [`style.py`](src/style.py), so one runs a program in its own folder like this:

```bash
cd phi44ep/figures/src
PYTHONPATH=../../../figures/src python3 coupling.py
```

The diagrams in the folders `tikz` are made with LaTeX and `pdftocairo`.

The simulations are illustrations. They are not part of any proof.
