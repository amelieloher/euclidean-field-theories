"""Equilibrium configurations of the O(3) model on a torus of side n, with the cluster algorithm of Swendsen and Wang for reflections in random planes."""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components


def equilibrium(n, beta, steps, seed):
    r = np.random.default_rng(seed); idx = np.arange(n * n).reshape(n, n); q = r.standard_normal((n, n, 3)); q /= np.linalg.norm(q, axis=-1, keepdims=True)
    for _ in range(steps):
        a = r.standard_normal(3); a /= np.linalg.norm(a); s = q @ a; I, J = [], []
        for ax in (0, 1): m = r.random((n, n)) < 1 - np.exp(-2 * beta * np.maximum(s * np.roll(s, -1, ax), 0)); I.append(idx[m]); J.append(np.roll(idx, -1, ax)[m])
        I, J = np.concatenate(I), np.concatenate(J); k, lab = connected_components(coo_matrix((np.ones(len(I), np.int8), (I, J)), shape=(n * n,) * 2), directed=False)
        flip = (r.random(k) < 0.5)[lab].reshape(n, n); q = q - 2 * (flip * s)[..., None] * a
    return q
