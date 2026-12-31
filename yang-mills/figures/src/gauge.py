"""SU(2) lattice gauge theory: compiles gauge.c, equilibrates a field, and averages it with the Wilson flow. The coupling is read from the mean energy density."""
import ctypes, os, subprocess, tempfile
import numpy as np
D = tempfile.mkdtemp(); subprocess.run(["gcc", "-O3", "-march=native", "-ffast-math", "-fopenmp", "-shared", "-fPIC", os.path.join(os.path.dirname(os.path.abspath(__file__)), "gauge.c"), "-o", D + "/g.so", "-lm"], check=True)
G = ctypes.CDLL(D + "/g.so"); G.sweep.argtypes = [ctypes.c_void_p, ctypes.c_double, ctypes.c_int, ctypes.c_uint64]; G.flow.argtypes = [ctypes.c_void_p, ctypes.c_double]; G.energy.argtypes = [ctypes.c_void_p, ctypes.c_void_p]


class Field:
    def __init__(self, L, beta, sweeps, seed):
        self.L = L; self.u = np.zeros((L**4 * 4, 4), np.float32); self.u[:, 0] = 1; self.t = 0.0; G.init(L)
        self.sweeps(beta, sweeps, seed)
        k = 4 * np.sin(np.pi * np.arange(L) / L) ** 2; self.k = (k[:, None, None, None] + k[:, None, None] + k[:, None] + k).ravel()[1:]

    def sweeps(self, beta, n, seed):
        for i in range(n): G.sweep(self.u.ctypes.data, beta, 0, seed * 100003 + i); [G.sweep(self.u.ctypes.data, beta, 1, 1) for _ in range(3)]

    def flow(self, t, eps=0.1):
        while self.t < t - 1e-9: h = min(eps, t - self.t); G.flow(self.u.ctypes.data, h); self.t += h

    def energy(self):
        e = np.zeros(self.L**4); G.energy(self.u.ctypes.data, e.ctypes.data); return e.reshape((self.L,) * 4)

    def stiffness(self):
        """The number 4/g^2, where g^2 is the coupling for which the leading order has the same mean energy density. The constant modes count 2/3."""
        return 4 * 4.5 * (np.exp(-2 * self.t * self.k).sum() + 2 / 3) / self.L**4 / self.energy().mean()
