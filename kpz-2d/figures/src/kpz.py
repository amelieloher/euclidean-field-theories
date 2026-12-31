"""The equation dZ = (1/2) Laplace(Z) dt + Z dW on a torus with grid spacing one, and H = log Z.

The noise is white in time. Its covariance in space is v times a Gaussian density of standard deviation
SIGMA (per coordinate). One step multiplies Z by the exponential of the noise and applies the heat kernel."""
import numpy as np
from scipy import fft
from scipy.ndimage import gaussian_filter

SIGMA = 1.5


def flow(h, s):
    """The equation without noise for the time s. The convolution is done in space, so that small values stay positive."""
    return np.log(gaussian_filter(np.exp(h - h.max()), np.sqrt(s), mode="wrap", truncate=6)) + h.max()


class KPZ:
    def __init__(self, n, v, seed, dt=0.5):
        self.n, self.v, self.dt, self.rng = n, v, dt, np.random.default_rng(seed)
        k = 2 * np.pi * np.fft.fftfreq(n)
        self.k2 = k[:, None] ** 2 + k[None, :n // 2 + 1] ** 2
        self.root = np.exp(-SIGMA ** 2 * self.k2 / 4)              # the square root of the covariance
        self.w0 = v * float(np.mean(np.exp(-SIGMA ** 2 * (k[:, None] ** 2 + k[None, :] ** 2) / 2)))
        self.H = self.linear(v)
        self.shift = 0.0

    def conv(self, f, m):
        return fft.irfft2(fft.rfft2(f) * m, s=f.shape)

    def linear(self, v):
        """The stationary solution of the linear equation, a Gaussian field."""
        with np.errstate(divide="ignore"):
            m = np.where(self.k2 > 0, self.root / np.sqrt(self.k2), 0.0)
        return np.sqrt(v) * self.conv(self.rng.standard_normal((self.n, self.n)), m)

    def step(self, noise=None):
        g = self.rng.standard_normal((self.n, self.n)) if noise is None else noise
        w = np.sqrt(self.v * self.dt) * self.conv(g, self.root)
        self.H = flow(self.H + w, self.dt)
        m = self.H.mean()
        self.H -= m
        self.shift += m                                            # the mean height; w0/2 per unit of time is left out

    def run(self, t):
        for _ in range(int(round(t / self.dt))):
            self.step()
        return self

    def smooth(self, s):
        """The smoothed height: the equation without noise, for the time s."""
        return flow(self.H, s)
