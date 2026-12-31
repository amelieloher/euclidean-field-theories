"""The table in the subsection "Evaluation" of the appendix on the two-loop vacuum energy.

Exact rational arithmetic with SymPy; the running time is less than a minute.  The program uses only
definitions printed in the paper: the continuum kernels S_R and G_R, the derivative of G_R in log R,
the commutators G^chi and N^chi, the graphs V_x and N_x, the integrand A_R, and the lemma on colour sums.

Notation: z stands for the matrix frak z = t ad_X, s for varsigma(x), c1, c2, c3 for chi^<1>(x), chi^<2>(x),
chi^<3>(x).  All lines are multiplied by 4 pi^2 and all graphs divided by 4 N^4.  At |x| = 1 the functions
are expanded in v = |y|^2 - 1 up to the order v^2, which suffices because at most two derivatives act on a line.
"""
import itertools
from functools import lru_cache
import sympy as sp

y = sp.symbols('y1:5')
z, s, c1, c2, c3 = sp.symbols('z s c1 c2 c3')
half = sp.Rational(1, 2)

Y = sp.Matrix(y)
Omega = sp.zeros(4)
Omega[0, 1], Omega[1, 0] = 1, -1
P = Omega * Y                                  # x^perp
r2 = sum(a**2 for a in y)
q = y[0]**2 + y[1]**2 - y[2]**2 - y[3]**2      # frak q
v = r2 - 1

inverse = 1 - v + v**2                         # |y|^(-2)
sigma = s + v/2 - v**2/4                       # varsigma(y)
cutoff = c1*v + c2*v**2/2                      # chi_R(y) - chi_R(x)
slope = c1 + c2*v + c3*v**2/2                  # R^(-2) chi'(|y|^2/R^2) = chi^<1>(y)/|y|^2

I = sp.eye(4)
S = inverse - z**2*(r2/64 + q*sigma/48)
G = S*I - z*sigma*Omega + z**2*(r2*sigma/4 - r2/6)*Omega**2 + z**2/12*P*P.T
G_dot = z*Omega + z**2*(q/48*I - r2/4*Omega**2)
G_chi = slope*(z*(Y*P.T - P*Y.T) - z**2/12*r2*Y*Y.T)
G_varied = G_chi - cutoff*G_dot


def D1(f, i):
    return sp.diff(f, y[i]) - z/2*P[i]*f


def D2(f, i):
    return -sp.diff(f, y[i]) - z/2*P[i]*f


POINTS = {'e1': (1, 0, 0, 0), 'e3': (0, 0, 1, 0)}


def coefficients(f, point):
    """The coefficients of z^0, z^1, z^2 of f at the point."""
    f = sp.expand(sp.sympify(f).subs(dict(zip(y, POINTS[point]))))
    return [f.coeff(z, n) for n in range(3)]


def colour(a, b, c):
    """The lemma on colour sums, divided by 4 N^4."""
    return (-a[2]*b[0]*c[0] - a[0]*b[2]*c[0] - a[0]*b[0]*c[2]
            + half*(a[1]*b[1]*c[0] + a[1]*b[0]*c[1] + a[0]*b[1]*c[1]))


LINES = {'G': G, 'varied': G_varied}


@lru_cache(None)
def entry(line, a, b, i, j, point):
    """Entry (a, b) of a line, with D1_i and D2_j applied if i or j is not None."""
    f = LINES[line][a, b]
    if j is not None:
        f = D2(f, j)
    if i is not None:
        f = D1(f, i)
    return coefficients(f, point)


def cubic(lines, sigma_, point):
    """The term of the permutation sigma_ in V_x(lines)."""
    total = 0
    for i, j, i_, j_ in itertools.product(range(4), repeat=4):
        left, right = (j, i, j), (j_, i_, j_)
        total += colour(*[entry(lines[b], left[b], right[sigma_[b]], i if b == 0 else None,
                                i_ if sigma_[b] == 0 else None, point) for b in range(3)])
    return sp.expand(-half*sp.LeviCivita(*sigma_)*total)


N = [D2(S, i) for i in range(4)]
N_adjoint = [D1(S, i) for i in range(4)]
# the commutator N^chi and its adjoint are used without derivatives, so their values at |y| = 1 suffice
N_chi = [z*(6*c1 + 2*c2)*P[i] - z**2/2*c1*P.dot(P)*Y[i] for i in range(4)]
N_chi_adjoint = [z*(6*c1 + 2*c2)*P[i] + z**2/2*c1*P.dot(P)*Y[i] for i in range(4)]


def ghost(column, matrix, row, point):
    return sp.expand(-half*sum(colour(coefficients(column[i], point), coefficients(matrix[i, j], point),
                                      coefficients(row[j], point)) for i in range(4) for j in range(4)))


def rows():
    table = {}
    for p in POINTS:
        table['ghost', p] = (ghost(N_adjoint, G, N, p),
                             ghost(N_chi_adjoint, G, N, p) + ghost(N_adjoint, G_chi, N, p)
                             + ghost(N_adjoint, G, N_chi, p))
    for sig in itertools.permutations(range(3)):
        name = ''.join(map(str, sig))
        for p in POINTS:
            table[name, p] = (cubic(('G',)*3, sig, p),
                              sum(cubic(tuple('varied' if b == k else 'G' for b in range(3)), sig, p)
                                  for k in range(3)))
    return table


def show(name, unchanged, varied):
    varied = sp.expand(varied)
    cells = [sp.expand(unchanged)] + [sp.expand(varied.coeff(c)) for c in (c1, c2, c3)]
    print(f'{name:10s}' + ''.join(f'{str(c):28s}' for c in cells))


if __name__ == '__main__':
    table = rows()
    print(f'{"graph":10s}{"unchanged":28s}{"varied: chi<1>":28s}{"chi<2>":28s}{"chi<3>":28s}')
    for (name, p), (a, b) in table.items():
        show(f'{name} {p}', a, b)
    sums = {p: [sp.expand(sum(table[k][m] for k in table if k[1] == p)) for m in (0, 1)] for p in POINTS}
    for p in POINTS:
        show(f'sum {p}', *sums[p])
    mean = [sp.expand((sums['e1'][m] + sums['e3'][m])/2) for m in (0, 1)]
    show('mean', *mean)
    print('mean of the integrand:', sp.collect(sp.expand(mean[1] - 2*c1*mean[0]), [c1, c2, c3]))
    # integrals over log|x|: chi<1> -> -1/2, chi<2> -> 1/2, s chi<2> -> 1/4 - (s chi<1>)
    f = sp.expand(mean[1] - 2*c1*mean[0])
    a, b = sp.Poly(f.coeff(c1), s).all_coeffs(), sp.Poly(f.coeff(c2), s).all_coeffs()
    assert a[0] == b[0] and f.coeff(c3) == 0
    print('radial integral:', -a[1]*half + b[1]*half + b[0]*sp.Rational(1, 4))
