module

public import Phi44.Defs.Fnd.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Background: Fourier analysis on the torus and on `ℝ⁴` (paper, Section 7.1, lines 641–794, and Sections 9, 10, 12)

* `TorusFourier.Stmt`: plane waves on the torus are orthogonal; Fourier inversion and Parseval; a real matrix with the
  eigenvalue `λ_j` on the plane wave of momentum `q_j` has the entries `N⁻⁴∑_j λ_j e^{iq_j·(x-y)}` and the quadratic form
  `N⁻⁴∑_j λ_j|f̂(j)|²` (lines 642–678: "the symbols are explicit; the forms are read off them"; line 767: "an entry … is
  at most the largest difference of the symbols").
* `BlockAverage.adjointPlaneWave.Stmt`: the adjoint of the block average maps a plane wave to a sum of its aliases (Step 1 of
  the proof of Proposition 7.1, line 643; used again at lines 1074 and 1667). The direct formula is the paper statement
  `GaussianReference.planeWave.Stmt` of `Phi44.S7`.
* `TorusPoissonSummation.Stmt`: the matrix with the symbol `h` on a torus has the entries `∑_v ȟ(x - y + v)` (line 660,
  "by the Poisson summation formula"; line 775).
* `ContourShift.periodic.Stmt`: moving the contour of a Fourier coefficient, and `e.contour` (lines 660–663, 775–779).
* `ContourShift.euclidean.Stmt`: the same on `ℝ⁴`, where the vertical faces vanish (lines 777–779).
* `RiemannSum.Stmt`: a Riemann sum with mesh `h` of a `C¹` function differs from its integral by at most `h` times a sum of
  bounds on the derivative over the cells (lines 781, 790).
* `RiemannSum.ofCellOscillation.Stmt`: the same with the oscillation of the function on the cells, for continuous integrands
  (lines 2896, 2989, 3085, 3785).

The Cauchy estimates in the parameters (lines 669, 671, 3173, 3207, 3225) are Mathlib's
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` and `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`; they are
not restated.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Phi44

/-- Background (discrete Fourier analysis on the torus of side `N`; paper lines 642–678, 767).

With the plane waves `e_j(x) = e^{i q_j·x}`, `q_j·x = wavePhase j x` (momentum `q_j = 2πj/N`), and `f̂ = torusFourier f`:
1. orthogonality: `∑_x e_j(x) conj(e_{j'}(x)) = N⁴` if `j = j'` and `0` otherwise;
2. inversion: `f(x) = N⁻⁴ ∑_j f̂(j) e_j(x)`;
3. Parseval: `∑_x |f(x)|² = N⁻⁴ ∑_j |f̂(j)|²`;
4. a real matrix `A` with `A e_j = λ_j e_j` for every `j` has the entries `A(x, y) = N⁻⁴ ∑_j λ_j e_j(x) conj(e_j(y))` and, for
   every real field `f`, the form `⟨f, Af⟩ = N⁻⁴ ∑_j λ_j |f̂(j)|²`. So two such matrices compare as forms if their symbols
   compare, and an entry is at most the largest modulus of the symbol.
Item 4 takes the eigenvalue equations as hypotheses, in the form in which `GaussianReference.alias.Stmt` (`e.alias`) states the
symbol of `C_m`. No difference of form otherwise. -/
def TorusFourier.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N],
    (∀ j j' : TorusSite N,
      ∑ x, Complex.exp (wavePhase j x * Complex.I) * Complex.exp (-(wavePhase j' x * Complex.I)) =
        if j = j' then ((N : ℂ) ^ 4) else 0) ∧
    (∀ (f : TorusSite N → ℂ) (x : TorusSite N),
      f x = ((N : ℂ) ^ 4)⁻¹ * ∑ j, torusFourier f j * Complex.exp (wavePhase j x * Complex.I)) ∧
    (∀ f : TorusSite N → ℂ, ∑ x, ‖f x‖ ^ 2 = ((N : ℝ) ^ 4)⁻¹ * ∑ j, ‖torusFourier f j‖ ^ 2) ∧
    (∀ (A : Matrix (TorusSite N) (TorusSite N) ℝ) (eig : TorusSite N → ℂ),
      (∀ j x, ∑ y, (A x y : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
        eig j * Complex.exp (wavePhase j x * Complex.I)) →
      (∀ x y, (A x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ *
        ∑ j, eig j * Complex.exp (wavePhase j x * Complex.I) * Complex.exp (-(wavePhase j y * Complex.I))) ∧
      ∀ f : TorusField N, ((f ⬝ᵥ (A *ᵥ f) : ℝ) : ℂ) =
        ((N : ℂ) ^ 4)⁻¹ * ∑ j, eig j * ((‖torusFourier (fun x => (f x : ℂ)) j‖ ^ 2 : ℝ) : ℂ))

/-- Background (the adjoint of the block average on plane waves; paper lines 641–644, Step 1 of the proof of Proposition 7.1:
"`T^{m*}e^{iq·y} = s⁻³∑_k f_k(q) e^{ip_k·x}`"; also lines 1058, 1074, 1667).

For odd `s`, the block average `T_s` (`blockAvg s N`, from the torus of side `sN` to the torus of side `N`) and a momentum
`q = 2πj/N` of the coarse torus (`torusMomentum j`), let `p_k = (q + 2πk)/s` for `k ∈ {0, …, s-1}⁴`, the momenta of the fine
torus that `T_s` folds onto `q`, and `f_k(q)` the product of `sin(s p_{k,l}/2)/(s sin(p_{k,l}/2))` (`aliasF`). Then
`T_s* e^{iq·y} = s⁻³ ∑_k f_k(q) e^{ip_k·x}`. The phase `p_k·x` on the torus of side `sN` is written, as in
`GaussianReference.planeWave.Stmt`, `2π ∑_c (j_c + N k_c) x_c / (sN)` with the coordinates of `j`, `x` in `[0, N)`, `[0, sN)`;
it equals `∑_c (aliasMomentum s q k c) x_c`.
Domain of `aliasF`: only `q = 2πj/N ∈ [0, 2π)⁴` occurs, where every `p_{k,l} ∈ [0, 2π)`, so `sin(p_{k,l}/2) = 0` only at
`p_{k,l} = 0`, where the factor is `1` as at paper line 598: the paper's object.
Difference of form: the direct formula `T_s e^{ip_k·x} = s f_k(q) e^{iq·y}` of line 643 is the paper statement
`GaussianReference.planeWave.Stmt` (`Phi44.S7`, part of `p.reference`); only the adjoint is stated here (it follows from
that statement by duality, with the orthogonality of `TorusFourier.Stmt` on both tori and the bijection `(j, k) ↦ j + Nk` of
the fine momenta). In the paper `s = ℓ_m` (line 643) or `s = b` (line 1074). -/
def BlockAverage.adjointPlaneWave.Stmt : Prop :=
  ∀ (s N : ℕ) [NeZero s] [NeZero N], Odd s → ∀ (j : TorusSite N) (x : TorusSite (s * N)),
    ∑ y, (blockAvg s N y x : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
      (((s : ℝ) ^ 3)⁻¹ : ℂ) * ∑ k : Fin 4 → Fin s, (aliasF s (torusMomentum j) k : ℂ) *
        Complex.exp ((2 * Real.pi * (∑ c, (((j c).val + N * (k c : ℕ)) * (x c).val : ℕ) : ℝ) / (s * N) : ℝ) *
          Complex.I)

/-- Background (Poisson summation on the torus; paper line 660, "the matrix with the symbol `h` on a torus has the entries
`∑_v ȟ(x - y + v)` over the periods `v` of the torus, by the Poisson summation formula"; line 775).

For a continuous `2π`-periodic `h` on `ℝ⁴` whose Fourier coefficients `ȟ` (`fourierCoeff4`) are absolutely summable, and every
side `N`: `N⁻⁴ ∑_j h(q_j) e^{iq_j·z} = ∑_{v ∈ ℤ⁴} ȟ(z + Nv)` for `z ∈ ℤ⁴`, with `q_j = 2πj/N` (`torusMomentum`). With
`z = x - y` for torus sites this is the entry `(x, y)` of the matrix with the symbol `h`.
Difference of form: the summability of `ȟ` is a hypothesis; in the paper it comes from `e.contour` (exponential decay). -/
def TorusPoissonSummation.Stmt : Prop :=
  ∀ h : (Fin 4 → ℝ) → ℂ, Continuous h →
    (∀ (q : Fin 4 → ℝ) (k : Fin 4), h (Function.update q k (q k + 2 * Real.pi)) = h q) →
    Summable (fun z : Site => ‖fourierCoeff4 h z‖) →
    ∀ (N : ℕ) [NeZero N] (z : Site),
      ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N, h (torusMomentum j) * Complex.exp (momentumDot (torusMomentum j) z * Complex.I) =
        ∑' v : Site, fourierCoeff4 h (z + (N : ℤ) • v)

/-- Background (`e.contour`, paper lines 660–663; used at lines 669, 671, 763 and, through the shifted-integral identity, at
lines 775–779).

Let `h` be holomorphic on the strip `|Im q|_∞ < 2ϱ̂` of `ℂ⁴` and `2π`-periodic in each coordinate there, and write `ȟ` for the
Fourier coefficients of its restriction to `ℝ⁴` (`fourierCoeff4`). Then
1. (moving the contour) for every `z ∈ ℤ⁴` and every real `q'` with `|q'|_∞ ≤ ϱ̂`, the integrand on the shifted contour is
   integrable on `[-π, π]⁴` and `ȟ(z) = (2π)⁻⁴ ∫_{[-π,π]⁴} h(q + iq') e^{i(q + iq')·z} dq`;
2. (`e.contour`) if `(2π)⁻⁴ ∫_{[-π,π]⁴} |h(q + iq')| dq ≤ B` for every real `q'` with `|q'|_∞ ≤ ϱ̂`, then
   `|ȟ(z)| ≤ e^{-ϱ̂|z|_1} B` for every `z ∈ ℤ⁴`.
Item 1 is the identity behind `e.contour` (with `q' = ϱ̂ sign z`); the paper uses it on its own at lines 777–779, where the
finite and the infinite inverse transforms are compared on the same shifted contour (for the finite one after the change of
variables `q ↦ sq`, which turns the `2πs`-periodic `ĵ` into the `2π`-periodic `s⁴ĵ(s·)`, holomorphic on the strip of width
`2ϱ̂/s`).
Differences of form: the paper writes the supremum over `q'` of the integral; here `B` is any bound for it, which is
equivalent and avoids a junk value of `sSup`. Holomorphy on `ℂ⁴` is Mathlib's `DifferentiableOn ℂ` (joint complex
differentiability), which is what the paper's "analytic" gives. -/
def ContourShift.periodic.Stmt : Prop :=
  ∀ (ϱ : ℝ) (h : (Fin 4 → ℂ) → ℂ), 0 < ϱ →
    DifferentiableOn ℂ h (complexStrip (2 * ϱ)) →
    (∀ q ∈ complexStrip (2 * ϱ), ∀ k, h (Function.update q k (q k + 2 * Real.pi)) = h q) →
    (∀ (z : Site) (q' : Fin 4 → ℝ), (∀ k, |q' k| ≤ ϱ) →
      IntegrableOn (fun q => h (shiftedMomentum q q') *
        Complex.exp ((∑ k, shiftedMomentum q q' k * (z k : ℂ)) * Complex.I)) brillouinZone ∧
      fourierCoeff4 (fun q => h fun k => (q k : ℂ)) z =
        ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ q in brillouinZone, h (shiftedMomentum q q') *
          Complex.exp ((∑ k, shiftedMomentum q q' k * (z k : ℂ)) * Complex.I)) ∧
    ∀ B : ℝ, (∀ q' : Fin 4 → ℝ, (∀ k, |q' k| ≤ ϱ) →
      (2 * Real.pi)⁻¹ ^ 4 * ∫ q in brillouinZone, ‖h (shiftedMomentum q q')‖ ≤ B) →
    ∀ z : Site, ‖fourierCoeff4 (fun q => h fun k => (q k : ℂ)) z‖ ≤ Real.exp (-(ϱ * l1Site z)) * B

/-- Background (the contour shift on `ℝ⁴`; paper lines 777–779: "We move both contours to `Im q = ϱ̂ sign(u + vL/s)` … For the
infinite one [the vertical faces] vanish by the bounds on the symbols, which also show that `|ĵ^∞|` and `|q ĵ^∞(q)|` are
integrable on the shifted contour").

Let `g` be holomorphic on the strip `|Im q|_∞ < 2ϱ̂` of `ℂ⁴`, and let `G` be an integrable function on `ℝ⁴` with
`|g(q + iq')| ≤ G(q)` for all real `q` and `|q'|_∞ ≤ ϱ̂`. Then
1. (moving the contour) for every `u ∈ ℝ⁴` and every real `q'` with `|q'|_∞ ≤ ϱ̂`, the integrand on the shifted contour is
   integrable on `ℝ⁴` and `(2π)⁻⁴ ∫_{ℝ⁴} g(q) e^{iq·u} dq = (2π)⁻⁴ ∫_{ℝ⁴} g(q + iq') e^{i(q + iq')·u} dq`;
2. `|(2π)⁻⁴ ∫_{ℝ⁴} g(q) e^{iq·u} dq| ≤ e^{-ϱ̂|u|_1} (2π)⁻⁴ ∫ G` for every `u ∈ ℝ⁴`.
Item 1 is what lines 777–779 use: the infinite integral on the shifted contour is split into the part in `(-πs, πs]⁴`, compared
with the finite one of `ContourShift.periodic.Stmt` (item 1), and the part outside, bounded by `∫ G` over it.
Difference of form: the paper's decay of the symbol ("by the bounds on the symbols") is the integrable majorant `G`, uniform on
the closed strip of width `ϱ̂`; it makes the faces at infinity vanish (along a sequence of radii) and the shifted integrals
converge. -/
def ContourShift.euclidean.Stmt : Prop :=
  ∀ (ϱ : ℝ) (g : (Fin 4 → ℂ) → ℂ) (G : (Fin 4 → ℝ) → ℝ), 0 < ϱ →
    DifferentiableOn ℂ g (complexStrip (2 * ϱ)) → Integrable G →
    (∀ q q' : Fin 4 → ℝ, (∀ k, |q' k| ≤ ϱ) → ‖g (shiftedMomentum q q')‖ ≤ G q) →
    (∀ u q' : Fin 4 → ℝ, (∀ k, |q' k| ≤ ϱ) →
      Integrable (fun q => g (shiftedMomentum q q') *
        Complex.exp ((∑ k, shiftedMomentum q q' k * (u k : ℂ)) * Complex.I)) ∧
      fourierIntegral4 (fun q => g fun k => (q k : ℂ)) u =
        ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ q, g (shiftedMomentum q q') *
          Complex.exp ((∑ k, shiftedMomentum q q' k * (u k : ℂ)) * Complex.I)) ∧
    ∀ u : Fin 4 → ℝ, ‖fourierIntegral4 (fun q => g fun k => (q k : ℂ)) u‖ ≤
      Real.exp (-(ϱ * ∑ k, |u k|)) * ((2 * Real.pi)⁻¹ ^ 4 * ∫ q, G q)

/-- Background (Riemann sums of a `C¹` function, with a rate; paper lines 781–785 ("`P_m` is, up to `Cs^{-1/2}`, a Riemann sum
with mesh `1/s` of `P^∞` … `|P_m - P'_{m-1}| ≤ C(b)s^{-1/2}`") and 732 (for `t > 0` the Fourier sums converge to integrals)).

Divide the cube `c + [0, a]⁴` into `n⁴` cells of side `h = a/n`. If `F` is differentiable and `‖F'‖ ≤ G_j` on the closed cell
`j` (the operator norm for the sup norm of `ℝ⁴`, i.e. `∑_k |∂_k F|`), then the Riemann sum with the corners `c + h j` differs
from the integral by at most `h · h⁴ ∑_j G_j`.
Difference of form: the paper uses Riemann sums without a stated error term; this quantitative form gives both its uses with
`C¹` integrands (the rate of line 781, where the integrand `∏_i j(u - y_i)` is smooth, and the limits of line 790, where the
symbols at `t > 0` are smooth). Periodicity is not needed: for a periodic integrand the paper's sums over a torus are sums over
one period. For continuous integrands (lines 2896, 2989, 3085) and integrands with a singularity (line 3785) use
`RiemannSum.ofCellOscillation.Stmt`; this statement follows from it by the mean value inequality. -/
def RiemannSum.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (c : Fin 4 → ℝ) (a : ℝ) (n : ℕ)
    (F : (Fin 4 → ℝ) → E) (G : (Fin 4 → Fin n) → ℝ), 0 < a → 0 < n → Differentiable ℝ F →
    (∀ (j : Fin 4 → Fin n) (u : Fin 4 → ℝ),
      (∀ k, c k + a / n * ((j k : ℕ) : ℝ) ≤ u k ∧ u k ≤ c k + a / n * (((j k : ℕ) : ℝ) + 1)) →
        ‖fderiv ℝ F u‖ ≤ G j) →
    ‖(a / n) ^ 4 • ∑ j : Fin 4 → Fin n, F (fun k => c k + a / n * ((j k : ℕ) : ℝ)) -
        ∫ u in Set.Icc c (fun k => c k + a), F u‖ ≤ (a / n) ^ 5 * ∑ j, G j

/-- Background (Riemann sums of an integrable function, by the oscillation on the cells; paper lines 2896 ("We test these
measures against continuous nonnegative functions, take Riemann sums away from `|p| ≤ ε`"), 2917, 3013 ("The other terms are
Riemann sums of continuous functions"), 3713 ("Riemann sums of a function bounded by `C/ω`, whose sums over `|p| < δ` are at
most `Cδ²`")).

Divide the cube `c + [0, a]⁴` into `n⁴` cells of side `h = a/n`. If `F` is integrable on the cube and
`‖F(c + hj) - F(u)‖ ≤ G_j` for every `u` in the closed cell `j`, then the Riemann sum with the corners `c + hj` differs from the
integral by at most `h⁴ ∑_j G_j`.
Difference of form: the paper uses the convergence of Riemann sums of continuous functions without a stated error; for `F`
continuous on the cube, uniform continuity gives bounds `G_j ≤ η(h)` with `η(h) → 0`, hence the convergence. At line 3785 the
cells near the singularity are bounded separately (the paper's `Cδ²`), with `G_j` the oscillation on the other cells. The
cube with a corner `c` allows `[-π, π]⁴` (`c = -π`, `a = 2π`) without a translation. -/
def RiemannSum.ofCellOscillation.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (c : Fin 4 → ℝ) (a : ℝ) (n : ℕ)
    (F : (Fin 4 → ℝ) → E) (G : (Fin 4 → Fin n) → ℝ), 0 < a → 0 < n →
    IntegrableOn F (Set.Icc c (fun k => c k + a)) →
    (∀ (j : Fin 4 → Fin n) (u : Fin 4 → ℝ),
      (∀ k, c k + a / n * ((j k : ℕ) : ℝ) ≤ u k ∧ u k ≤ c k + a / n * (((j k : ℕ) : ℝ) + 1)) →
        ‖F (fun k => c k + a / n * ((j k : ℕ) : ℝ)) - F u‖ ≤ G j) →
    ‖(a / n) ^ 4 • ∑ j : Fin 4 → Fin n, F (fun k => c k + a / n * ((j k : ℕ) : ℝ)) -
        ∫ u in Set.Icc c (fun k => c k + a), F u‖ ≤ (a / n) ^ 4 * ∑ j, G j

end Phi44
