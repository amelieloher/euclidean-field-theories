module

public import Phi44Eps.Statements.S5.CriticalStatements
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Background: reflection positivity and Gaussian domination (survey rows I4, I5)

Paper `paper/phi44eps.tex`, lines 1062–1104: the paper gives the reflection positivity of the resolvent in one sentence and cites Fröhlich–Simon–Spencer and Fröhlich–Israel–Lieb–Simon for the rest. The conclusions
are the statements `KernelReflectionPositive`, `TorusKernelReflectionPositive`, `ReflectionPositivity`, `TorusReflectionPositivity`, `InfraredBound` of Section 5. Between them:

* `LineResolvent`: the resolvent of the walk on `ℤ` and on `ℤ/N` in closed form;
* `ResolventReflectionPositive`: the matrix `(-Δ+s)⁻¹(x,ϑy)` is positive semidefinite; with `KineticResolvent` this gives the same for `-A`;
* `ReflectedCoupling`: positivity and the Schwarz inequality for two copies coupled by a positive semidefinite matrix;
* `GaussianDomination`: `E[e^{⟨Av,φ⟩}] ≤ e^{⟨v,Av⟩/2}` on tori of even side.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps

/-- **The resolvent on a line** (K3, I4). For `m > 2|c|` put `λ = 2c/(m + √(m²-4c²))`, so `|λ| < 1`. The function with the symbol `1/(m - 2c cos θ)` is `λ^{|n|}/√(m²-4c²)` on `ℤ`, and on `ℤ/N`, for
`0 ≤ n ≤ N`, it is `(λ^n + λ^{N-n})/((1-λ^N)√(m²-4c²))`. For `c = 0`, `λ = 0`.

The number `c` may be negative, which occurs for the diagonal planes. Route: `∑_n λ^{|n|}e^{inθ} = (1-λ²)/(1-2λcos θ+λ²)`, and the coefficients of an absolutely convergent series; on `ℤ/N` sum over the
images, or verify the equation. Size 180. -/
def LineResolvent.Stmt : Prop :=
  ∀ m c : ℝ, 2 * |c| < m →
    let q : ℝ := √(m ^ 2 - 4 * c ^ 2)
    let l : ℝ := 2 * c / (m + q)
    0 < q ∧ |l| < 1 ∧
    (∀ n : ℤ, (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Real.cos (n * θ) / (m - 2 * c * Real.cos θ) = l ^ n.natAbs / q) ∧
    ∀ N n : ℕ, 0 < N → n ≤ N →
      (N : ℝ)⁻¹ * ∑ k ∈ range N, Real.cos (2 * Real.pi * k * n / N) / (m - 2 * c * Real.cos (2 * Real.pi * k / N)) = (l ^ n + l ^ (N - n)) / ((1 - l ^ N) * q)

/-- **The resolvent of the Laplacian is reflection positive on `ℤ³`** (I4, line 1068), in all planes of line 1065. Paper: "the matrix `(-Δ+s)⁻¹(x,ϑy)`, with `x,y` in one open half-space, is positive semidefinite".

With `KineticResolvent` it gives `KernelReflectionPositive` (a sum of finitely many terms, integrated against `s^{α/2}ds ≥ 0`).
Route: instead of the Markov property, the Fourier transform in the directions of the plane. For `x_i = m/2` the symbol is `a(p') - 2cos p_i` with `a > 2`, and by `LineResolvent` the kernel is
`∫ e^{ip'·(x'-y')} λ(p')^{x_i + y_i - m} w(p') dp'` with `λ, w > 0`: an average of matrices `v(x) conj(v(y))`. For the plane `x_i - x_j = m` use the coordinates `u = x_i - x_j`, `v = x_i + x_j`; then
`cos p_i + cos p_j = 2 cos(p_u) cos(p_v)`, so `c = 2cos(p_v)` may have both signs, and the kernel contains `λ^{h(x)+h(y)}` with the heights `h`, again of the form `v(x) conj(v(y))`. The plane
`x_i + x_j = m` follows by `x_j ↦ -x_j`. Uses `LineResolvent`. Size 450. -/
def ResolventReflectionPositive.partLattice.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → ∀ (P : MirrorPlane) (S : Finset Site) (a : Site → ℝ), (∀ x ∈ S, 0 < P.height x) →
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, a x * laplaceKernel (fun u => (u + s)⁻¹) (x - P.reflect y) * a y

/-- **The resolvent on a torus of even side is reflection positive** (I4, line 1095) for the pairs of parallel coordinate planes, in the form of `TorusKernelReflectionPositive` (Section 5): `x_i ↦ -x_i` for `k = 0`,
`x_i ↦ 1 - x_i` for `k = 1`.

With the torus version of the subordination (`TorusKernelPeriodisation`, P1a, and the resolvent identity `-A(x) = π⁻¹ sin(πα/2) ∫ s^{α/2}(-Δ+s)⁻¹(x) ds`, `x ≠ 0`, summed over the images) it gives that statement.
Route: as on `ℤ³`; the second formula of `LineResolvent` contains `λ^{x_i+y_i-k} + λ^{N-(x_i+y_i-k)}`, two terms of the form `v(x)v(y)`. Uses `LineResolvent`. Size 250. -/
def ResolventReflectionPositive.partTorus.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → ∀ (N : ℕ) [NeZero N], Even N → ∀ (i : Fin 3) (k : Fin 2) (a : TorusField N),
    (∀ x, a x ≠ 0 → 0 < (x i).val ∧ (x i).val < N / 2 + (k : ℕ)) →
      0 ≤ ∑ x, ∑ y, a x * torusLaplaceKernel N (fun u => (u + s)⁻¹) (x - fun j => if j = i then ((k : ℕ) : ZMod N) - y j else y j) * a y

/-- **Two copies with a positive semidefinite coupling** (I4, I5; the abstract form of the arguments cited in lines 1071 and 1095). For a symmetric matrix `K ≥ 0` on a finite set `H` let
`⟨F,G⟩_K = ∬ F(φ) G(ψ) e^{⟨φ,Kψ⟩} μ(dφ) ν(dψ)`, for `F ∈ L¹(e^{⟨φ,Kφ⟩/2}μ)` and `G ∈ L¹(e^{⟨ψ,Kψ⟩/2}ν)`. Then `⟨F,F⟩_K ≥ 0` for `μ = ν`, and `⟨F,G⟩_K² ≤ ⟨F,F⟩_K ⟨G,G⟩_K`.

In the uses `H` is an open half of the set of sites, `K = -A(x,ϑy)`, and `F` contains the weight of the half. Spins on the plane itself are integrated at the end, with the inequality for each of their values. For `F ∈ L²` of the
law, `ReflectionPositivity` follows by truncating `F`.
Route: with a centred Gaussian vector `Z` of covariance `K`, `e^{⟨φ,Kψ⟩} = e^{-⟨φ,Kφ⟩/2 - ⟨ψ,Kψ⟩/2} E[e^{⟨Z,φ⟩+⟨Z,ψ⟩}]`; Fubini, by the hypothesis; the Schwarz inequality for `E`. Port: phi44 `Proofs/S9/Infrared`. Size 250. -/
def ReflectedCoupling.Stmt : Prop :=
  ∀ (H : Type) [Fintype H] (K : Matrix H H ℝ), K.PosSemidef → ∀ (μ ν : Measure (H → ℝ)) [SFinite μ] [SFinite ν] (F G : (H → ℝ) → ℝ),
    let e : (H → ℝ) → (H → ℝ) → ℝ := fun φ ψ => ∑ x, ∑ y, φ x * K x y * ψ y
    Integrable (fun φ => F φ * Real.exp (e φ φ / 2)) μ → Integrable (fun φ => G φ * Real.exp (e φ φ / 2)) ν →
      Integrable (fun p : (H → ℝ) × (H → ℝ) => F p.1 * G p.2 * Real.exp (e p.1 p.2)) (μ.prod ν) ∧
      0 ≤ ∫ p : (H → ℝ) × (H → ℝ), F p.1 * F p.2 * Real.exp (e p.1 p.2) ∂μ.prod μ ∧
      (∫ p : (H → ℝ) × (H → ℝ), F p.1 * G p.2 * Real.exp (e p.1 p.2) ∂μ.prod ν) ^ 2 ≤
        (∫ p : (H → ℝ) × (H → ℝ), F p.1 * F p.2 * Real.exp (e p.1 p.2) ∂μ.prod μ) * ∫ p : (H → ℝ) × (H → ℝ), G p.1 * G p.2 * Real.exp (e p.1 p.2) ∂ν.prod ν

/-- **Gaussian domination** (I5; the theorem of Fröhlich, Simon and Spencer for Lemma 5.9(i), line 1083). On a torus of even side, without cutoff, at any mass and in a uniform field of any sign,
`E[e^{⟨Av,φ⟩}] ≤ e^{⟨v,Av⟩/2}` for every `v`.

It gives `InfraredBound.partTorus`: for `∑f = 0` put `v = s A⁻¹f`, so that `Av = sf`; the mean of `⟨f,φ⟩` is zero by translation invariance; compare the terms of order `s²`.
Route: let `Z(v) = ∫ e^{-⟨φ-v,A(φ-v)⟩/2} ∏ρ(dφ(x))`, where `ρ` contains the mass, the quartic term and the field; the claim is `Z(v) ≤ Z(0)`. By `ReflectedCoupling` and `TorusKernelReflectionPositive` with `k = 1`,
`Z(v)² ≤ Z(v₊)Z(v₋)`, where `v_±` is `v` on one half, reflected to the other. Consider the finitely many functions with values in the range of `v`. Among those with the largest `Z` take one with the fewest nearest-neighbour
bonds on which it is not constant. If there is such a bond, reflect in the plane through its middle: `v₊` and `v₋` are maximal as well, and one of them has fewer such bonds. So the function is constant, and `Z` of a constant is
`Z(0)`, since `A1 = 0`. Uses `ReflectedCoupling`, `TorusKernelReflectionPositive`, `KernelRowSums`. Port: phi44 `Proofs/S9/Infrared` (nearest-neighbour case). Size 700. -/
def GaussianDomination.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam h : ℝ), IsFerroParam g (-lam) → ∀ (N : ℕ) [NeZero N], Even N → ∀ v : TorusField N,
    let Av : TorusField N := fun x => ∑ y, torusKineticKernel N ε (x - y) * v y
    Integrable (fun φ => Real.exp (∑ x, Av x * φ x)) (torusLaw N ε g lam 0 fun _ => h) ∧
    ∫ φ, Real.exp (∑ x, Av x * φ x) ∂(torusLaw N ε g lam 0 fun _ => h) ≤ Real.exp ((∑ x, v x * Av x) / 2)

end Phi44Eps
