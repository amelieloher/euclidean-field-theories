module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Background: powers of a symmetric contraction for a positive semidefinite form (survey row A2)

Paper `paper/phi44eps.tex`, lines 4104–4142, the proof of Lemma 11.6. The paper takes the Hilbert space of the form and the spectral theorem for the shift `S`. The moments `(a,S^na)` are moments of a measure on `[0,1]`, which is elementary; so no completion and no
functional calculus is needed.
-/

@[expose] public section

open MeasureTheory Finset

namespace Phi44Eps

/-- **The moment problem on `[0,1]`** (A2). A bounded sequence `s` for which the forms `∑ c_ic_js_{i+j}` and `∑ c_ic_js_{i+j+1}` are nonnegative is the sequence of moments of a finite measure on `[0,1]`.
Route: solve the truncated problems with the matrix of multiplication by `t` on polynomials (finite-dimensional spectral theorem), and a weak limit; boundedness puts the measure in `[0,1]`.
Port: phi44 `Proofs/S1011/Slices/{Gram,Hankel}.lean`, `exists_moment_measure`, 641 lines. Size 60. -/
def HankelMoment.Stmt : Prop :=
  ∀ s : ℕ → ℝ, (∃ C : ℝ, ∀ n, |s n| ≤ C) →
    (∀ (n : ℕ) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * s (i + j)) → (∀ (n : ℕ) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * s (i + j + 1)) →
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc 0 1)ᶜ = 0 ∧ ∀ n : ℕ, ∫ t, t ^ n ∂μ = s n

/-- **Complex powers of the shift** (A2; lines 4119–4141). Let `B` be a symmetric positive semidefinite form on a real vector space, and `S` a linear map that is symmetric for `B`, with `B(a,Sa) ≥ 0`, and such that `B(S^ka,S^ka)` is bounded in `k` for every `a`. For all `a`, `b`
there is a holomorphic function `F` on `{Re w > 0}` with `F(j) = B(a,S^jb)` for the integers `j ≥ 1` and `|F(w)|² ≤ B(a,a)B(b,b)`.

In the use `B(a,b) = ∑ a(y)b(y')G_∞(y'-ϑy)`, `a = S^lδ₀`, `b = S^lδ_z`, and `w` is replaced by `n-2l+w`. The point `w = 0` is left out, since the spectrum of `S` may contain `0`.
Route: `s_k = B(a+λb, S^k(a+λb))` satisfies the hypotheses of `HankelMoment`: `B(p(S)a,p(S)a) ≥ 0` and `B(p(S)a,Sp(S)a) ≥ 0`; it is bounded. By polarisation `B(a,S^jb) = ∫t^jdμ` with a signed measure `μ = (μ_{a+b}-μ_{a-b})/4` on `[0,1]`; put `F(w) = ∫_{(0,1]}t^wdμ`. The bound:
the measures `μ_{xa+yb}` are quadratic in `(x,y)` (moments determine measures on `[0,1]`), so `|μ_{a,b}(E)|² ≤ μ_a(E)μ_b(E)` for every Borel set, hence `|∫f dμ_{a,b}|² ≤ ∫|f|dμ_a ∫|f|dμ_b`. Uses `HankelMoment`. Size 350. -/
def SymmetricContractionPowers.Stmt : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) (S : V →ₗ[ℝ] V),
    (∀ a b, B a b = B b a) → (∀ a, 0 ≤ B a a) → (∀ a b, B (S a) b = B a (S b)) → (∀ a, 0 ≤ B a (S a)) → (∀ a, ∃ C : ℝ, ∀ k : ℕ, B ((S ^ k) a) ((S ^ k) a) ≤ C) →
      ∀ a b : V, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {w | 0 < w.re} ∧ (∀ j : ℕ, 1 ≤ j → F j = (B a ((S ^ j) b) : ℝ)) ∧ ∀ w : ℂ, 0 < w.re → ‖F w‖ ^ 2 ≤ B a a * B b b

end Phi44Eps
