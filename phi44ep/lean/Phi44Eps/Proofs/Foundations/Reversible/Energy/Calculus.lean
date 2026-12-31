module

public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Potential
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith

/-!
# Directional derivatives and integration by parts in the Gibbs law

The generator `L = Δ - ∇V · ∇` and the integrated identities behind the integration by parts.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped Gradient ContDiff Laplacian

namespace Phi44Eps.Proofs.Reversible.Energy

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The derivative of `f` in the direction `v`. -/
@[expose] def dd (v : E) (f : E → F) (x : E) : F := fderiv ℝ f x v

/-- The generator `L = Δ - ∇V · ∇`, acting on functions with values in a vector space.
On fields it is the operator `L ⊗ 1`. -/
@[expose] def generator (V : E → ℝ) (f : E → F) (x : E) : F := Δ f x - fderiv ℝ f x (∇ V x)

omit [FiniteDimensional ℝ E] in
theorem contDiff_dd {n m : ℕ∞ω} {f : E → F} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (dd v f) :=
  (hf.fderiv_right h).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
theorem compact_dd {f : E → F} (hf : HasCompactSupport f) (v : E) : HasCompactSupport (dd v f) :=
  hf.fderiv_apply (𝕜 := ℝ) v

theorem inner_gradient_dd (f : E → ℝ) (x v : E) : ⟪∇ f x, v⟫_ℝ = dd v f x := inner_gradient_left

section Basis

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

theorem laplacian_eq_sum_dd {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    Δ f x = ∑ i, dd (b i) (dd (b i) f) x := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, dd]
  change _ = fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b i)
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

theorem fderiv_gradient_eq_sum (V : E → ℝ) (f : E → F) (x : E) :
    fderiv ℝ f x (∇ V x) = ∑ i, dd (b i) V x • dd (b i) f x := by
  conv_lhs => rw [← b.sum_repr' (∇ V x), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_comm, inner_gradient_dd]
  rfl

theorem generator_eq_sum (V : E → ℝ) {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    generator V f x = ∑ i, (dd (b i) (dd (b i) f) x - dd (b i) V x • dd (b i) f x) := by
  rw [generator, laplacian_eq_sum_dd b hf, fderiv_gradient_eq_sum b, Finset.sum_sub_distrib]

end Basis

variable {V : E → ℝ}

theorem continuous_generator (hV : ContDiff ℝ 1 V) {f : E → F} (hf : ContDiff ℝ 2 f) :
    Continuous (generator V f) := by
  have h := generator_eq_sum (stdOrthonormalBasis ℝ E) V hf
  rw [funext h]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (contDiff_dd (contDiff_dd hf (m := 1) (by norm_num) _) (m := 0)
    (by norm_num) _).continuous.sub ((contDiff_dd hV (m := 0) (by norm_num) _).continuous.smul
      (contDiff_dd hf (m := 1) (by norm_num) _).continuous)

theorem compact_generator (V : E → ℝ) {f : E → F} (hc : HasCompactSupport f) :
    HasCompactSupport (generator V f) := by
  refine hc.mono' fun x hx => ?_
  by_contra hn
  apply hx
  have h0 : f =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  have h1 : Δ f x = 0 := by
    rw [(laplacian_congr_nhds h0).eq_of_nhds]
    exact congrFun (laplacian_const (c := (0 : F))) x
  rw [generator, h1, h0.fderiv_eq]
  simp

section Integration

variable [MeasurableSpace E] [BorelSpace E]

/-- A compactly supported `C¹` function has derivatives of zero integral. -/
theorem integral_dd_eq_zero {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : E) :
    ∫ x, dd v φ x = 0 := by
  have hd : Integrable (dd v φ) :=
    (contDiff_dd hφ (m := 0) (by norm_num) v).continuous.integrable_of_hasCompactSupport
      (compact_dd hc v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun _ : E => (1 : ℝ)) (g := φ) (v := v) (by simp)
    (by simp only [one_mul]; exact hd)
    (by simpa only [one_mul] using hφ.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by norm_num) x)
  simpa [dd] using h

/-- Integration by parts in the law `Z⁻¹ exp(-V)`. -/
theorem integral_dd_gibbs (hV : ContDiff ℝ 1 V) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (v : E) :
    ∫ x, dd v φ x ∂gibbs V = ∫ x, dd v V x * φ x ∂gibbs V := by
  rw [integral_gibbs, integral_gibbs]
  congr 1
  have he : ContDiff ℝ 1 fun x => Real.exp (-V x) := hV.neg.exp
  have hp : ContDiff ℝ 1 fun x => Real.exp (-V x) * φ x := he.mul hφ
  have h0 := integral_dd_eq_zero hp hc.mul_left v
  have hpt (x : E) : dd v (fun x => Real.exp (-V x) * φ x) x =
      Real.exp (-V x) * dd v φ x - Real.exp (-V x) * (dd v V x * φ x) := by
    have h1 : HasFDerivAt (fun x => Real.exp (-V x)) (Real.exp (-V x) • -fderiv ℝ V x) x :=
      ((hV.differentiable (by norm_num) x).hasFDerivAt.neg).exp
    have h2 : HasFDerivAt (fun x => Real.exp (-V x) * φ x) _ x :=
      h1.mul (hφ.differentiable (by norm_num) x).hasFDerivAt
    rw [dd, h2.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, neg_apply, dd]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub] at h0
  · exact sub_eq_zero.mp h0
  · exact (he.continuous.mul (contDiff_dd hφ (m := 0) (by norm_num) v).continuous
      ).integrable_of_hasCompactSupport (compact_dd hc v).mul_left
  · exact (he.continuous.mul ((contDiff_dd hV (m := 0) (by norm_num) v).continuous.mul
      hφ.continuous)).integrable_of_hasCompactSupport hc.mul_left.mul_left

end Integration

end Phi44Eps.Proofs.Reversible.Energy
