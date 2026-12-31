module

public import Phi44Eps.Proofs.S19.Gauss.Weights
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The mean of the field at a source

Paper `paper/phi44eps.tex`, lines 8376–8384. With `m(k) = E_{r,k}[φ]` the difference `m̃(k) = G_r k - m(k)` satisfies `|m̃(k)(x)| ≤ C ε d_r⁻¹ r^{-(3+α)/2} (1+|k|_{r,x})^9`: its derivative along `θ ↦ θk`
is `(G_r - G_r(θk)) k`, whose rows are bounded by Definition 15.2(ii).
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace Phi44Eps.Proofs.GaussReduction

variable {B : UpperBlock} {C c : ℝ}

/-- `m̃(k) = G_r k - m(k)`. -/
@[expose] noncomputable def meanDefect (B : UpperBlock) (k : B.Fld) : B.Fld := B.G 0 *ᵥ k - fieldMean (B.law k)

private theorem symm_cut (H : BlockBds C c B) : (torusMatrix B.N B.ε B.lam (torusCutKernel B.N B.ε B.r)).IsSymm :=
  (ObsEnergy.isFerromagnetic_torusMatrix_cut ⟨H.contractive.nonneg, H.contractive.le⟩ B.lam H.contractive.pos).1

private theorem fieldMean_zero (H : BlockBds C c B) (x : TorusSite B.N) : fieldMean (B.law 0) x = 0 := by
  have h1 := Sources.ferroLaw_map_neg H.contractive.ferroParam.1 (-B.lam) (torusMatrix B.N B.ε B.lam (torusCutKernel B.N B.ε B.r)) 0
  rw [neg_zero] at h1
  have h2 : fieldMean (B.law 0) x = -fieldMean (B.law 0) x := by
    have h3 : ∫ φ, φ x ∂(B.law 0).map (fun φ => -φ) = ∫ φ, (-φ) x ∂B.law 0 :=
      integral_map (by fun_prop) (by fun_prop : Measurable fun φ : B.Fld => φ x).aestronglyMeasurable
    have h4 : (B.law 0).map (fun φ => -φ) = B.law 0 := h1
    rw [h4] at h3
    simp only [Pi.neg_apply, integral_neg] at h3
    exact h3
  linarith

private theorem hasDerivAt_mean (H : BlockBds C c B) (k : B.Fld) (x : TorusSite B.N) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => fieldMean (B.law (t • k)) x) (∑ y, B.G (θ • k) x y * k y) θ := by
  have h := (fieldDerivatives (TorusSite B.N) B.g (-B.lam) _ (θ • k) k H.contractive.ferroParam (symm_cut H)).2.1 x
  have h1 : HasDerivAt (fun t : ℝ => t - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
  have h2 := HasDerivAt.comp_of_eq θ h h1 (sub_self θ).symm
  rw [mul_one] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change fieldMean (B.law (t • k)) x = fieldMean (B.law (θ • k + (t - θ) • k)) x
  rw [← add_smul, add_sub_cancel]

private theorem wr_smul_le (H : BlockBds C c B) (k : B.Fld) (x : TorusSite B.N) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : B.wr (θ • k) x ≤ B.wr k x := by
  refine add_le_add_right ?_ 1
  unfold torusSourceAmplitude amplitudeFrom
  refine ciSup_mono (Set.finite_range _).bddAbove fun z => ?_
  have h2 : 0 < 1 + torusNorm (z - x) / B.r := by have := FiniteSet.torusNorm_nonneg (z - x); have := H.contractive.pos; positivity
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg H.contractive.pos.le _)) h2.le
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

theorem abs_meanDefect_le (H : BlockBds C c B) (k : B.Fld) (x : TorusSite B.N) : |meanDefect B k x| ≤ C * B.ε / B.d * srcUnit B * B.wr k x ^ 9 := by
  have hs := (srcUnit_pos H).le
  have hw := zero_le_one.trans (one_le_wr H k x)
  have hC := zero_le_one.trans H.one_le_C
  have hd := H.d_pos
  have hε := H.eps_pos
  have hφ (θ : ℝ) : HasDerivAt (fun t : ℝ => t * (B.G 0 *ᵥ k) x - fieldMean (B.law (t • k)) x) ((B.G 0 *ᵥ k) x - ∑ y, B.G (θ • k) x y * k y) θ :=
    ((hasDerivAt_mul_const _).congr_deriv rfl).sub (hasDerivAt_mean H k x θ)
  have hb (θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) : ‖(B.G 0 *ᵥ k) x - ∑ y, B.G (θ • k) x y * k y‖ ≤ C * B.ε / B.d * srcUnit B * B.wr k x ^ 9 := by
    have e : (B.G 0 *ᵥ k) x - ∑ y, B.G (θ • k) x y * k y = ∑ y, (B.G 0 x y - B.G (θ • k) x y) * k y := by
      simp only [Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib]
    rw [e, Real.norm_eq_abs]
    calc _ ≤ ∑ y, srcUnit B * B.wr k x * ((1 + torusNorm (x - y) / B.r) * |B.G 0 x y - B.G (θ • k) x y|) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_source_le H k x y) (abs_nonneg _)).trans_eq (by ring)
      _ ≤ srcUnit B * B.wr k x * (C * B.ε / B.d * B.wr k x ^ 8) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ((H.source (θ • k) x).trans ?_) (mul_nonneg hs hw)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_wr H _ x)) (wr_smul_le H k x hθ.1 hθ.2.le) 8) (by positivity)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun θ _ => (hφ θ).hasDerivWithinAt) hb
  simp only [one_mul, one_smul, zero_mul, zero_smul, fieldMean_zero H, sub_zero] at h
  exact h

end Phi44Eps.Proofs.GaussReduction
