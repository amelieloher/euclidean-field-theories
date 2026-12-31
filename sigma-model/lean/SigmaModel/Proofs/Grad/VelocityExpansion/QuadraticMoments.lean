module

public import SigmaModel.Proofs.Grad.VelocityExpansion.Covariance
public import SigmaModel.Proofs.Grad.VelocityExpansion.MomentCalculus

/-!
# Quadratic integral estimates for GradVelocityExpansion
P2:L3365–3379. The first-order error enters through its mean, and the second-order
error through a product of two moment bounds.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.GradVelocityExpansion

open Grad GradVelocityPositiveForms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

private theorem integrable_norm_sq {f : Ω → Amb n} (hf : MemLp f 2 μ) :
    Integrable (fun z => ‖f z‖^2) μ := by
  have hi := hf.integrable_norm_pow (p := 2) (by decide)
  exact hi

theorem integral_norm_sq_sub_le {f g : Ω → Amb n} {A B C : ℝ}
    (hf : MomentBound μ 2 f A) (hg : MomentBound μ 2 g B)
    (he : MomentBound μ 2 (fun z => f z - g z) C) :
    |(∫ z, ‖f z‖^2 ∂μ) - (∫ z, ‖g z‖^2 ∂μ)| ≤ C * (A+B) := by
  have hfi := integrable_norm_sq hf.mem
  have hgi := integrable_norm_sq hg.mem
  rw [← integral_sub hfi hgi]
  have hs := hf.norm.add hg.norm (by norm_num)
  have hh := integral_error_le (A := 1) (hfi.sub hgi).aestronglyMeasurable
    he.mem hs.mem zero_le_one (ae_of_all μ fun z => ?_)
  · rw [one_mul] at hh
    exact hh.2.trans (mul_le_mul he.bound hs.bound (lp_nonneg _ _) he.nonneg)
  · change |‖f z‖^2-‖g z‖^2| ≤ _
    rw [one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖f z‖+‖g z‖),
      sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f z‖+‖g z‖)]
    rw [mul_comm ‖f z-g z‖]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (by positivity)

theorem integral_norm_sq_centered [IsProbabilityMeasure μ] {f : Ω → Amb n}
    (t : Amb n) (hf : MemLp f 2 μ) :
    (∫ z, ‖f z‖^2 ∂μ) =
      ‖t‖^2 + 2 * inner ℝ t (∫ z, (f z - t) ∂μ) + ∫ z, ‖f z-t‖^2 ∂μ := by
  have hr : MemLp (fun z => f z - t) 2 μ := hf.sub (memLp_const t)
  have hri : Integrable (fun z => f z - t) μ := hr.integrable (by norm_num)
  have hir : Integrable (fun z => inner ℝ t (f z-t)) μ :=
    (hr.const_inner t).integrable (by norm_num)
  have hrs := integrable_norm_sq hr
  have hfun : (fun z => ‖f z‖^2) =
      fun z => ‖t‖^2 + 2 * inner ℝ t (f z-t) + ‖f z-t‖^2 := by
    funext z
    conv_lhs => rw [show f z = t + (f z-t) by abel, norm_add_sq_real]
  have hi' : Integrable (fun z => ‖t‖^2 + 2 * inner ℝ t (f z-t)) μ :=
    (integrable_const _).add (hir.const_mul _)
  rw [hfun, integral_add hi' hrs,
    integral_add (integrable_const _) (hir.const_mul _), integral_const,
    integral_const_mul, integral_inner hri t]
  simp

theorem integrable_area {f s : Ω → Amb n} (hf : MemLp f 4 μ) (hs : MemLp s 4 μ) :
    Integrable (fun z => area (f z) (s z)) μ := by
  have hF : MomentBound μ 4 f (euclidLp μ 4 f) := ⟨hf, le_rfl⟩
  have hS : MomentBound μ 4 s (euclidLp μ 4 s) := ⟨hs, le_rfl⟩
  have hF' : MemLp (fun z => ‖f z‖*‖f z‖) 2 μ := (hF.product hF).mem
  have hS' : MemLp (fun z => ‖s z‖*‖s z‖) 2 μ := (hS.product hS).mem
  have hi := hF'.integrable_mul hS'
  refine hi.mono' ?_ (ae_of_all μ fun z => ?_)
  · unfold area
    exact ((hf.aestronglyMeasurable.norm.pow _).mul (hs.aestronglyMeasurable.norm.pow _)).sub
      ((hf.aestronglyMeasurable.inner hs.aestronglyMeasurable).pow _)
  · have h := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (f z) (s z)) 2
    rw [sq_abs, mul_pow] at h
    unfold area
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h)]
    change _ ≤ (‖f z‖*‖f z‖)*(‖s z‖*‖s z‖)
    nlinarith only [sq_nonneg (inner ℝ (f z) (s z)),
      show ‖f z‖^2*‖s z‖^2 = (‖f z‖*‖f z‖)*(‖s z‖*‖s z‖) by ring]

theorem integral_area_sub_left {f : Ω → Amb n} {s : Ω → Amb n} (u : Amb n)
    [IsProbabilityMeasure μ] {A B S : ℝ}
    (hf : MomentBound μ 4 f A) (he : MomentBound μ 4 (fun z => f z-u) B)
    (hs : MomentBound μ 4 s S) :
    |(∫ z, area (f z) (s z) ∂μ) - (∫ z, area u (s z) ∂μ)| ≤
      2 * (A+‖u‖) * B * S^2 := by
  have hc := MomentBound.const (μ := μ) 4 (by norm_num) u
  have hi := integrable_area hf.mem hs.mem
  have hj := integrable_area hc.mem hs.mem
  rw [← integral_sub hi hj]
  have h₁ := (hf.norm.add hc.norm (by norm_num)).product he
  have h₂ := hs.product hs
  have hh := integral_error_le (A := 2) (hi.sub hj).aestronglyMeasurable h₁.mem h₂.mem
    (by norm_num) (ae_of_all μ fun z => ?_)
  · calc
      _ ≤ 2 * (euclidLp μ 2 _ * euclidLp μ 2 _) := hh.2
      _ ≤ 2 * (((A+‖u‖)*B)*(S*S)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h₁.bound h₂.bound (lp_nonneg _ _) h₁.nonneg) (by norm_num)
      _ = _ := by ring
  · have h := norm_area_error (a := f z) (b := u) (s := s z) (t := s z)
    simp only [sub_self, norm_zero, mul_zero, add_zero] at h
    simp only [Real.norm_of_nonneg (show 0 ≤ ‖f z‖+‖u‖ by positivity),
      Real.norm_of_nonneg (show 0 ≤ (‖f z‖+‖u‖)*‖f z-u‖ by positivity),
      Real.norm_of_nonneg (show 0 ≤ ‖s z‖*‖s z‖ by positivity)]
    exact h.trans_eq (by ring)

theorem integral_area_sub_right [IsProbabilityMeasure μ] {s t : Ω → Amb n}
    (u : Amb n) {A B C : ℝ} (hs4 : MemLp s 4 μ) (ht4 : MemLp t 4 μ)
    (hs : MomentBound μ 2 s A) (ht : MomentBound μ 2 t B)
    (he : MomentBound μ 2 (fun z => s z-t z) C) :
    |(∫ z, area u (s z) ∂μ) - (∫ z, area u (t z) ∂μ)| ≤ 2*‖u‖^2*(A+B)*C := by
  have hc := MomentBound.const (μ := μ) 4 (by norm_num) u
  have hi := integrable_area hc.mem hs4
  have hj := integrable_area hc.mem ht4
  rw [← integral_sub hi hj]
  have h₁ := hs.norm.add ht.norm (by norm_num)
  have hh := integral_error_le (A := 2*‖u‖^2) (hi.sub hj).aestronglyMeasurable h₁.mem he.mem
    (by positivity) (ae_of_all μ fun z => ?_)
  · calc
      _ ≤ (2*‖u‖^2) * (euclidLp μ 2 _ * euclidLp μ 2 _) := hh.2
      _ ≤ (2*‖u‖^2) * ((A+B)*C) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h₁.bound he.bound (lp_nonneg _ _) h₁.nonneg) (by positivity)
      _ = _ := by ring
  · have h := norm_area_error (a := u) (b := u) (s := s z) (t := t z)
    simp only [sub_self, norm_zero, mul_zero, zero_mul, zero_add] at h
    simp only [Real.norm_of_nonneg (show 0 ≤ ‖s z‖+‖t z‖ by positivity)]
    exact h.trans_eq (by ring)

end SigmaModel.GradVelocityExpansion

