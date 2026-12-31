module

public import SigmaModel.Statements.Entropy.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EntropyRectangleInterpolation (P2:L5282)
-/

public section

open Set Complex Metric Bornology

namespace SigmaModel

namespace EntropyRectangle

private noncomputable def barrier (κ : ℝ) (z : ℂ) : ℂ :=
  Complex.sinh ((κ : ℂ) * (2 - z)) / (Real.sinh (2 * κ) : ℂ)

private theorem sinh_re (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
  rw [Complex.sinh, Complex.div_re, Real.sinh_eq]
  simp [Complex.exp_re, Real.cos_neg]
  ring

private theorem barrier_re (κ : ℝ) (z : ℂ) :
    (barrier κ z).re =
      Real.sinh (κ * (2 - z.re)) * Real.cos (κ * z.im) / Real.sinh (2 * κ) := by
  rw [barrier, div_ofReal_re, sinh_re]
  simp [Complex.mul_re, Complex.mul_im, mul_neg, Real.cos_neg]

private theorem barrier_left {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z.re = 0) :
    (barrier κ z).re ≤ 1 := by
  have hs : 0 < Real.sinh (2 * κ) := Real.sinh_pos_iff.mpr (by positivity)
  rw [barrier_re, hz, sub_zero, mul_comm κ 2, div_le_one hs]
  exact mul_le_of_le_one_right hs.le (Real.cos_le_one _)

private theorem barrier_other {δ κ : ℝ} (hκδ : κ * δ = Real.pi / 2) {z : ℂ}
    (hz : z.re = 2 ∨ z.im = -δ ∨ z.im = δ) : (barrier κ z).re = 0 := by
  rw [barrier_re]
  rcases hz with h | h | h
  · simp [h]
  · simp [h, hκδ, Real.cos_neg]
  · simp [h, hκδ]

private theorem barrier_centre (κ : ℝ) :
    (barrier κ 1).re = Real.sinh κ / Real.sinh (2 * κ) := by
  rw [barrier_re]
  norm_num

private theorem rectangle_max {δ : ℝ} (hδ : 0 < δ) {G : ℂ → ℂ} {b : ℝ}
    (hd : DifferentiableOn ℂ G {z | 0 < z.re ∧ z.re < 2 ∧ |z.im| < δ})
    (hc : ContinuousOn G {z | 0 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ δ})
    (hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → |z.im| ≤ δ →
      (z.re = 0 ∨ z.re = 2 ∨ z.im = -δ ∨ z.im = δ) → ‖G z‖ ≤ b) :
    ‖G 1‖ ≤ b := by
  let U := Ioo (0 : ℝ) 2 ×ℂ Ioo (-δ) δ
  have hU : U = {z : ℂ | 0 < z.re ∧ z.re < 2 ∧ |z.im| < δ} := by
    ext z
    change (0 < z.re ∧ z.re < 2) ∧ (-δ < z.im ∧ z.im < δ) ↔ _
    simp only [mem_ofPred_eq, abs_lt, and_assoc]
  have hK : closure U = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ δ} := by
    dsimp [U]
    rw [closure_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 2),
      closure_Ioo (by linarith : -δ ≠ δ)]
    ext z
    change (0 ≤ z.re ∧ z.re ≤ 2) ∧ (-δ ≤ z.im ∧ z.im ≤ δ) ↔ _
    simp only [mem_ofPred_eq, abs_le, and_assoc]
  have hdc : DiffContOnCl ℂ G U := ⟨hU.symm ▸ hd, hK.symm ▸ hc⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _) : IsBounded U) hdc ?_ ?_
  · intro z hz
    have hzK := frontier_subset_closure hz
    rw [hK] at hzK
    apply hb z hzK.1 hzK.2.1 hzK.2.2
    change z ∈ frontier (Ioo (0 : ℝ) 2 ×ℂ Ioo (-δ) δ) at hz
    rw [frontier_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 2),
      closure_Ioo (by linarith : -δ ≠ δ), frontier_Ioo (by norm_num : (0 : ℝ) < 2),
      frontier_Ioo (by linarith : -δ < δ)] at hz
    rcases hz with h | h
    · exact Or.inr (Or.inr (by simpa using h.2))
    · rcases (show z.re = 0 ∨ z.re = 2 by simpa using h.1) with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
  · rw [hK]
    simp [hδ.le]

private theorem weighted_max {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hκδ : κ * δ = Real.pi / 2) {F : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hd : DifferentiableOn ℂ F {z | 0 < z.re ∧ z.re < 2 ∧ |z.im| < δ})
    (hc : ContinuousOn F {z | 0 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ δ})
    (hb : ∀ z ∈ {z | 0 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ δ}, ‖F z‖ ≤ b)
    (hl : ∀ y : ℝ, |y| ≤ δ → ‖F (y * I)‖ ≤ a) :
    Real.exp ((Real.log b - Real.log a) * (barrier κ 1).re) * ‖F 1‖ ≤ b := by
  let L := Real.log b - Real.log a
  have hL : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log ha hab)
  let W : ℂ → ℂ := fun z => Complex.exp ((L : ℂ) * barrier κ z)
  have hw : Differentiable ℂ W := by
    unfold W barrier
    fun_prop
  have hn : ∀ z : ℂ, ‖W z‖ = Real.exp (L * (barrier κ z).re) := by
    intro z
    change ‖Complex.exp ((L : ℂ) * barrier κ z)‖ = _
    rw [Complex.norm_exp]
    simp [mul_re]
  have h := rectangle_max hδ (hw.differentiableOn.mul hd)
    (hw.continuous.continuousOn.mul hc) (b := b) (G := fun z => W z * F z) (by
      intro z hz₀ hz₂ hzi hboundary
      rw [norm_mul, hn]
      rcases hboundary with hleft | hother
      · have hz : z = (z.im : ℂ) * I := by
          apply Complex.ext <;> simp [hleft]
        have hfz : ‖F z‖ ≤ a := hz.symm ▸ hl z.im hzi
        calc
          Real.exp (L * (barrier κ z).re) * ‖F z‖ ≤ Real.exp L * a := by
            gcongr
            exact (mul_le_of_le_one_right hL (barrier_left hκ hleft))
          _ = b := by
            rw [show L = Real.log b - Real.log a from rfl, Real.exp_sub,
              Real.exp_log (ha.trans_le hab), Real.exp_log ha]
            field_simp
      · rw [barrier_other hκδ hother, mul_zero, Real.exp_zero, one_mul]
        exact hb z ⟨hz₀, hz₂, hzi⟩)
  simpa only [norm_mul, hn] using h

end EntropyRectangle

theorem EntropyRectangleInterpolation.proof : EntropyRectangleInterpolation.Stmt := by
  intro δ hδ
  let κ := Real.pi / (2 * δ)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκδ : κ * δ = Real.pi / 2 := by
    dsimp [κ]
    field_simp
  let ω := Real.sinh κ / Real.sinh (2 * κ)
  have hs : 0 < Real.sinh (2 * κ) := Real.sinh_pos_iff.mpr (by positivity)
  refine ⟨ω, div_pos (Real.sinh_pos_iff.mpr hκ) hs, (div_lt_one hs).mpr ?_, ?_⟩
  · exact Real.sinh_lt_sinh.mpr (by linarith)
  intro F a b ha hab U K hd hc hb hl
  have h := EntropyRectangle.weighted_max hδ hκ hκδ ha hab hd hc hb hl
  rw [EntropyRectangle.barrier_centre] at h
  change Real.exp ((Real.log b - Real.log a) * ω) * ‖F 1‖ ≤ b at h
  have hp : 0 < Real.exp ((Real.log b - Real.log a) * ω) := Real.exp_pos _
  calc
    ‖F 1‖ ≤ b / Real.exp ((Real.log b - Real.log a) * ω) :=
      (le_div_iff₀ hp).mpr (by simpa [mul_comm] using h)
    _ = Real.exp (Real.log b) / Real.exp ((Real.log b - Real.log a) * ω) := by
      rw [Real.exp_log (ha.trans_le hab)]
    _ = a ^ ω * b ^ (1 - ω) := by
      rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos (ha.trans_le hab), ← Real.exp_add,
        ← Real.exp_sub]
      congr 1
      ring

end SigmaModel
