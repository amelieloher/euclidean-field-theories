module

public import SigmaModel.Statements.Model.Edge
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# TransferEdge

The real local quotients have the upper spectral edge of the completed sector
(L285–L298, L6612–L6623).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem real_diagonal (A : H →L[ℂ] H) (x y : H)
    (hxy : (inner ℂ x (A y)).im = 0) (hyx : (inner ℂ y (A x)).im = 0) :
    A.reApplyInnerSelf (x + Complex.I • y) = A.reApplyInnerSelf x + A.reApplyInnerSelf y := by
  have diagonal (z : H) : A.reApplyInnerSelf z = (inner ℂ z (A z)).re := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
    rfl
  simp only [diagonal, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hxy, hyx]

variable [CompleteSpace H]

private theorem test_quadratic {n : ℕ} {μ : Measure (Config (Site 0 0) n)} {S}
    {J : (Config (Site 0 0) n → ℝ) → H} {T : H →L[ℂ] H}
    (h : IsPlaneTransfer μ S J T) {F} (hF : IsTransferTest μ S F) :
    ‖J F‖ ^ 2 = reflForm μ F F ∧
      T.reApplyInnerSelf (J F) = reflForm μ F (fun q => F (shiftOne q)) := by
  constructor
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h.pairing F F hF hF]
    rfl
  · rw [T.reApplyInnerSelf_apply, inner_re_symm, h.shift_pairing F F hF hF]
    rfl

omit [CompleteSpace H] in
private theorem norm_sq_add_imaginary (x y : H) (hxy : (inner ℂ x y).im = 0)
    (hyx : (inner ℂ y x).im = 0) :
    ‖x + Complex.I • y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := real_diagonal (ContinuousLinearMap.id ℂ H) x y hxy hyx
  simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq] using h

private theorem dense_quadratic_bound {n : ℕ} {μ : Measure (Config (Site 0 0) n)} {S}
    {J : (Config (Site 0 0) n → ℝ) → H} {T : H →L[ℂ] H}
    (h : IsPlaneTransfer μ S J T) {b : ℝ}
    (hb : b ∈ upperBounds (transferRatios μ S)) (v : H) :
    T.reApplyInnerSelf v ≤ b * ‖v‖ ^ 2 := by
  have onTest (F) (hF : IsTransferTest μ S F) :
      T.reApplyInnerSelf (J F) ≤ b * ‖J F‖ ^ 2 := by
    by_cases hz : J F = 0
    · simp [hz, ContinuousLinearMap.reApplyInnerSelf_apply]
    have hq := test_quadratic h hF
    rw [hq.1, hq.2]
    have hp : 0 < reflForm μ F F := hq.1 ▸ pow_pos (norm_pos_iff.mpr hz) 2
    apply (div_le_iff₀ hp).mp
    exact hb ⟨F, hF.1, hF.2.1, hF.2.2, hp, rfl⟩
  have closed : IsClosed {v : H | T.reApplyInnerSelf v ≤ b * ‖v‖ ^ 2} := by
    apply isClosed_le
    · exact Complex.continuous_re.comp (T.continuous.inner continuous_id)
    · exact continuous_const.mul (continuous_norm.pow 2)
  have hc : {v | ∃ F G, IsTransferTest μ S F ∧ IsTransferTest μ S G ∧
      v = J F + Complex.I • J G} ⊆ {v | T.reApplyInnerSelf v ≤ b * ‖v‖ ^ 2} := by
    rintro v ⟨F, G, hF, hG, rfl⟩
    change T.reApplyInnerSelf _ ≤ b * ‖_‖ ^ 2
    rw [ real_diagonal T _ _ (by simp [h.shift_pairing F G hF hG])
      (by simp [h.shift_pairing G F hG hF]),
    norm_sq_add_imaginary _ _ (by simp [h.pairing F G hF hG])
      (by simp [h.pairing G F hG hF]), mul_add]
    exact add_le_add (onTest F hF) (onTest G hG)
  exact closure_minimal hc closed (h.dense v)

private theorem transferEdge.{u} : TransferEdge.Stmt.{u} := by
  intro n μ S H _ _ _ J T h ρ
  obtain hsub | hnon := subsingleton_or_nontrivial H
  · have hr : transferRatios μ S = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro b ⟨F, hl, hs, hc, hp, -⟩
      have hq := (test_quadratic h ⟨hl, hs, hc⟩).1
      rw [Subsingleton.elim (J F) 0, norm_zero, zero_pow (by decide)] at hq
      exact hp.ne' hq.symm
    have hspec : spectrum ℝ T = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun b => spectrum.notMem_iff.mpr ?_
      have heq : algebraMap ℝ (H →L[ℂ] H) b - T = 1 := Subsingleton.elim _ _
      exact heq ▸ isUnit_one
    rw [hr, hspec]
  · have upper : upperBounds (transferRatios μ S) = Set.Ici ‖T‖ := by
      ext b
      constructor
      · intro hb
        have hv := dense_quadratic_bound h hb
        obtain ⟨v, hv0⟩ := exists_ne (0 : H)
        have hb0 : 0 ≤ b := nonneg_of_mul_nonneg_left
          ((h.positive.re_inner_nonneg_left v).trans (hv v))
          (pow_pos (norm_pos_iff.mpr hv0) 2)
        change ‖T‖ ≤ b
        rw [T.norm_eq_iSup_rayleighQuotient h.positive.isSymmetric]
        refine ciSup_le fun x => ?_
        change |T.reApplyInnerSelf x / ‖x‖ ^ 2| ≤ b
        have hpos : 0 ≤ T.reApplyInnerSelf x := h.positive.re_inner_nonneg_left x
        rw [abs_of_nonneg (div_nonneg hpos (sq_nonneg ‖x‖))]
        by_cases hx : x = 0
        · simpa [hx] using hb0
        exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr (hv x)
      · intro hb
        rintro b' ⟨F, hl, hs, hc, hp, rfl⟩
        have hq := test_quadratic h ⟨hl, hs, hc⟩
        rw [← hq.1, ← hq.2]
        exact (le_abs_self _).trans ((T.rayleighQuotient_le_norm _).trans hb)
    have hmax : IsGreatest (spectrum ℝ T) ‖T‖ := by
      refine ⟨CStarAlgebra.norm_mem_spectrum_of_nonneg T
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr h.positive), ?_⟩
      exact fun x hx => (le_abs_self x).trans (spectrum.norm_le_norm_of_mem hx)
    have eqUpper : upperBounds (spectrum ℝ T) = Set.Ici ‖T‖ := by
      ext b
      exact ⟨fun hb => hb hmax.1, fun hb _ hx => (hmax.2 hx).trans hb⟩
    change IsLeast (upperBounds (transferRatios μ S)) ρ ↔
      IsLeast (upperBounds (spectrum ℝ T)) ρ
    rw [upper, eqUpper]

theorem TransferEdge.proof : TransferEdge.Stmt := transferEdge

end SigmaModel
