module

public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Flow
public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Pairs
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Equations
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.Primes

/-!
# The transforms at small momenta

Paper `paper/phi44eps.tex`, (e.therm.masses), line 5094, and (e.therm.moments), line 5102: the transforms `Ĝ`, `Ĝ'`, `s`, `s'` differ from their values at `p = 0` by at most `|p|²/2` times a second moment,
and `t'` is at most `sup K_R` times the mass of `V₃'`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse

/-! ### Weighted sums -/

section Weights

variable {n : ℕ} {c : (Fin (2 * n) → Site) → ℝ} {W U E : (Fin (2 * n) → Site) → ℝ}

theorem summable_tame (hs : Summable fun x : PinnedFamily Site (2 * n) => wOne n x.1 * c x.1) (hW : IsTame W) :
    Summable fun x : PinnedFamily Site (2 * n) => W x.1 * c x.1 := by
  obtain ⟨A, hA, h⟩ := hW
  refine (hs.abs.mul_left A).of_norm_bounded fun x => ?_
  rw [wOne, one_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)

/-- `|∑ W c| ≤ A ∑ E c`, if `|W| ≤ A E`. -/
theorem abs_sum_le (hc : ∀ x, 0 ≤ c x) (hE : Summable fun x : PinnedFamily Site (2 * n) => E x.1 * c x.1) {A : ℝ} (h : ∀ x, |W x| ≤ A * E x) :
    |∑' x : PinnedFamily Site (2 * n), W x.1 * c x.1| ≤ A * ∑' x : PinnedFamily Site (2 * n), E x.1 * c x.1 := by
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded (f := fun x : PinnedFamily Site (2 * n) => W x.1 * c x.1) (hE.mul_left A).hasSum fun x => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hc _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (hc _)

/-- `|∑ W c - ∑ U c| ≤ A ∑ E c`, if `|W - U| ≤ A E`. -/
theorem abs_sum_sub_le (hc : ∀ x, 0 ≤ c x) (hs : Summable fun x : PinnedFamily Site (2 * n) => wOne n x.1 * c x.1) (hW : IsTame W) (hU : IsTame U)
    (hE : Summable fun x : PinnedFamily Site (2 * n) => E x.1 * c x.1) {A : ℝ} (h : ∀ x, |W x - U x| ≤ A * E x) :
    |∑' x : PinnedFamily Site (2 * n), W x.1 * c x.1 - ∑' x : PinnedFamily Site (2 * n), U x.1 * c x.1| ≤ A * ∑' x : PinnedFamily Site (2 * n), E x.1 * c x.1 := by
  rw [← (summable_tame hs hW).tsum_sub (summable_tame hs hU)]
  simp only [← sub_mul]
  exact abs_sum_le (W := fun x => W x - U x) hc hE h

end Weights

/-! ### The weights -/

theorem isTame_wKer (R : ℝ) : IsTame (wKer R) := ⟨1, zero_le_one, fun x => by
  rw [abs_of_nonneg (wKer_nonneg R x)]
  exact Kernels.heatKernel_le_one (sq_nonneg R) _⟩

theorem isTame_one (n : ℕ) : IsTame (wOne n) := ⟨1, zero_le_one, fun x => by rw [wOne, abs_one]⟩

theorem abs_wave_sub_le (p : Space) (x : Fin (2 * 1) → Site) : |wave (0 : Fin 2) (1 : Fin 2) p x - wOne 1 x| ≤ ‖p‖ ^ 2 / 2 * wDist₁ x := by
  refine (abs_cos_sub_one_le p _).trans_eq ?_
  rw [wDist₁]
  ring

/-- The weight of `s` is the wave times `K_R(x₃ - x₄)`. -/
private theorem lift_wave_one (R : ℝ) (p : Space) (y : Fin (2 * 2) → Site) :
    lift 1 R (wave (0 : Fin 2) (1 : Fin 2) p) y = Real.cos (momentumDot p (y (0 : Fin 4) - y (1 : Fin 4))) * wKer R y := by
  have h0 : (lastTwo 1).symm (some (some (0 : Fin 2))) = (0 : Fin 4) := (Equiv.symm_apply_eq _).2 (lastTwo_cast (n := 1) (0 : Fin 2)).symm
  have h1 : (lastTwo 1).symm (some (some (1 : Fin 2))) = (1 : Fin 4) := (Equiv.symm_apply_eq _).2 (lastTwo_cast (n := 1) (1 : Fin 2)).symm
  have h2 : (lastTwo 1).symm (some none) = (2 : Fin 4) := (Equiv.symm_apply_eq _).2 (lastTwo_pred 1).symm
  have h3 : (lastTwo 1).symm none = (3 : Fin 4) := (Equiv.symm_apply_eq _).2 (lastTwo_last 1).symm
  rw [lift, wave, h0, h1, h2, h3, wKer]

theorem abs_lift_le (R : ℝ) (p : Space) (y : Fin (2 * 2) → Site) : |lift 1 R (wave (0 : Fin 2) (1 : Fin 2) p) y| ≤ 1 * wKer R y := by
  rw [lift_wave_one, abs_mul, abs_of_nonneg (wKer_nonneg R y)]
  exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (wKer_nonneg R y)

theorem abs_lift_sub_le {R D : ℝ} (hD : ∀ x, smoothingKernel R x ≤ D) (p : Space) (y : Fin (2 * 2) → Site) :
    |lift 1 R (wave (0 : Fin 2) (1 : Fin 2) p) y - wKer R y| ≤ D * (‖p‖ ^ 2 / 2) * wDist₂ y := by
  rw [lift_wave_one, ← sub_one_mul, abs_mul, abs_of_nonneg (wKer_nonneg R y)]
  refine (mul_le_mul (abs_cos_sub_one_le p _) (hD _) (wKer_nonneg R y) (by positivity)).trans_eq ?_
  rw [wDist₂]
  ring

theorem abs_lift_two_le {R D : ℝ} (hD : ∀ x, smoothingKernel R x ≤ D) (p : Space) (y : Fin (2 * 3) → Site) :
    |lift 2 R (wave (2 : Fin 4) (3 : Fin 4) p) y| ≤ D * wOne 3 y := by
  rw [lift, abs_mul, wOne, mul_one, abs_of_nonneg (FlowRunning.smoothingKernel_nonneg R _)]
  exact (mul_le_of_le_one_left (FlowRunning.smoothingKernel_nonneg R _) (abs_wave_le _ _ _ _)).trans (hD _)

/-! ### The loops -/

section Loops

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

/-- `2 ρ_R χ_R = q ∑ K_R V₂`. -/
theorem massLoop_eq (hX : 0 < cutChi ε g lam R) : 2 * massLoop ε g lam R * cutChi ε g lam R = alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 2 (wKer R) := by
  have h : loopSum ε g lam R 1 = rSum (cutLaw ε g lam R 0) 2 (wKer R) := by
    rw [loopSum, rSum, ← (attachEquiv le_rfl).tsum_eq]
    exact tsum_congr fun t => by rw [wKer_attach, signedCumulant_attach]
  rw [massLoop, h]
  field_simp

/-- `2 ι_R χ_R' = q ∑ K_R V₂'`. -/
theorem iota_eq (hY : 0 < insertedChi ε g lam R (flowKernel ε r)) : 2 * insertedMassLoop ε g lam R r * insertedChi ε g lam R (flowKernel ε r) =
    alphaExp ε * cutMass ε R * dSum ε g lam R (flowKernel ε r) 2 (wKer R) := by
  rw [insertedMassLoop_eq]
  field_simp

end Loops

/-! ### The bounds -/

section Bounds

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r D : ℝ}

section Law

variable (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hR hχ

theorem abs_G_le (p : Space) : |rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p)| ≤ rSum (cutLaw ε g lam R 0) 1 (wOne 1) ∧
    |rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p) - rSum (cutLaw ε g lam R 0) 1 (wOne 1)| ≤ ‖p‖ ^ 2 / 2 * rSum (cutLaw ε g lam R 0) 1 wDist₁ := by
  obtain ⟨hμ, hc⟩ := converge_cut hp hR hχ
  have h0 (x : Fin (2 * 1) → Site) : 0 ≤ signedCumulant (cutLaw ε g lam R 0) x := hμ.nonneg _ (by simp) (by simp) x
  refine ⟨?_, abs_sum_sub_le h0 hc.one (isTame_wave _ _ p) (isTame_one 1) hc.dist₁ (abs_wave_sub_le p)⟩
  exact (abs_sum_le (A := 1) h0 hc.one fun x => (abs_wave_le _ _ p x).trans_eq (one_mul _).symm).trans_eq (one_mul _)

theorem abs_s_le (hD : ∀ x, smoothingKernel R x ≤ D) (p : Space) :
    |rSum (cutLaw ε g lam R 0) 2 (lift 1 R (wave (0 : Fin 2) (1 : Fin 2) p))| ≤ rSum (cutLaw ε g lam R 0) 2 (wKer R) ∧
    |rSum (cutLaw ε g lam R 0) 2 (lift 1 R (wave (0 : Fin 2) (1 : Fin 2) p)) - rSum (cutLaw ε g lam R 0) 2 (wKer R)| ≤
      D * (‖p‖ ^ 2 / 2) * rSum (cutLaw ε g lam R 0) 2 wDist₂ := by
  obtain ⟨hμ, hc⟩ := converge_cut hp hR hχ
  have h0 (x : Fin (2 * 2) → Site) : 0 ≤ signedCumulant (cutLaw ε g lam R 0) x := hμ.nonneg _ (by simp; decide) (by simp) x
  refine ⟨?_, abs_sum_sub_le h0 hc.two (isTame_lift (isTame_wave _ _ p) R) (isTame_wKer R) hc.dist₂ (abs_lift_sub_le hD p)⟩
  exact (abs_sum_le (A := 1) h0 (summable_tame hc.two (isTame_wKer R)) (abs_lift_le R p)).trans_eq (one_mul _)

end Law

section Primed

variable (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hr : 0 < r)
include hp hR hχ hr

theorem abs_H_le (p : Space) : |dSum ε g lam R (flowKernel ε r) 1 (wave (0 : Fin 2) (1 : Fin 2) p)| ≤ dSum ε g lam R (flowKernel ε r) 1 (wOne 1) ∧
    |dSum ε g lam R (flowKernel ε r) 1 (wave (0 : Fin 2) (1 : Fin 2) p) - dSum ε g lam R (flowKernel ε r) 1 (wOne 1)| ≤
      ‖p‖ ^ 2 / 2 * dSum ε g lam R (flowKernel ε r) 1 wDist₁ := by
  have hQ := isInsertion_flowKernel hp hr
  have hd := decays_flowKernel hp hr
  have h0 (x : Fin (2 * 1) → Site) : 0 ≤ insertedCumulant ε g lam R (flowKernel ε r) x := insertedCumulant_nonneg hp hQ hR (by simp) (by simp) x
  have h1 := (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)).1
  refine ⟨?_, abs_sum_sub_le h0 h1 (isTame_wave _ _ p) (isTame_one 1) (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl isSlow_dist₁).1 (abs_wave_sub_le p)⟩
  exact (abs_sum_le (A := 1) h0 h1 fun x => (abs_wave_le _ _ p x).trans_eq (one_mul _).symm).trans_eq (one_mul _)

theorem abs_b_le (p : Space) : |dSum ε g lam R (flowKernel ε r) 2 (wave (2 : Fin 4) (3 : Fin 4) p)| ≤ dSum ε g lam R (flowKernel ε r) 2 (wOne 2) := by
  have hQ := isInsertion_flowKernel hp hr
  have h0 (x : Fin (2 * 2) → Site) : 0 ≤ insertedCumulant ε g lam R (flowKernel ε r) x := insertedCumulant_nonneg hp hQ hR (by simp; decide) (by simp) x
  exact (abs_sum_le (A := 1) h0 (hasDerivWithinAt_rSum hp hQ (decays_flowKernel hp hr) hR hχ one_le_two (isSlow_one 2)).1
    fun x => (abs_wave_le _ _ p x).trans_eq (one_mul _).symm).trans_eq (one_mul _)

theorem abs_s'_sub_le (hD : ∀ x, smoothingKernel R x ≤ D) (p : Space) :
    |dSum ε g lam R (flowKernel ε r) 2 (lift 1 R (wave (0 : Fin 2) (1 : Fin 2) p)) - dSum ε g lam R (flowKernel ε r) 2 (wKer R)| ≤
      D * (‖p‖ ^ 2 / 2) * dSum ε g lam R (flowKernel ε r) 2 wDist₂ := by
  have hQ := isInsertion_flowKernel hp hr
  have hd := decays_flowKernel hp hr
  have h0 (x : Fin (2 * 2) → Site) : 0 ≤ insertedCumulant ε g lam R (flowKernel ε r) x := insertedCumulant_nonneg hp hQ hR (by simp; decide) (by simp) x
  exact abs_sum_sub_le h0 (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two (isSlow_one 2)).1 (isTame_lift (isTame_wave _ _ p) R) (isTame_wKer R)
    (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two isSlow_dist₂).1 (abs_lift_sub_le hD p)

theorem abs_t'_le (hD : ∀ x, smoothingKernel R x ≤ D) (p : Space) :
    |dSum ε g lam R (flowKernel ε r) 3 (lift 2 R (wave (2 : Fin 4) (3 : Fin 4) p))| ≤ D * dSum ε g lam R (flowKernel ε r) 3 (wOne 3) := by
  have hQ := isInsertion_flowKernel hp hr
  have h0 (x : Fin (2 * 3) → Site) : 0 ≤ insertedCumulant ε g lam R (flowKernel ε r) x := insertedCumulant_nonneg hp hQ hR (by simp; decide) (by simp) x
  exact abs_sum_le h0 (hasDerivWithinAt_rSum hp hQ (decays_flowKernel hp hr) hR hχ (by norm_num) (isSlow_one 3)).1 (abs_lift_two_le hD p)

end Primed

end Bounds

end Phi44Eps.Proofs.ResponseWave
