module

public import Phi44Eps.Statements.S16.Mobility
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Moments
import Phi44Eps.Proofs.S16.MobilityBounds.Positive
import Phi44Eps.Proofs.S16.MobilityBounds.Setting

/-!
# Lemma 16.1(iii): the operator `K_s^{1/2}(1 - Σ_R)`

Paper `paper/phi44eps.tex`, lines 6051 and 6074–6084. With `T = s²/4` we write `K_s^{1/2}(1 - Σ_R) = Q e^{TΔ}`, `Q = e^{TΔ}(1 - Σ_R)`. The weighted `ℓ¹` norm of the kernel of `Q` is at most
`C(s₀/s)^α` (`exists_defect_le`), and `e^{TΔ} f ≤ C K_s^{1/2} f` for `f ≥ 0` by the comparison of heat kernels. So `k = (s₀/s)^{-α} |Q|` is the kernel of the lemma. This takes the place of the bound
`k_s ≤ C k_s * K_s^{1/2}` in the paper. The bound of the multiplier is Schur's bound for `R = s`, and `1 - Σ_R` decreases in `R`.
-/

public section

open Finset
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs

namespace MobilityBounds

variable {M : ObsModel}

private theorem isConv_defect (T : ℝ) (R : ℝ≥0∞) : IsConv (heat M.N T * (1 - M.mobility R)) := (isConv_heat T).mul (IsConv.one.sub (isConv_mobility M R))

private theorem commute_defect (T : ℝ) (R : ℝ≥0∞) : Commute (heat M.N T) (1 - M.mobility R) := (isConv_heat T).commute (IsConv.one.sub (isConv_mobility M R))

private theorem defect_posSemidef (hM : M.IsAdmissible) {T : ℝ} (hT : 0 ≤ T) {R : ℝ≥0∞} (hR : .ofReal M.s₀ < R) : (heat M.N T * (1 - M.mobility R)).PosSemidef :=
  ObsLaws.posSemidef_mul_of_commute (posSemidef_heat hT) (Matrix.le_iff.1 (Mobility.mobility_le_one hM hR)) (commute_defect T R)

/-- `K_s^{1/2}(1 - Σ_R) ≤ K_s^{1/2}(1 - Σ_s)` for `s ≤ R`. -/
private theorem defect_antitone (hM : M.IsAdmissible) {T s : ℝ} (hT : 0 ≤ T) {R : ℝ≥0∞} (hs : .ofReal M.s₀ < ENNReal.ofReal s) (hR : .ofReal s ≤ R) :
    heat M.N T * (1 - M.mobility R) ≤ heat M.N T * (1 - M.mobility (.ofReal s)) := by
  have h := ObsLaws.posSemidef_mul_of_commute (posSemidef_heat hT) (Matrix.le_iff.1 (Mobility.mobility_mono hM hs hR))
    ((isConv_heat T).commute ((isConv_mobility M R).sub (isConv_mobility M (.ofReal s))))
  rw [Matrix.le_iff, ← Matrix.mul_sub, sub_sub_sub_cancel_left]
  exact h

end MobilityBounds

open MobilityBounds

/-- **Lemma 16.1(iii)** (`Phi44Eps.ObsMobility.partDefect.Stmt`, line 6051). -/
theorem obsMobilityDefect : Phi44Eps.ObsMobility.partDefect.Stmt := by
  obtain ⟨A, hA, hheat⟩ := exists_heat_le
  obtain ⟨B, hB, hdef⟩ := exists_defect_le
  refine forObsSettings_of obsHeatDecay obsHeatDecay fun c₁ _ _ hc hc1 _ _ => ⟨A + B, by positivity, fun M _ _ hM hs2 _ _ _ => ⟨fun s R hs hR => ?_, fun s R hs hR => ?_⟩⟩
  · have h0 := hM.s₀_pos
    have hs0 : 0 < s := by linarith
    have hR0 : 0 < R := by linarith
    have hq : 0 < (M.s₀ / s) ^ M.α := Real.rpow_pos_of_pos (div_pos h0 hs0) _
    set Q := heat M.N (s ^ 2 / 4) * (1 - M.mobility (.ofReal R)) with hQ
    have hconv : IsConv Q := isConv_defect _ _
    refine ⟨fun x => ((M.s₀ / s) ^ M.α)⁻¹ * |Q x 0|, ⟨fun x => mul_nonneg (inv_nonneg.2 hq.le) (abs_nonneg _), ?_⟩, fun f hf x => ?_⟩
    · have h1 := hdef M hM (by linarith) s R (s ^ 2 / 4) (2 * c₁ / R) hs hR le_rfl (by nlinarith) (by positivity) (by rw [div_mul_cancel₀ _ hR0.ne']; linarith)
      calc _ = ((M.s₀ / s) ^ M.α)⁻¹ * ∑ x, Real.exp (2 * c₁ / R * torusNorm x) * |Q x 0| := by
            rw [mul_sum]
            refine sum_congr rfl fun x _ => ?_
            rw [mul_div_right_comm]
            ring
        _ ≤ ((M.s₀ / s) ^ M.α)⁻¹ * (B * (M.s₀ / s) ^ M.α) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hq.le)
        _ = B := by field_simp
        _ ≤ A + B := by linarith
    · have hT : 0 ≤ s ^ 2 / 4 := by positivity
      have e1 : M.smooth s *ᵥ ((1 - M.mobility (.ofReal R)) *ᵥ f) = Q *ᵥ (heat M.N (s ^ 2 / 4) *ᵥ f) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.mul_assoc, ← (commute_defect (s ^ 2 / 4) (.ofReal R)).eq, ← Matrix.mul_assoc, heat_mul, ← heat_half]
        congr 3
        ring
      have h1 (y : TorusSite M.N) : 0 ≤ (heat M.N (s ^ 2 / 4) *ᵥ f) y := sum_nonneg fun z _ => mul_nonneg (heat_nonneg hT y z) (hf z)
      have h2 (y : TorusSite M.N) : (heat M.N (s ^ 2 / 4) *ᵥ f) y ≤ A * (M.smooth s *ᵥ f) y := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, mul_sum]
        refine sum_le_sum fun z _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hheat M.N (s ^ 2 / 4) (s ^ 2 / 2) (by nlinarith) (by nlinarith) (by nlinarith) (y - z)) (hf z)
      have h3 (y : TorusSite M.N) : 0 ≤ (M.smooth s *ᵥ f) y := sum_nonneg fun z _ => mul_nonneg (heat_nonneg (by positivity) y z) (hf z)
      rw [e1, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_of_nonneg (h1 y), Matrix.circulant_apply, ← hconv x y]
      calc |Q x y| * (heat M.N (s ^ 2 / 4) *ᵥ f) y ≤ |Q x y| * ((A + B) * (M.smooth s *ᵥ f) y) :=
            mul_le_mul_of_nonneg_left ((h2 y).trans (mul_le_mul_of_nonneg_right (by linarith) (h3 y))) (abs_nonneg _)
        _ = _ := by field_simp
  · have h0 := hM.s₀_pos
    have hs0 : 0 < s := by linarith
    have hT : 0 ≤ s ^ 2 / 2 := by positivity
    have hlt : ENNReal.ofReal M.s₀ < ENNReal.ofReal s := (ENNReal.ofReal_lt_ofReal_iff hs0).2 (by linarith)
    have hq : 0 < (M.s₀ / s) ^ M.α := Real.rpow_pos_of_pos (div_pos h0 hs0) _
    rw [← heat_half]
    refine ⟨Matrix.nonneg_iff_posSemidef.2 (defect_posSemidef hM hT (hlt.trans_le hR)), (defect_antitone hM hT hlt hR).trans ?_⟩
    refine (isConv_defect _ _).le_smul_one (defect_posSemidef hM hT hlt).isHermitian ?_
    have h1 := hdef M hM (by linarith) s s (s ^ 2 / 2) 0 hs le_rfl (by nlinarith) le_rfl le_rfl (by norm_num)
    simp only [zero_mul, Real.exp_zero, one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le)

end Phi44Eps.Proofs
