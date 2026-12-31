module

public import Phi44.Proofs.P1.BL.Resolvent
public import Phi44.Defs.S9.TunedFlow
import Phi44.Defs.P1b.Sanity
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# From a scale-band response bound to (e.BL)

The critical flow bound controls the running coupling at the band of R,
as in Theorem E, paper lines 5056–5059.
-/

open MeasureTheory Set

namespace Phi44.Proofs.BL

public theorem mem_band (D : TunedSetup) (hb : 1 < (D.b : ℝ)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ m : ℕ, R ∈ Icc (D.ell m) (D.ell (m + 1)) := by
  let m := ⌊Real.logb (D.b : ℝ) R⌋₊
  have hr := zero_lt_one.trans_le hR
  refine ⟨m, ?_⟩
  change (D.b : ℝ) ^ m ≤ R ∧ R ≤ (D.b : ℝ) ^ (m + 1)
  simp only [← Real.rpow_natCast]
  exact ⟨(Real.le_logb_iff_rpow_le hb hr).mp (Nat.floor_le (Real.logb_nonneg hb hR)),
    ((Real.logb_lt_iff_lt_rpow hb hr).mp (by
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _)).le⟩

private theorem scale_flow_bound (D : TunedSetup) (hb : 1 < (D.b : ℝ)) {g R G Cg : ℝ}
    (hg : 0 < g) (hg₁ : g ≤ 1) (hR : 1 ≤ R) {m : ℕ}
    (hm : R ∈ Icc (D.ell m) (D.ell (m + 1))) (hCg : 0 ≤ Cg)
    (hG : G ≤ Cg / (g⁻¹ + m)) :
    G ≤ Cg * (1 + Real.log D.b) * (g⁻¹ + Real.log R)⁻¹ := by
  have hl := Real.log_pos hb
  have hg' : 1 ≤ g⁻¹ := (one_le_inv₀ hg).2 hg₁
  have hm' : (m : ℝ) + 1 ≤ g⁻¹ + m := by linarith only [hg']
  have hlog := Real.log_le_log (zero_lt_one.trans_le hR) hm.2
  change Real.log R ≤ Real.log ((D.b : ℝ) ^ (m + 1)) at hlog
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have ha : 0 < g⁻¹ + (m : ℝ) := by positivity
  have hB : 0 < g⁻¹ + Real.log R := add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Real.log_nonneg hR)
  have he : g⁻¹ + Real.log R ≤ (1 + Real.log D.b) * (g⁻¹ + m) := by
    have hh := mul_le_mul_of_nonneg_right hm' hl.le
    linarith only [hlog, hh, Nat.cast_nonneg (α := ℝ) m]
  apply hG.trans
  rw [← div_eq_mul_inv, div_le_div_iff₀ ha hB]
  calc
    Cg * (g⁻¹ + Real.log R) ≤ Cg * ((1 + Real.log D.b) * (g⁻¹ + ↑m)) :=
      mul_le_mul_of_nonneg_left he hCg
    _ = _ := by ring

public theorem slow_gradient_le {μ : Measure Field} [IsProbabilityMeasure μ] {C : ℝ}
    (hc : GradientClosable μ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (D : TunedSetup) (hb : 1 < (D.b : ℝ)) {g R Cw Cg G : ℝ}
    (hg : 0 < g) (hg₁ : g ≤ 1) (hR : 1 ≤ R) (hCw : 0 ≤ Cw) (hCg : 0 ≤ Cg) (hG : 0 ≤ G)
    {m : ℕ} (hm : R ∈ Icc (D.ell m) (D.ell (m + 1))) (hflow : G ≤ Cg / (g⁻¹ + m))
    (hresp : ‖response hC (inv_pos.mpr (sq_pos_of_pos (zero_lt_one.trans_le hR)))‖ ^ 2 ≤
      (Cw * G * R) ^ 2) {F : L2 μ} {V : VecL2 μ}
    (hF : InSlowSpectralRange μ (R ^ 2)⁻¹ F) (hV : (F, V) ∈ gradGraph μ) :
    R * ‖meanGrad μ V‖ ≤ 2 * Cw * Cg * (1 + Real.log D.b) * (g⁻¹ + Real.log R)⁻¹ * ‖F‖ := by
  let s := (R ^ 2)⁻¹
  have hRp := zero_lt_one.trans_le hR
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hRp)
  obtain ⟨H, hH, hHn⟩ := hF.exists_slowOperatorApply
  have hn : ‖H + s • F‖ ≤ 2 * s * ‖F‖ := calc
    _ ≤ ‖H‖ + ‖s • F‖ := norm_add_le _ _
    _ ≤ s * ‖F‖ + s * ‖F‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact add_le_add hHn le_rfl
    _ = _ := by ring
  have hresponse : ‖response hC hs‖ ≤ Cw * G * R :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (mul_nonneg hCw hG) hRp.le) hresp
  calc
    R * ‖meanGrad μ V‖ ≤ R * (‖response hC hs‖ * ‖H + s • F‖) :=
      mul_le_mul_of_nonneg_left (mean_le_response hC hs hc hH hV) hRp.le
    _ ≤ R * (Cw * G * R * (2 * s * ‖F‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hresponse hn (norm_nonneg _) (mul_nonneg (mul_nonneg hCw hG) hRp.le)) hRp.le
    _ = 2 * Cw * G * ‖F‖ := by
      dsimp only [s]
      field_simp [hRp.ne']
    _ ≤ _ := by
      have hh := scale_flow_bound D hb hg hg₁ hR hm hCg hflow
      calc
        _ ≤ 2 * Cw * (Cg * (1 + Real.log D.b) * (g⁻¹ + Real.log R)⁻¹) * ‖F‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (norm_nonneg _)
        _ = _ := by ring

end Phi44.Proofs.BL
