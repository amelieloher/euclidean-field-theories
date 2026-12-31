module

public import Phi44.Proofs.P1.W2.Window
public import Phi44.Defs.P1.LatticeOps
import Phi44.Proofs.P1.W2.Dispersion
import Phi44.Proofs.P1.W2.LogIntegral

/-! The rescaled logarithmic spectral integral of paper lines 3390–3393. -/

public noncomputable section

open MeasureTheory WithLp
open scoped ENNReal

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)

private theorem norm_toLp (p : Fin 4 → ℝ) : ‖(toLp 2 p : E)‖ = euclidNorm p := by
  rw [EuclideanSpace.norm_eq, euclidNorm]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem bracket_compare {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r ^ 2) ^ (-s) ≤ 2 ^ s * (1 + r) ^ (-2 * s) := by
  have h : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith only [sq_nonneg (r - 1)]
  have he := Real.rpow_le_rpow_of_nonpos (show 0 < (1 + r) ^ 2 by positivity) h (neg_nonpos.mpr hs)
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ 1 + r), Nat.cast_ofNat, ← neg_mul_eq_mul_neg] at he
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity), ← neg_mul] at he
  exact he.trans_eq (mul_comm _ _)

private theorem lintegral_scale_four {R : ℝ} (hR : 0 < R) (F : E → ℝ≥0∞) :
    (∫⁻ p : Fin 4 → ℝ, F (R • (toLp 2 p : E))) =
      ENNReal.ofReal ((R ^ 4)⁻¹) * ∫⁻ q, F q := by
  let e := MeasurableEquiv.toLp 2 (Fin 4 → ℝ)
  let d : E ≃ᵐ E := (Homeomorph.smulOfNeZero R hR.ne').toMeasurableEquiv
  have he := (PiLp.volume_preserving_ofLp (Fin 4)).symm e.symm
  have heq : (∫⁻ p : Fin 4 → ℝ, F (d (e p))) = ∫⁻ q : E, F (d q) :=
    he.lintegral_comp_emb e.measurableEmbedding (F ∘ d)
  change (∫⁻ p : Fin 4 → ℝ, F (d (e p))) = _
  rw [heq, ← lintegral_map_equiv F d]
  change (∫⁻ q, F q ∂Measure.map (fun x : E => R • x) volume) = _
  rw [Measure.map_addHaar_smul volume hR.ne', finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity), lintegral_smul_measure, smul_eq_mul]

/-- The window weight at the smallest shifted frequency integrates against
the spectral weight from Theorem C with the required logarithmic decay. -/
theorem logarithmicSpectralBound {s : ℝ} (hs : 1 < s) :
    ∃ B > (0 : ℝ), ∀ g R : ℝ, 0 < g → g ≤ 1 → 1 ≤ R →
      (∫⁻ p in brillouinZone, ENNReal.ofReal
        (R ^ 2 * (1 + ‖R • (toLp 2 p : E)‖ ^ 2) ^ (-s) / latticeSymbol p *
          ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹)) ≤
      ENNReal.ofReal (B * ((g⁻¹ + Real.log R)⁻¹) ^ 2) := by
  obtain ⟨C, hC, hradial⟩ := logarithmicRadialBound hs
  let A := 2 ^ s * (Real.pi ^ 2 / 4)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * C, by dsimp [A]; positivity, fun g R hg hg' hR => ?_⟩
  let F (q : E) := (1 + ‖q‖) ^ (-2 * s) * ‖q‖⁻¹ ^ 2 * ((g⁻¹ + Real.log (2 + R / ‖q‖))⁻¹) ^ 2
  have hFR : ∀ q, 0 ≤ F q := by intro q; dsimp [F]; positivity
  let K (p : Fin 4 → ℝ) := R ^ 2 * (1 + ‖R • (toLp 2 p : E)‖ ^ 2) ^ (-s) /
    latticeSymbol p * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hpoint (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) :
      K p ≤ (A * R ^ 4) * F (R • (toLp 2 p : E)) := by
    let r := euclidNorm p
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    by_cases hz : r = 0
    · have hq : ‖R • (toLp 2 p : E)‖ = 0 := by
        rw [norm_smul, norm_toLp, show euclidNorm p = 0 from hz, mul_zero]
      have hp₀ : p = 0 := by
        have hn : ‖(toLp 2 p : E)‖ = 0 := (norm_toLp p).trans hz
        exact (toLp_injective 2) (norm_eq_zero.mp hn)
      subst p
      simp only [K, latticeSymbol, Pi.zero_apply, Real.cos_zero, sub_self, Finset.sum_const_zero,
        mul_zero, div_zero, F, hq, inv_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, le_refl]
    · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
      have hq : ‖R • (toLp 2 p : E)‖ = R * r := by
        rw [norm_smul, Real.norm_of_nonneg hR₀.le, norm_toLp]
      have hlog : R / ‖R • (toLp 2 p : E)‖ = r⁻¹ := by rw [hq]; field_simp
      have hω : (latticeSymbol p)⁻¹ ≤ (Real.pi ^ 2 / 4) * r⁻¹ ^ 2 := by
        calc
          _ ≤ (4 / Real.pi ^ 2 * r ^ 2)⁻¹ := inv_anti₀ (by positivity) (normSq_le_latticeSymbol hp)
          _ = _ := by rw [mul_inv, inv_div, ← inv_pow]
      have hb := bracket_compare (zero_le_one.trans hs.le)
        (norm_nonneg (R • (toLp 2 p : E)))
      let L := ((g⁻¹ + Real.log (2 + r⁻¹))⁻¹) ^ 2
      have hL : 0 ≤ L := sq_nonneg _
      calc
        K p = (R ^ 2 * (1 + ‖R • (toLp 2 p : E)‖ ^ 2) ^ (-s) * (latticeSymbol p)⁻¹) * L := by
          simp only [K, L, r, div_eq_mul_inv, inv_pow]
        _ ≤ (R ^ 2 * (2 ^ s * (1 + ‖R • (toLp 2 p : E)‖) ^ (-2 * s)) *
            ((Real.pi ^ 2 / 4) * r⁻¹ ^ 2)) * L := by
          have hω₀ : 0 ≤ (latticeSymbol p)⁻¹ := inv_nonneg.mpr
            ((by positivity : 0 ≤ 4 / Real.pi ^ 2 * r ^ 2).trans (normSq_le_latticeSymbol hp))
          gcongr
        _ = _ := by
          simp only [F, A, hlog, L]
          nth_rw 3 [hq]
          rw [mul_inv, mul_pow]
          field_simp
  have hK : MeasurableSet brillouinZone := isClosed_Icc.measurableSet
  have hle :
      (∫⁻ p in brillouinZone, ENNReal.ofReal (K p)) ≤
      ∫⁻ p, ENNReal.ofReal (A * R ^ 4 * F (R • (toLp 2 p : E))) := by
    refine le_trans (setLIntegral_mono' hK fun p hp => ENNReal.ofReal_le_ofReal (hpoint p hp)) ?_
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  change (∫⁻ p in brillouinZone, ENNReal.ofReal (K p)) ≤ _
  refine hle.trans ?_
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ A * R ^ 4 by positivity)]
  have hm : Measurable (fun p : Fin 4 → ℝ => ENNReal.ofReal (F (R • (toLp 2 p : E)))) := by
    unfold F
    fun_prop
  have hscale := lintegral_scale_four hR₀ (ENNReal.ofReal ∘ F)
  simp only [Function.comp_apply] at hscale
  rw [lintegral_const_mul _ hm, hscale, ← mul_assoc,
    ← ENNReal.ofReal_mul (show 0 ≤ A * R ^ 4 by positivity), mul_inv_cancel_right₀ (pow_ne_zero _ hR₀.ne')]
  obtain ⟨hi, hI⟩ := hradial g R hg hg' hR
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hFR),
    ← ENNReal.ofReal_mul hA]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left hI hA).trans_eq (by ring)

end Phi44.Proofs.W2
