module

public import SigmaModel.Statements.FieldLimit.Coupling
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Finite Euclidean endpoint costs, L8192–L8203. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- A uniform L² bound on finitely many Euclidean vectors gives a square-root
cardinality bound on their joint Euclidean vector. -/
theorem fieldPack_eLpNorm_le {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {μ : Measure Ω}
    (f : ι → Ω → EuclideanSpace ℝ κ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ i, MemLp (f i) 2 μ)
    (hb : ∀ i, eLpNorm (f i) 2 μ ≤ ENNReal.ofReal A) :
    eLpNorm (fun o => (WithLp.toLp 2 (fun ij : ι × κ => f ij.1 o ij.2) :
      EuclideanSpace ℝ (ι × κ))) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card ι) * A) := by
  classical
  let F : Ω → EuclideanSpace ℝ (ι × κ) :=
    fun o => WithLp.toLp 2 (fun ij => f ij.1 o ij.2)
  have hF : AEStronglyMeasurable F μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
    apply aemeasurable_pi_iff.mpr
    intro ij
    exact (PiLp.continuous_apply 2 _ ij.2).measurable.comp_aemeasurable
      (hf ij.1).aestronglyMeasurable.aemeasurable
  have hn (o : Ω) : ‖F o‖ ^ 2 = ∑ i, ‖f i o‖ ^ 2 := by
    simp only [F, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  have he (o : Ω) : ‖F o‖ₑ ^ 2 = ∑ i, ‖f i o‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [hn, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖f i o‖)]
  have hsq {g : Ω → EuclideanSpace ℝ κ} (hg : MemLp g 2 μ) :
      eLpNorm g 2 μ ^ 2 = ∫⁻ o, ‖g o‖ₑ ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  have hi : (∫⁻ o, ‖F o‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * A ^ 2) := by
    simp_rw [he]
    rw [lintegral_finsetSum' _ (fun i _ => (hf i).aestronglyMeasurable.enorm.pow_const 2)]
    simp_rw [← hsq (hf _)]
    calc
      _ ≤ ∑ _ : ι, ENNReal.ofReal A ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left' (hb i) 2
      _ = _ := by
        rw [← ENNReal.ofReal_pow hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  change eLpNorm F 2 μ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hF]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  apply (ENNReal.rpow_le_rpow hi (by norm_num)).trans
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hA]

/-- The scalar-coordinate version of the joint Euclidean L² bound. -/
theorem fieldScalarPack_eLpNorm_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (f : ι → Ω → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i, eLpNorm (f i) 2 μ ≤ ENNReal.ofReal A) :
    eLpNorm (fun o => (WithLp.toLp 2 (fun i => f i o) : EuclideanSpace ℝ ι)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card ι) * A) := by
  classical
  let F : Ω → EuclideanSpace ℝ ι := fun o => WithLp.toLp 2 (fun i => f i o)
  have hf (i : ι) : MemLp (f i) 2 μ := memLp_iff.mpr ((hb i).trans_lt ENNReal.ofReal_lt_top)
  have hF : AEStronglyMeasurable F μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
    exact aemeasurable_pi_iff.mpr fun i => (hf i).aestronglyMeasurable.aemeasurable
  have he (o : Ω) : ‖F o‖ₑ ^ 2 = ∑ i, ‖f i o‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [show ‖F o‖ ^ 2 = ∑ i, ‖f i o‖ ^ 2 by simp only [F, PiLp.norm_sq_eq_of_L2],
      ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖f i o‖)]
  have hsq (i : ι) : eLpNorm (f i) 2 μ ^ 2 = ∫⁻ o, ‖f i o‖ₑ ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hf i).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  have hi : (∫⁻ o, ‖F o‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * A ^ 2) := by
    simp_rw [he]
    rw [lintegral_finsetSum' _ (fun i _ => (hf i).aestronglyMeasurable.enorm.pow_const 2)]
    simp_rw [← hsq]
    calc
      _ ≤ ∑ _ : ι, ENNReal.ofReal A ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left' (hb i) 2
      _ = _ := by
        rw [← ENNReal.ofReal_pow hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  change eLpNorm F 2 μ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hF]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  apply (ENNReal.rpow_le_rpow hi (by norm_num)).trans
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hA]

theorem FieldCouplingEndpointCost.proof : FieldCouplingEndpointCost.Stmt := by
  intro Ω _ P _ n J m S K C₀ hm hS hK hC spin start drift endpoint mart hmem heq
    hstart hdrift hend
  let D := Real.sqrt (Real.log (2 * m) / S) + S ^ 5 / m
  have hlog : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  have hm' : 0 < m := by linarith
  have hS' : 0 < S := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hp : 1 ≤ S ^ 5 := one_le_pow₀ hS
  have hp' : S ^ 4 ≤ S ^ 5 := by calc
    S ^ 4 = S ^ 4 * 1 := by ring
    _ ≤ S ^ 4 * S := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring
  have hD₁ : Real.sqrt (Real.log (2 * m) / S) + S ^ 4 / m ≤ D := by
    dsimp [D]
    gcongr
  have hD₂ : S ^ 5 / m ≤ D := by dsimp [D]; linarith [Real.sqrt_nonneg (Real.log (2*m)/S)]
  have hD₃ : 1 / m ≤ D := (div_le_div_of_nonneg_right hp hm'.le).trans hD₂
  have hmem' (i : Fin J) : MemLp (spin i - mart i) 2 P :=
    ((hmem i).1.add (hmem i).2.1 |>.add (hmem i).2.2).ae_eq (heq i).symm
  have hb (i : Fin J) : eLpNorm (spin i - mart i) 2 P ≤ ENNReal.ofReal (3 * C₀ * K * D) := by
    rw [eLpNorm_congr_ae (heq i)]
    calc
      _ ≤ eLpNorm (start i) 2 P + eLpNorm (drift i) 2 P + eLpNorm (endpoint i) 2 P :=
        calc
          _ ≤ eLpNorm (start i + drift i) 2 P + eLpNorm (endpoint i) 2 P :=
            eLpNorm_add_le (by norm_num)
          _ ≤ _ := add_le_add
            (eLpNorm_add_le (μ := P) (p := 2) (f := start i) (g := drift i) (by norm_num))
            le_rfl
      _ ≤ ENNReal.ofReal (C₀ * K * D) + ENNReal.ofReal (C₀ * K * D) +
          ENNReal.ofReal (C₀ * K * D) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact (hstart i).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hD₁ (mul_nonneg hC hK)))
        · exact (hdrift i).trans (ENNReal.ofReal_le_ofReal (by
            simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hD₂ (mul_nonneg hC hK)))
        · exact (hend i).trans (ENNReal.ofReal_le_ofReal (by
            rw [← mul_one (C₀ * K), mul_div_assoc]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hD₃ (mul_nonneg hC hK)))
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have h := fieldPack_eLpNorm_le (fun i => spin i - mart i) _ (by positivity) hmem' hb
  simpa only [Fintype.card_fin, D, Pi.sub_apply, PiLp.sub_apply, mul_left_comm,
    mul_assoc, mul_comm] using h

end SigmaModel
