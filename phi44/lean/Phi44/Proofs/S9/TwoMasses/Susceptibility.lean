module

public import Phi44.Statements.Foundations.S9.SumOfLevelField
public import Phi44.Proofs.S9.TwoMasses.Pressure
import Phi44.Proofs.P1.DynExist.TorusInvariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The second moment of the constant wave in Proposition 9.3, Step 1. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs

private theorem torusSite_card' (N : ℕ) [NeZero N] : Fintype.card (TorusSite N) = N ^ 4 := by
  simp [TorusSite, ZMod.card]

private theorem spinPair_integrable (hd : DataGibbsIsProbability.Stmt)
    {N : ℕ} [NeZero N] {g : ℝ} (hg : 0 < g) (mass h : ℝ) (x y : TorusSite N) :
    Integrable (fun φ => φ x * φ y) (torusGibbsField N mass g h) := by
  have hm := ((hd g hg).2.1 N (SiteData.uniform mass h)).2 2 ![x, y]
  simpa only [dataTorusGibbs, dataTorusEnergy_uniform, torusGibbsField, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hm

/-- All two-point functions at zero field are integrable. -/
public theorem twoMasses_spinPair_integrable (hd : DataGibbsIsProbability.Stmt)
    {N : ℕ} [NeZero N] {g : ℝ} (hg : 0 < g) (mass : ℝ) (x y : TorusSite N) :
    Integrable (fun φ => φ x * φ y) (torusGibbs N mass g) := by
  rw [← torusGibbsField_zero]
  exact spinPair_integrable hd hg mass 0 x y

private theorem integral_shift {N : ℕ} [NeZero N] (g mass : ℝ) (a : TorusSite N)
    (F : TorusField N → ℝ) :
    (∫ φ, F (DynExist.torusShift N a φ) ∂torusGibbs N mass g) = ∫ φ, F φ ∂torusGibbs N mass g := by
  unfold torusGibbs
  rw [integral_tilted, integral_tilted]
  let w : TorusField N → ℝ := fun φ =>
    Real.exp (-gibbsEnergy N mass g φ) / ∫ ψ, Real.exp (-gibbsEnergy N mass g ψ)
  change (∫ φ, w φ • F (DynExist.torusShift N a φ)) = ∫ φ, w φ • F φ
  have he := (DynExist.measurePreserving_torusShift N a).integral_comp
    (DynExist.torusShift N a).measurableEmbedding (fun φ => w φ • F φ)
  simpa only [w, DynExist.gibbsEnergy_torusShift, Function.comp_def] using he

/-- Translation invariance identifies the spin-sum second moment with volume times susceptibility. -/
public theorem twoMasses_spinSum_second (hd : DataGibbsIsProbability.Stmt)
    {N : ℕ} [NeZero N] {g : ℝ} (hg : 0 < g) (mass : ℝ) :
    (∫ φ, twoMassesSpinSum φ ^ 2 ∂torusGibbs N mass g) =
      (N : ℝ) ^ 4 * ∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs N mass g := by
  classical
  have hi := twoMasses_spinPair_integrable hd hg mass (N := N)
  have he (φ : TorusField N) : twoMassesSpinSum φ ^ 2 = ∑ x, ∑ y, φ x * φ y := by
    rw [twoMassesSpinSum, pow_two]
    exact Finset.sum_mul_sum Finset.univ Finset.univ φ φ
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y)]
  have hreindex (x : TorusSite N) :
      ∑ y, (∫ φ, φ x * φ y ∂torusGibbs N mass g) =
        ∑ y, ∫ φ, φ 0 * φ y ∂torusGibbs N mass g := by
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
    have hs := integral_shift g mass x (fun φ => φ 0 * φ (y - x))
    change _ = ∫ φ, φ 0 * φ (y - x) ∂torusGibbs N mass g
    simpa only [DynExist.torusShift_apply, zero_add, sub_add_cancel] using hs
  simp only [hreindex, Finset.sum_const, Finset.card_univ, torusSite_card', nsmul_eq_mul, Nat.cast_pow]

private theorem integral_conv_sq (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hc : ∫ y, y ∂ν = 0) :
    (∫ x, x ^ 2 ∂μ) ≤ ∫ x, x ^ 2 ∂(μ ∗ ν) := by
  have hiμ : Integrable (fun x : ℝ => x ^ 2) μ := hμ.integrable_sq
  have hiν : Integrable (fun x : ℝ => x ^ 2) ν := hν.integrable_sq
  have hμ₁ : Integrable id μ := hμ.integrable (by norm_num)
  have hν₁ : Integrable id ν := hν.integrable (by norm_num)
  have hcross : Integrable (fun z : ℝ × ℝ => 2 * (z.1 * z.2)) (μ.prod ν) :=
    (hμ₁.mul_prod hν₁).const_mul 2
  rw [Measure.conv, integral_map (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1 + z.2)).aemeasurable
    (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable]
  have he (z : ℝ × ℝ) : (z.1 + z.2) ^ 2 = z.1 ^ 2 + z.2 ^ 2 + 2 * (z.1 * z.2) := by ring
  simp_rw [he]
  have h1 := hiμ.comp_fst ν
  have h2 := hiν.comp_snd μ
  have h12 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) (μ.prod ν) := h1.add h2
  have hc' : (∫ z : ℝ × ℝ, z.1 * z.2 ∂μ.prod ν) = (∫ x, x ∂μ) * ∫ y, y ∂ν :=
    integral_prod_mul id id
  rw [integral_add h12 hcross, integral_add h1 h2, integral_const_mul, hc',
    integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun x : ℝ => x ^ 2)]
  simp only [hc, mul_zero, add_zero, probReal_univ, one_smul]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

private theorem zero_wave {N : ℕ} [NeZero N] (φ : TorusField N) :
    wave 0 φ = (((N : ℝ) ^ 2)⁻¹ * twoMassesSpinSum φ : ℝ) := by
  simp only [wave, waveCoeff, wavePhase, Pi.zero_apply, ZMod.val_zero, zero_mul,
    Finset.sum_const_zero, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    ← Finset.mul_sum, twoMassesSpinSum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sum]

private theorem sqNorm_zero_wave {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    (hw : MemLp (wave 0) 2 μ) :
    (sqNorm μ (wave 0)).toReal = ((N : ℝ) ^ 4)⁻¹ * ∫ φ, twoMassesSpinSum φ ^ 2 ∂μ := by
  have hi := hw.integrable_norm_pow (p := 2) (by decide)
  have he : (sqNorm μ (wave 0)).toReal = ∫ φ, ‖wave 0 φ‖ ^ 2 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hi.aestronglyMeasurable, sqNorm]
    congr 1
    apply lintegral_congr
    intro φ
    simp only [enorm_eq_nnnorm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [he, ← integral_const_mul]
  congr 1
  funext φ
  rw [zero_wave, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- The nonnegative Gaussian noise contribution can be dropped from the
constant-wave second moment, paper line 2820. -/
public theorem twoMasses_susceptibility_le
    (hs : SumOfLevelField.Stmt) (hd : DataGibbsIsProbability.Stmt)
    {b Q M n : ℕ} [NeZero b] [NeZero Q] (hb : Odd b) (hn : n ≤ M)
    {g mass : ℝ} (hg : 0 < g) (hw : MemLp (wave 0) 2 (levelLaw b Q M mass g n)) :
    (∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs (levelSide Q b M 0) mass g) ≤
      ((b : ℝ) ^ n) ^ 2 * (sqNorm (levelLaw b Q M mass g n) (wave 0)).toReal := by
  let L := levelSide Q b M 0
  let N := levelSide Q b M n
  let R := (b : ℝ) ^ n
  let μ := torusGibbs L mass g
  let κ := levelLaw b Q M mass g n
  let S := twoMassesSpinSum (N := L)
  let U := twoMassesSpinSum (N := N)
  let F : TorusField L → ℝ := fun φ => R⁻¹ ^ 3 * S φ
  let v : ℝ≥0 := Real.toNNReal ((N : ℝ) ^ 4 * (tau b n + R⁻¹ ^ 2 / 64))
  have hD := (hd g hg).2.2 L mass
  let : IsProbabilityMeasure μ := (hD 0).2.isProbabilityMeasure
  have hμ : MemLp S 2 μ := by
    have hz : (0 : ℝ) ∈ interior (integrableExpSet S μ) := by
      rw [twoMasses_integrableExpSet (fun h => (hD h).1) (hD 0).2, interior_univ]
      exact Set.mem_univ _
    apply (memLp_two_iff_integrable_sq twoMasses_spinSum_measurable.aestronglyMeasurable).mpr
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet hz (2 : ℕ)
  have hF : Measurable F := twoMasses_spinSum_measurable.const_mul _
  have hU : Measurable U := twoMasses_spinSum_measurable
  have he : κ.map U = μ.map F ∗ gaussianReal 0 v := (hs b Q M hb mass g hg n hn).2.2.2
  let : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hF₂ : MemLp id 2 (μ.map F) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hF.aemeasurable).2 (hμ.const_mul _)
  have hi := integral_conv_sq (μ.map F) (gaussianReal 0 v) hF₂
    (memLp_id_gaussianReal 2) integral_id_gaussianReal
  rw [← he, integral_map hF.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable,
    integral_map hU.aemeasurable (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable] at hi
  change (∫ φ, (R⁻¹ ^ 3 * S φ) ^ 2 ∂μ) ≤ ∫ φ, U φ ^ 2 ∂κ at hi
  simp_rw [mul_pow, ← pow_mul] at hi
  rw [integral_const_mul, twoMasses_spinSum_second hd hg mass] at hi
  have hL : (L : ℝ) = R * N := by
    dsimp [L, R, N, levelSide]
    push_cast
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hn]
  have hR : 0 < R := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [sqNorm_zero_wave hw]
  rw [← mul_assoc]
  change _ ≤ R ^ 2 * ((N : ℝ) ^ 4)⁻¹ * (∫ φ, U φ ^ 2 ∂κ)
  rw [hL] at hi
  convert mul_le_mul_of_nonneg_left hi (show 0 ≤ R ^ 2 * ((N : ℝ) ^ 4)⁻¹ by positivity) using 1
  field_simp [hR.ne', hN.ne']
  rw [one_div, show 3 * 2 = (6 : ℕ) by decide, inv_pow R 6,
    mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]

end Phi44.Proofs
