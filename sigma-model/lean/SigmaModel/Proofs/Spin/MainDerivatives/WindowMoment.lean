module

public import SigmaModel.Statements.Spin.Output
import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Window size moments

`SpinWindowSizeMoment` formalizes the moment bound in L3402 and L3404.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

private theorem lattice_norm_le (z : Lattice) : ‖z‖ ≤ euclNorm z :=
  (pi_norm_le_iff_of_nonneg (ObsTorus.euclNorm_nonneg z)).mpr fun i => by
    rw [Int.norm_eq_abs]
    exact ObsTorus.coord_abs_le z i

private theorem lattice_rpow_summable {q : ℝ} (hq : 2 < q) :
    Summable (fun z : Lattice => euclNorm z ^ (-q)) := by
  refine (EisensteinSeries.summable_one_div_norm_rpow hq).of_nonneg_of_le
    (fun z => Real.rpow_nonneg (ObsTorus.euclNorm_nonneg z) _) fun z => ?_
  by_cases hz : z = 0
  · subst z
    simp [euclNorm]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) (lattice_norm_le z) (by linarith)

private theorem eLpNorm_nonneg_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0} (hq : 0 < q) {f : Ω → ℝ} (hf : StronglyMeasurable f)
    (hn : ∀ x, 0 ≤ f x) :
    eLpNorm f (q : ℝ≥0∞) μ =
      (∫⁻ x, ENNReal.ofReal (f x) ^ (q : ℝ) ∂μ) ^ (q : ℝ)⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq.ne') (by simp)
    hf.aestronglyMeasurable, ENNReal.coe_toReal, one_div]
  simp only [Real.enorm_eq_ofReal (hn _)]

private theorem finite_sup_moment {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {q : ℝ≥0} (hq : 0 < q) (f : I → Ω → ℝ)
    (hf : ∀ i, StronglyMeasurable (f i)) (hn : ∀ i x, 0 ≤ f i x) :
    let F := fun x => (⨆ i, ENNReal.ofReal (f i x)).toReal
    StronglyMeasurable F ∧
      (∀ x, (⨆ i, ENNReal.ofReal (f i x)) ≠ ∞) ∧
      eLpNorm F (q : ℝ≥0∞) μ ≤ (∑ i, eLpNorm (f i) (q : ℝ≥0∞) μ ^ (q : ℝ)) ^ (q : ℝ)⁻¹ := by
  classical
  intro F
  let M (x : Ω) := ⨆ i, ENNReal.ofReal (f i x)
  have hF : StronglyMeasurable F :=
    (Measurable.iSup fun i => (hf i).measurable.ennreal_ofReal).ennreal_toReal.stronglyMeasurable
  have hM (x : Ω) : M x ≠ ∞ := iSup_ne_top fun _ => ENNReal.ofReal_ne_top
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨hF, hM, ?_⟩
  rw [eLpNorm_nonneg_rpow hq hF (fun _ => ENNReal.toReal_nonneg)]
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr q.coe_nonneg)
  calc
    _ ≤ ∫⁻ x, ∑ i, ENNReal.ofReal (f i x) ^ (q : ℝ) ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (M x).toReal ^ (q : ℝ) ≤ _
      rw [ENNReal.ofReal_toReal (hM x)]
      apply (ENNReal.le_rpow_inv_iff hqr).mp
      exact iSup_le fun i => (ENNReal.le_rpow_inv_iff hqr).mpr
        (Finset.single_le_sum (f := fun j => ENNReal.ofReal (f j x) ^ (q : ℝ))
          (fun _ _ => zero_le) (Finset.mem_univ i))
    _ = _ := by
      rw [lintegral_finsetSum Finset.univ (fun i _ =>
        (hf i).measurable.ennreal_ofReal.pow_const _)]
      simp_rw [eLpNorm_nonneg_rpow hq (hf _) (hn _),
        ENNReal.rpow_inv_rpow (show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne')]

theorem SpinWindowSizeMoment.proof : SpinWindowSizeMoment.Stmt := by
  classical
  intro p q C J hp hpq hq hC hJ
  have hq₀ : 0 < q := lt_of_lt_of_le zero_lt_one (hp.trans hpq)
  let W : Lattice → ℝ := fun z => (C / J) ^ (q : ℝ) * euclNorm z ^ (-(q : ℝ))
  have hW : Summable W := ((lattice_rpow_summable (by exact_mod_cast hq)).mul_left _)
  have hW₀ (z : Lattice) : 0 ≤ W z :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hC.le (zero_le_one.trans hJ)) _)
      (Real.rpow_nonneg (ObsTorus.euclNorm_nonneg z) _)
  let B := ∑' z, W z
  have hB : 0 ≤ B := tsum_nonneg hW₀
  refine ⟨1 + B ^ (q : ℝ)⁻¹, by positivity, ?_⟩
  intro S o b n hb μ _ hchord
  let I := {y : S // y ≠ o}
  let z (y : I) : Lattice := y.1.1 - o.1
  have hz : Function.Injective z := by
    intro y y' h
    apply Subtype.ext (Subtype.ext _)
    simpa only [z, sub_add_cancel] using congrArg (fun d : Lattice => d + o.1) h
  let e : I ↪ Lattice := ⟨z, hz⟩
  have hsum : (∑ y : I, W (z y)) ≤ B := by
    change (∑ y : I, W (e y)) ≤ B
    rw [← Finset.sum_map]
    exact hW.sum_le_tsum _ (fun j _ => hW₀ j)
  let D (y : I) := J * spinNoise b * euclNorm (z y) ^ 2
  have hd (y : I) : 0 < euclNorm (z y) := by
    apply lt_of_lt_of_le (norm_pos_iff.mpr _) (lattice_norm_le _)
    exact fun h => y.2 (Subtype.ext (sub_eq_zero.mp h))
  have hnoise : 0 < spinNoise b := by unfold spinNoise; positivity
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hD (y : I) : 0 < D y := mul_pos (mul_pos hJ₀ hnoise) (pow_pos (hd y) _)
  let f (y : I) (v : Config S n) := ‖(v y.1 : Amb n) - v o‖ / D y
  have hf₀ (y : I) (v : Config S n) : 0 ≤ f y v := div_nonneg (norm_nonneg _) (hD y).le
  have hscale (y : I) : f y = (D y)⁻¹ • (fun v : Config S n => ‖(v y.1 : Amb n) - v o‖) := by
    ext v
    simp [f, div_eq_mul_inv, mul_comm]
  have hf (y : I) : StronglyMeasurable (f y) := by
    rw [hscale]
    exact (hchord y.1).1.const_smul _
  have hbound (y : I) :
      eLpNorm (f y) (q : ℝ≥0∞) μ ≤ ENNReal.ofReal (C / J / euclNorm (z y)) := by
    rw [hscale, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hchord y.1).2 zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [D]
    field_simp [hJ₀.ne', hnoise.ne', (hd y).ne']
    ring
  have hpow (y : I) : eLpNorm (f y) (q : ℝ≥0∞) μ ^ (q : ℝ) ≤ ENNReal.ofReal (W (z y)) := by
    refine (ENNReal.rpow_le_rpow (hbound y) q.coe_nonneg).trans_eq ?_
    have hCJ : 0 ≤ C / J := div_nonneg hC.le hJ₀.le
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hCJ (hd y).le) q.coe_nonneg]
    congr 1
    dsimp only [W]
    rw [Real.div_rpow hCJ (hd y).le, Real.rpow_neg (hd y).le, div_eq_mul_inv]
  let F : Config S n → ℝ := fun v => (⨆ y, ENNReal.ofReal (f y v)).toReal
  obtain ⟨hF, hfin, hFn⟩ := finite_sup_moment (μ := μ) hq₀ f hf hf₀
  have hFbound : eLpNorm F (q : ℝ≥0∞) μ ≤ ENNReal.ofReal (B ^ (q : ℝ)⁻¹) := by
    refine hFn.trans ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg hB (inv_nonneg.mpr q.coe_nonneg)]
    apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr q.coe_nonneg)
    calc
      _ ≤ ∑ y : I, ENNReal.ofReal (W (z y)) := Finset.sum_le_sum fun y _ => hpow y
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hW₀ (z y))]
        exact ENNReal.ofReal_le_ofReal hsum
  have he : (fun v : Config S n => (spinSize o b J v).toReal) = (fun _ => 1) + F := by
    funext v
    rw [spinSize, ENNReal.toReal_add ENNReal.one_ne_top (hfin v)]
    rfl
  rw [he]
  refine ⟨stronglyMeasurable_const.add hF, ?_⟩
  have hp' : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  refine (eLpNorm_add_le hp').trans ?_
  rw [eLpNorm_const (1 : ℝ) (ne_of_gt (zero_lt_one.trans_le hp'))
    (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one,
    Real.enorm_eq_ofReal zero_le_one,
    ENNReal.ofReal_add zero_le_one (by positivity)]
  have hpq' : (p : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hpq
  exact add_le_add_right ((eLpNorm_le_eLpNorm_of_exponent_le hpq').trans hFbound) _

end SigmaModel


