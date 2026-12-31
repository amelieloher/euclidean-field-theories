module

public import Phi44.Proofs.S9.Moment.Energy
public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.Moment.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity and normalization of the finite-volume resampling kernel. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.Moment

variable {X : Type} [DecidableEq X]

/-- The uniform-data Boltzmann weight on the finite coordinates. -/
@[expose] noncomputable def spinWeight (e : Fin 4 → X ≃ X) (U : Finset X) (g m a : ℝ)
    (η : X → ℝ) (z : U → ℝ) : ℝ :=
  Real.exp (-energy e U g (SiteData.uniform m a) (extendSpins U η z))

theorem continuous_extendSpins_joint (U : Finset X) :
    Continuous (fun p : (X → ℝ) × (U → ℝ) => extendSpins U p.1 p.2) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ U
  · have hh : Continuous (fun p : (X → ℝ) × (U → ℝ) => p.2 ⟨x, hx⟩) :=
      (continuous_apply (⟨x, hx⟩ : U)).comp continuous_snd
    simpa only [extendSpins, hx, dite_true] using hh
  · have hh : Continuous (fun p : (X → ℝ) × (U → ℝ) => p.1 x) :=
      (continuous_apply x).comp continuous_fst
    simpa only [extendSpins, hx, dite_false] using hh

theorem continuous_spinWeight (e : Fin 4 → X ≃ X) (U : Finset X) (g : ℝ) :
    Continuous (fun p : ((ℝ × ℝ) × (X → ℝ)) × (U → ℝ) =>
      spinWeight e U g p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hc := continuous_extendSpins_joint U |>.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd :
      Continuous (fun p : ((ℝ × ℝ) × (X → ℝ)) × (U → ℝ) => (p.1.2, p.2)))
  have he (x : X) := (continuous_apply x).comp hc
  unfold spinWeight energy SiteData.uniform
  apply Real.continuous_exp.comp
  apply Continuous.neg
  fun_prop

private theorem onsite_lower {g L : ℝ} (hg : 0 < g) {m a : ℝ}
    (hm : |m| ≤ L) (ha : |a| ≤ L) (t : ℝ) :
    t ^ 2 - ((2 + L / 2) ^ 2 / g + L ^ 2 / 4) ≤ m / 2 * t ^ 2 + g / 4 * t ^ 4 - a * t := by
  have hq : 0 ≤ g / 4 * t ^ 4 - (2 + L / 2) * t ^ 2 + (2 + L / 2) ^ 2 / g := by
    apply nonneg_of_mul_nonneg_right _ hg
    calc
      _ = (g * t ^ 2 / 2 - (2 + L / 2)) ^ 2 := by field_simp; ring
      _ ≥ 0 := sq_nonneg _
  have hb := mul_le_mul_of_nonneg_right (abs_le.mp hm).1 (sq_nonneg t)
  have haa : a ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  nlinarith only [hq, hb, haa, sq_nonneg (t - a / 2)]

private theorem weight_domination (e : Fin 4 → X ≃ X) (U : Finset X) {g L : ℝ}
    (hg : 0 < g) {m a : ℝ} (hm : |m| ≤ L) (ha : |a| ≤ L) (η : X → ℝ) (z : U → ℝ) :
    spinWeight e U g m a η z ≤
      Real.exp (U.card * ((2 + L / 2) ^ 2 / g + L ^ 2 / 4)) *
        ∏ i : U, Real.exp (-(z i ^ 2)) := by
  let c := (2 + L / 2) ^ 2 / g + L ^ 2 / 4
  let φ := extendSpins U η z
  have h₁ : ∑ i : U, (z i ^ 2 - c) ≤
      ∑ x ∈ U, (m / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - a * φ x) := by
    rw [← Finset.sum_coe_sort U (fun x => m / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - a * φ x)]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [φ, extendSpins, i.property, dite_true, Subtype.eta] using onsite_lower hg hm ha (z i)
  have h₂ : 0 ≤ ∑ k, ∑ y ∈ U ∪ U.image (e k).symm,
    ((φ y ^ 2 + φ (e k y) ^ 2) / 2 - 1 * φ y * φ (e k y)) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun y _ => by
      nlinarith only [sq_nonneg (φ y - φ (e k y))]
  rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_neg_distrib]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h₁
  change -energy e U g (SiteData.uniform m a) φ ≤ _
  simp only [energy, SiteData.uniform]
  dsimp only [c] at h₁
  linarith only [h₁, h₂]

omit [DecidableEq X] in
private theorem integrable_product_gaussian (U : Finset X) :
    Integrable (fun z : U → ℝ => ∏ i, Real.exp (-(z i ^ 2))) := by
  rw [volume_pi]
  have hi : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos
  exact Integrable.fintype_prod (f := fun (_ : U) t => Real.exp (-(t ^ 2))) (fun _ => hi)

theorem integrable_spinWeight (e : Fin 4 → X ≃ X) (U : Finset X) {g : ℝ} (hg : 0 < g)
    (m a : ℝ) (η : X → ℝ) : Integrable (spinWeight e U g m a η) := by
  have hc : Continuous (spinWeight e U g m a η) := by
    unfold spinWeight
    exact Real.continuous_exp.comp (continuous_energy e U g (SiteData.uniform m a) η).neg
  let L := max |m| |a|
  let C := Real.exp (U.card * ((2 + L / 2) ^ 2 / g + L ^ 2 / 4))
  refine ((integrable_product_gaussian U).const_mul C).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < spinWeight e U g m a η z from Real.exp_pos _)]
  exact weight_domination e U hg (le_max_left _ _) (le_max_right _ _) η z

theorem spinWeight_ne_zero_top (e : Fin 4 → X ≃ X) (U : Finset X) {g : ℝ} (hg : 0 < g)
    (m a : ℝ) (η : X → ℝ) :
    (∫⁻ z, ENNReal.ofReal (spinWeight e U g m a η z)) ≠ 0 ∧
    (∫⁻ z, ENNReal.ofReal (spinWeight e U g m a η z)) ≠ ⊤ := by
  have hi := integrable_spinWeight e U hg m a η
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ⟨(ENNReal.ofReal_pos.mpr (integral_exp_pos hi)).ne', ENNReal.ofReal_ne_top⟩

private theorem continuous_weighted_integral [Countable X] (e : Fin 4 → X ≃ X) (U : Finset X)
    {g : ℝ} (hg : 0 < g) (f : BoundedContinuousFunction (X → ℝ) ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (X → ℝ) =>
      ∫ z, spinWeight e U g p.1.1 p.1.2 p.2 z * f (extendSpins U p.2 z)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let L := max |p.1.1| |p.1.2| + 1
  let C := Real.exp (U.card * ((2 + L / 2) ^ 2 / g + L ^ 2 / 4))
  have hcont : Continuous fun q : ((ℝ × ℝ) × (X → ℝ)) × (U → ℝ) =>
      spinWeight e U g q.1.1.1 q.1.1.2 q.1.2 q.2 * f (extendSpins U q.1.2 q.2) :=
    (continuous_spinWeight e U g).mul (f.continuous.comp ((continuous_extendSpins_joint U).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hm : Continuous fun q : (ℝ × ℝ) × (X → ℝ) => |q.1.1| :=
    (continuous_fst.comp continuous_fst).abs
  have ha : Continuous fun q : (ℝ × ℝ) × (X → ℝ) => |q.1.2| :=
    (continuous_snd.comp continuous_fst).abs
  have hml : |p.1.1| < L := (le_max_left _ _).trans_lt (lt_add_one _)
  have hal : |p.1.2| < L := (le_max_right _ _).trans_lt (lt_add_one _)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => (C * ‖f‖) * ∏ i : U, Real.exp (-(z i ^ 2)))
    (Eventually.of_forall fun q => (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ ((integrable_product_gaussian U).const_mul _) ?_
  · filter_upwards [(tendsto_order.1 (hm.continuousAt (x := p))).2 L hml,
      (tendsto_order.1 (ha.continuousAt (x := p))).2 L hal] with q hq hq'
    exact ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos
        (show 0 < spinWeight e U g q.1.1 q.1.2 q.2 z from Real.exp_pos _)]
      refine (mul_le_mul (weight_domination e U hg hq.le hq'.le q.2 z)
        (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp only [C]
      ring
  · exact ae_of_all _ fun z => (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem specification_as_tilt {g : ℝ} (hg : 0 < g) (m a : ℝ) (U : Finset Site) (η : Field) :
    specification g m a U η =
      (volume.tilted fun z => -energy latticeStep U g (SiteData.uniform m a)
        (extendSpins U η z)).map (extendSpins U η) := by
  have hi := integrable_spinWeight latticeStep U hg m a η
  rw [tilted_eq_inv_smul hi (integral_exp_pos hi)]
  have he : Measurable (extendSpins U η) := measurable_glue U η
  rw [Measure.map_smul _ he.aemeasurable, specification]
  simp only [energy_lattice, dataLocalEnergy_uniform]
  rfl

theorem continuous_specification_test {g : ℝ} (hg : 0 < g) (U : Finset Site)
    (f : BoundedContinuousFunction Field ℝ) :
    Continuous (fun p : (ℝ × ℝ) × Field => ∫ φ, f φ ∂specification g p.1.1 p.1.2 U p.2) := by
  let Z (p : (ℝ × ℝ) × Field) := ∫ z, spinWeight latticeStep U g p.1.1 p.1.2 p.2 z
  let A (p : (ℝ × ℝ) × Field) :=
    ∫ z, spinWeight latticeStep U g p.1.1 p.1.2 p.2 z * f (extendSpins U p.2 z)
  have hZ : Continuous Z := by
    simpa only [Z, BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one] using
      continuous_weighted_integral latticeStep U hg (1 : BoundedContinuousFunction Field ℝ)
  have hA : Continuous A := continuous_weighted_integral latticeStep U hg f
  have he (p : (ℝ × ℝ) × Field) :
      (∫ φ, f φ ∂specification g p.1.1 p.1.2 U p.2) = A p / Z p := by
    have hm : Measurable (extendSpins U p.2) := measurable_glue U p.2
    rw [specification_as_tilt hg, integral_map hm.aemeasurable
      f.continuous.aestronglyMeasurable, integral_tilted]
    simp only [smul_eq_mul, A, Z, spinWeight, div_mul_eq_mul_div, integral_div]
  simp_rw [he]
  refine hA.div hZ fun p => (integral_exp_pos (integrable_spinWeight latticeStep U hg
    p.1.1 p.1.2 p.2)).ne'

theorem specification_test_bound (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (m a : ℝ) (U : Finset Site) (η : Field) (f : BoundedContinuousFunction Field ℝ) :
    |∫ φ, f φ ∂specification g m a U η| ≤ ‖f‖ := by
  have : IsProbabilityMeasure (specification g m a U η) :=
    dataSpecification_uniform g m a U η ▸ ((h g hg).1 (SiteData.uniform m a) U η).1
  simpa only [← Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := specification g m a U η)
      (ae_of_all _ f.norm_coe_le_norm))

end Phi44.Proofs.Moment
