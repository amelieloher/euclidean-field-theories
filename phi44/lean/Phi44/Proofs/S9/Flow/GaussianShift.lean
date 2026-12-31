module

public import Phi44.Defs.Fnd.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Density
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FunProp

/-!
# Single-site translation of independent Gaussian noise

Translating one Gaussian coordinate costs a uniformly positive density
ratio on a bounded interval of that coordinate. The ratio has no
dependence on the dimension of the product. This yields full support
for the limiting law in Step 2.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44.Proofs

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

private theorem density_shift_bound (j : Y) (d R : ℝ) (z : Y → ℝ) (hz : |z j| ≤ R) :
    Real.exp (-(|d| * R + d ^ 2 / 2)) *
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card Y * Real.exp (-(1 / 2) * ∑ i, z i ^ 2)) ≤
    (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card Y *
      Real.exp (-(1 / 2) * ∑ i, (z + (Pi.single j d : Y → ℝ)) i ^ 2) := by
  have he : (∑ i, (z + (Pi.single j d : Y → ℝ)) i ^ 2) = (∑ i, z i ^ 2) + (2 * z j * d + d ^ 2) := by
    have hh (i : Y) : (z + (Pi.single j d : Y → ℝ)) i ^ 2 =
        z i ^ 2 + if i = j then 2 * z j * d + d ^ 2 else 0 := by
      by_cases h : i = j
      · subst i
        simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
        ring
      · simp only [Pi.add_apply, Pi.single_eq_of_ne h, ite_eq_right h, add_zero]
    simp_rw [hh]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [mul_left_comm, ← Real.exp_add, he]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  have hc : z j * d ≤ |d| * R := by
    calc
      _ ≤ |z j * d| := le_abs_self _
      _ = |d| * |z j| := by rw [abs_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  linarith only [hc]

private theorem noise_translate (j : Y) (d R : ℝ) (U : Set (Y → ℝ)) (hU : MeasurableSet U) :
    ENNReal.ofReal (Real.exp (-(|d| * R + d ^ 2 / 2))) *
      stdGaussianField Y (U ∩ {z | |z j| ≤ R}) ≤
    stdGaussianField Y ((fun z => z - Pi.single j d) ⁻¹' U) := by
  let k := Real.exp (-(|d| * R + d ^ 2 / 2))
  let D (z : Y → ℝ) := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card Y *
    Real.exp (-(1 / 2) * ∑ i, z i ^ 2)
  let A := U ∩ {z : Y → ℝ | |z j| ≤ R}
  have hj : Measurable (fun z : Y → ℝ => |z j|) := continuous_abs.comp (continuous_apply j) |>.measurable
  have hA : MeasurableSet A := hU.inter (hj measurableSet_Iic)
  let e (z : Y → ℝ) := z + Pi.single j d
  let f (z : Y → ℝ) := z - Pi.single j d
  have hf : Measurable f := measurable_id.sub measurable_const
  have hd : Measurable (fun z => ENNReal.ofReal (D z)) := by unfold D; fun_prop
  have hV : MeasurableSet (f ⁻¹' A) := hf hA
  have hmap : (volume : Measure (Y → ℝ)).map e = volume := map_add_right_eq_self _ _
  have hpre : e ⁻¹' (f ⁻¹' A) = A := by
    ext z
    change z + Pi.single j d - Pi.single j d ∈ A ↔ z ∈ A
    rw [add_sub_cancel_right]
  change ENNReal.ofReal k * stdGaussianField Y A ≤ stdGaussianField Y (f ⁻¹' U)
  refine le_trans (b := stdGaussianField Y (f ⁻¹' A)) ?_
    (measure_mono (preimage_mono inter_subset_left))
  rw [stdGaussianField_withDensity, withDensity_apply _ hA, withDensity_apply _ hV]
  change ENNReal.ofReal k * (∫⁻ z in A, ENNReal.ofReal (D z) ∂volume) ≤
    ∫⁻ z in f ⁻¹' A, ENNReal.ofReal (D z) ∂volume
  nth_rw 2 [← hmap]
  have he : Measurable e := measurable_id.add measurable_const
  rw [setLIntegral_map hV hd he, hpre]
  rw [← MeasureTheory.lintegral_const_mul _ hd]
  apply setLIntegral_mono' hA
  intro z hz
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (density_shift_bound j d R z hz.2)

/-- The translation estimate persists when the noise is independent of
an arbitrary preceding field. The event is for their sum. -/
public theorem criticalFlow_noiseTranslate {X : Type*} [MeasurableSpace X] {E : Type*}
    [MeasurableSpace E] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X × (Y → ℝ) → E} (hF : Measurable F) (j : Y) (d R : ℝ)
    {U V : Set E} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUV : ∀ x z, F (x, z) ∈ U → F (x, z + Pi.single j d) ∈ V) :
    ENNReal.ofReal (Real.exp (-(|d| * R + d ^ 2 / 2))) *
      (μ.prod (stdGaussianField Y)) ((F ⁻¹' U) ∩ {p | |p.2 j| ≤ R}) ≤
      (μ.prod (stdGaussianField Y)) (F ⁻¹' V) := by
  let S := (F ⁻¹' U) ∩ {p : X × (Y → ℝ) | |p.2 j| ≤ R}
  have hj₀ : Measurable (fun z : Y → ℝ => |z j|) :=
    (continuous_abs.comp (continuous_apply j)).measurable
  have hj : Measurable (fun p : X × (Y → ℝ) => |p.2 j|) := hj₀.comp measurable_snd
  have hS : MeasurableSet S := (hF hU).inter (hj measurableSet_Iic)
  change _ * (μ.prod (stdGaussianField Y)) S ≤ _
  rw [Measure.prod_apply hS, Measure.prod_apply (hF hV),
    ← MeasureTheory.lintegral_const_mul _ (measurable_measure_prodMk_left hS)]
  apply lintegral_mono
  intro x
  have hc : Measurable (fun z : Y → ℝ => F (x, z)) := hF.comp (measurable_const.prodMk measurable_id)
  have hh := noise_translate j d R ((fun z => F (x, z)) ⁻¹' U) (hc hU)
  refine hh.trans (measure_mono ?_)
  intro z hz
  change F (x, z - (Pi.single j d : Y → ℝ)) ∈ U at hz
  change F (x, z) ∈ V
  simpa only [sub_add_cancel] using hUV x (z - (Pi.single j d : Y → ℝ)) hz

/-- Every coordinate of standard Gaussian noise has a tail bound
uniform in the finite index set. -/
public theorem criticalFlow_noiseTail {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ {Y : Type*} [Fintype Y] (j : Y),
      stdGaussianField Y {z | R < |z j|} < δ := by
  let s (n : ℕ) := {x : ℝ | (n : ℝ) < |x|}
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_lt measurable_const continuous_abs.measurable
  have hd : Antitone s := by
    intro i j hij x hx
    change (i : ℝ) < |x|
    exact (Nat.cast_le.mpr hij).trans_lt hx
  have he : ⋂ n, s n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact (hn.trans (Set.mem_iInter.mp hx n)).false
  have ht := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun n => (hs n).nullMeasurableSet) hd ⟨0, (measure_lt_top _ _).ne⟩
  rw [he, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hδ).exists
  refine ⟨n, fun {Y} _ j => ?_⟩
  change Measure.pi (fun _ : Y => gaussianReal 0 1) ((fun z : Y → ℝ => z j) ⁻¹' s n) < δ
  rw [← Measure.map_apply (measurable_pi_apply j) (hs n), (measurePreserving_eval _ j).map_eq]
  exact hn

end Phi44.Proofs
