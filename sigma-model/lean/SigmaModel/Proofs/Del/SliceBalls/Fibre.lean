module

public import SigmaModel.Statements.Del.Balls
import SigmaModel.Proofs.Grad.ProjectionVariance.Basic
import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-! Area and density on a fibre for `DelSliceBalls`, P2:L3927–3932. -/

@[expose] public section

namespace SigmaModel.DelSliceBalls

open Compact Del Set MeasureTheory
open scoped ENNReal

noncomputable section

variable {R : ℕ}

/-- Attach the fixed exterior to a configuration indexed by the sites in the patch. -/
def attach (P : Finset (Site R R)) (e : Spins R 3) (q : Config P 3) : Spins R 3 :=
  fun x => if h : x ∈ P then q ⟨x, h⟩ else e x

@[simp] theorem attach_inside {P : Finset (Site R R)} {e : Spins R 3}
    (q : Config P 3) (x : P) : attach P e q x = q x := by simp [attach, x.property]

@[simp] theorem attach_outside {P : Finset (Site R R)} {e : Spins R 3}
    (q : Config P 3) {x : Site R R} (h : x ∉ P) : attach P e q x = e x := by
  simp [attach, h]

theorem attach_continuous (P : Finset (Site R R)) (e : Spins R 3) :
    Continuous (attach P e) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ P
  · simpa only [attach, dite_eq_left hx] using
      (continuous_apply (⟨x, hx⟩ : P) : Continuous (fun q : Config P 3 => q ⟨x, hx⟩))
  · simpa only [attach, dite_eq_right hx] using
      (continuous_const : Continuous (fun _ : Config P 3 => e x))

theorem attach_of_agreesOff {P : Finset (Site R R)} {e q : Spins R 3}
    (hq : agreesOff P e q) : attach P e (fun x => q x) = q := by
  funext x
  by_cases hx : x ∈ P
  · exact attach_inside _ ⟨x, hx⟩
  · exact (attach_outside _ hx).trans (hq x hx)

variable [NeZero R]

theorem attach_isometry (P : Finset (Site R R)) (e : Spins R 3) :
    Isometry (attach P e) := by
  apply Isometry.of_dist_eq
  intro q v
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 ?_) ((dist_pi_le_iff dist_nonneg).2 ?_)
  · intro x
    by_cases hx : x ∈ P
    · simpa [attach, hx] using dist_le_pi_dist q v (⟨x, hx⟩ : P)
    · simp [attach_outside _ hx]
  · intro x
    simpa using dist_le_pi_dist (attach P e q) (attach P e v) x.val

/-- Product area on the fibre before weighting. -/
def area (P : Finset (Site R R)) (e : Spins R 3) : Measure (Spins R 3) :=
  (productUnif P 3).map (attach P e)

omit [NeZero R] in
theorem area_probability (P : Finset (Site R R)) (e : Spins R 3) :
    IsProbabilityMeasure (area P e) := by
  have := isProbabilityMeasure_sphUnif (n := 3) (by decide)
  have : IsProbabilityMeasure (productUnif P 3) := by unfold productUnif; infer_instance
  unfold area
  infer_instance

omit [NeZero R] in
theorem area_ae (P : Finset (Site R R)) (e : Spins R 3) :
    ∀ᵐ q ∂area P e, agreesOff P e q := by
  rw [area, ae_map_iff (attach_continuous P e).measurable.aemeasurable]
  · exact ae_of_all _ fun q x hx => (attach_outside q hx).symm
  · change MeasurableSet {q : Spins R 3 | ∀ x, x ∉ P → e x = q x}
    rw [show {q : Spins R 3 | ∀ x ∉ P, e x = q x} =
      ⋂ x, ⋂ (_ : x ∉ P), {q : Spins R 3 | e x = q x} by ext q; simp]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun (_ : x ∉ P) =>
      measurableSet_eq_fun (measurable_const (a := e x))
        (measurable_pi_apply (X := fun _ : Site R R => Sph 3) x)

theorem map_read_patch (P : Finset (Site R R)) :
    (productUnif (Site R R) 3).map (fun (q : Spins R 3) (x : P) => q x) = productUnif P 3 := by
  have := isProbabilityMeasure_sphUnif (n := 3) (by decide)
  have he := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : Site R R => sphUnif 3) (fun x => x ∈ P)).map_eq
  change (productUnif (Site R R) 3).map
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site R R => Sph 3) (fun x => x ∈ P)) = _ at he
  have hp := congrArg (Measure.map Prod.fst) he
  rw [Measure.map_map measurable_fst
      (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Site R R => Sph 3) (fun x => x ∈ P)).measurable,
    Measure.map_fst_prod] at hp
  rw [measure_univ, one_smul] at hp
  convert hp using 1
  · rfl
  · unfold productUnif
    rw [Subsingleton.elim (Finset.Subtype.fintype P) (Subtype.fintype (fun x => x ∈ P))]

theorem sliceLaw_eq (t : Tests) (b : ℝ) (U : Spins R 3 → ℝ)
    (P : Finset (Site R R)) (e : Spins R 3) :
    sliceLaw t b U P e = (area P e).withDensity
      (fun q => ENNReal.ofReal (compactWeight t b U q / compactZ t b U)) := by
  unfold sliceLaw area
  rw [← map_read_patch P, Measure.map_map (attach_continuous P e).measurable
    (Measurable.of_eval fun x => measurable_pi_apply x.val)]
  congr 2

/-- The cutoff factors independent of the spins in the interior. -/
def exteriorCutoff (t : Tests) (P : Finset (Site R R)) (e : Spins R 3) : ℝ := by
  classical
  exact ∏ x ∈ Finset.univ.filter (fun x => ¬ affectsCutoff t P x), t.χ e x

private theorem unaffected_cutoff {t : Tests} {P : Finset (Site R R)}
    {e q : Spins R 3} (hq : agreesOff P e q) {x : Site R R}
    (hx : ¬ affectsCutoff t P x) : t.χ e x = t.χ q x := by
  unfold Tests.χ Tests.Ezero
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with ha
  · have hi : a.1 ∉ P ∧ a.tip ∉ P := by
      constructor
      · exact fun h => hx ⟨a, Or.inl h, ha⟩
      · exact fun h => hx ⟨a, Or.inr h, ha⟩
    simp only [chord, hq _ hi.1, hq _ hi.2]
  · rfl

theorem cutoff_prod_eq {t : Tests} {P : Finset (Site R R)} {e q : Spins R 3}
    (hq : agreesOff P e q) (h : ∀ x, affectsCutoff t P x → t.χ q x = 1) :
    ∏ x, t.χ q x = exteriorCutoff t P e := by
  classical
  unfold exteriorCutoff
  rw [← (Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun x => affectsCutoff t P x) (fun x => t.χ q x))]
  have he : ∏ x ∈ Finset.univ.filter (fun x => affectsCutoff t P x), t.χ q x = 1 :=
    Finset.prod_eq_one fun x hx => h x (Finset.mem_filter.mp hx).2
  rw [he, one_mul]
  exact Finset.prod_congr rfl fun x hx => (unaffected_cutoff hq (Finset.mem_filter.mp hx).2).symm

theorem exteriorCutoff_nonneg (t : Tests) (P : Finset (Site R R)) (e : Spins R 3) :
    0 ≤ exteriorCutoff t P e :=
  Finset.prod_nonneg fun _ _ => (t.cut.bounds _).1

/-- Exact density on a patch ball where all the affected cutoffs are one. -/
theorem density_eq {t : Tests} {b : ℝ} {U : Spins R 3 → ℝ}
    {P : Finset (Site R R)} {e q : Spins R 3}
    (hq : agreesOff P e q) (hc : q ∈ chart t.τ)
    (h : ∀ x, affectsCutoff t P x → t.χ q x = 1) :
    compactWeight t b U q / compactZ t b U =
      (exteriorCutoff t P e / compactZ t b U) * Real.exp (-b * spinEnergy t U q) := by
  rw [compactWeight, ite_eq_left hc, cutoff_prod_eq hq h, spinEnergy]
  ring

/-- Compare the slice measure with area on a ball using energy bounds on that ball. -/
theorem density_comparison {t : Tests} {b r lo hi δ : ℝ} {U : Spins R 3 → ℝ}
    {P : Finset (Site R R)} {e q : Spins R 3} (hb : 0 ≤ b) (hZ : 0 < compactZ t b U)
    (hr : r < δ) (hm : marginAt t P δ q)
    (hE : ∀ a ∈ Metric.ball q r, agreesOff P e a →
      lo ≤ spinEnergy t U a ∧ spinEnergy t U a ≤ hi) :
    let α := ENNReal.ofReal (exteriorCutoff t P e / compactZ t b U)
    let A := (area P e).restrict (Metric.ball q r)
    let μ := (sliceLaw t b U P e).restrict (Metric.ball q r)
    (α * ENNReal.ofReal (Real.exp (-b * hi))) • A ≤ μ ∧
      μ ≤ (α * ENNReal.ofReal (Real.exp (-b * lo))) • A := by
  dsimp only
  rw [sliceLaw_eq, restrict_withDensity measurableSet_ball,
    ← withDensity_const, ← withDensity_const]
  have hbase : ∀ᵐ a ∂(area P e).restrict (Metric.ball q r), agreesOff P e a :=
    (area_ae P e).filter_mono (ae_mono Measure.restrict_le_self)
  have heq : ∀ᵐ a ∂(area P e).restrict (Metric.ball q r),
      ENNReal.ofReal (compactWeight t b U a / compactZ t b U) =
        ENNReal.ofReal (exteriorCutoff t P e / compactZ t b U) *
          ENNReal.ofReal (Real.exp (-b * spinEnergy t U a)) := by
    filter_upwards [hbase, ae_restrict_mem measurableSet_ball] with a ha hqa
    obtain ⟨hc, hχ⟩ := hm a ((dist_comm q a).trans_lt (hqa.trans hr))
    rw [density_eq ha hc hχ, ENNReal.ofReal_mul (div_nonneg (exteriorCutoff_nonneg ..) hZ.le)]
  constructor
  · apply withDensity_mono
    filter_upwards [heq, hbase, ae_restrict_mem measurableSet_ball] with a h aext har
    rw [h]
    exact mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hE a har aext).2 (neg_nonpos.mpr hb)))) _
  · apply withDensity_mono
    filter_upwards [heq, hbase, ae_restrict_mem measurableSet_ball] with a h aext har
    rw [h]
    exact mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hE a har aext).1 (neg_nonpos.mpr hb)))) _

/-- A fibre whose exterior cutoff vanishes has zero slice measure. -/
theorem sliceLaw_zero {t : Tests} {b : ℝ} {U : Spins R 3 → ℝ}
    {P : Finset (Site R R)} {e : Spins R 3} (h : exteriorCutoff t P e = 0) :
    sliceLaw t b U P e = 0 := by
  classical
  rw [sliceLaw_eq, ← withDensity_zero (μ := area P e)]
  apply withDensity_congr_ae
  filter_upwards [area_ae P e] with q hq
  have hprod : ∏ x, t.χ q x = 0 := by
    rw [← (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun x => affectsCutoff t P x) (fun x => t.χ q x))]
    have he : (∏ x ∈ Finset.univ.filter (fun x => ¬ affectsCutoff t P x), t.χ q x) =
        exteriorCutoff t P e :=
      Finset.prod_congr rfl fun _ hx => (unaffected_cutoff hq (Finset.mem_filter.mp hx).2).symm
    rw [he, h, mul_zero]
  simp [compactWeight, hprod]

end

end SigmaModel.DelSliceBalls



