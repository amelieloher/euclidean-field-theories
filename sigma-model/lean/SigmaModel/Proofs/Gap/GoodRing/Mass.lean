module

public import SigmaModel.Defs.Gap.Vertex
public import SigmaModel.Proofs.Gap.GoodRing.Resample

/-!
# Masses and prescribed laws of a finite vertex law

Positivity, measurability and marginalisation of the masses of `Gap.VertexLaw`, for
GapBadSide and GapGoodRing (P2:L5778, L5982–5999). The extended mass `lmass` is the
lower integral of the weight.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapBadSide

open Gap

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X)

/-- The product of the base measure over all sites. -/
noncomputable abbrev prodBase : Measure v.Array := Measure.pi fun _ => v.base

/-- The mass with the coordinates in `S` fixed, as a lower integral. -/
noncomputable def lmass (S : v.Sites) (q : v.Array) : ℝ≥0∞ :=
  ∫⁻ z, v.weight (probPatch S q z) ∂prodBase v

theorem measurable_weight : Measurable v.weight :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp v.measurable_energy.neg)

theorem measurable_lmass (S : v.Sites) : Measurable (lmass v S) := by
  have h : Measurable (fun p : v.Array × v.Array => v.weight (probPatch S p.1 p.2)) :=
    (measurable_weight v).comp (Prescribed.measurable_patch S)
  exact h.lintegral_prod_right'

theorem mass_eq_toReal (S : v.Sites) (q : v.Array) : v.mass S q = (lmass v S q).toReal := by
  have hm : Measurable fun z : v.Array => Real.exp (-v.energy (probPatch S q z)) :=
    Real.measurable_exp.comp
      (v.measurable_energy.comp (Prescribed.measurable_patch_right S q)).neg
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le) hm.aestronglyMeasurable

theorem lmass_congr {S : v.Sites} {q q' : v.Array} (h : ∀ x ∈ S, q x = q' x) :
    lmass v S q = lmass v S q' := by
  rw [lmass, lmass, Prescribed.patch_eq_of_agree S h]

variable {v} {C c : ℝ}

/-- One-site increments bound the total oscillation of the energy. -/
theorem energy_oscillation (h : v.increments C c) (q q' : v.Array) :
    |v.energy q - v.energy q'| ≤ C * Fintype.card (Site v.w v.w) := by
  have key : ∀ s : v.Sites, ∀ q : v.Array, (∀ x ∉ s, q x = q' x) →
      |v.energy q - v.energy q'| ≤ C * s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro q hq
      have : q = q' := funext fun x => hq x (by simp)
      simp [this]
    | insert a s ha ih =>
      intro q hq
      have h1 : |v.energy (Function.update q a (q' a)) - v.energy q| ≤ C := h.1 q a (q' a)
      have h2 := ih (Function.update q a (q' a)) (fun x hx => by
        by_cases hxa : x = a
        · subst hxa; simp
        · rw [Function.update_of_ne hxa]; exact hq x (by simp [hxa, hx]))
      rw [abs_sub_comm] at h1
      have h3 := abs_sub_le (v.energy q) (v.energy (Function.update q a (q' a))) (v.energy q')
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith
  simpa using key Finset.univ q (by simp)

/-- The weight lies between two positive finite constants. -/
theorem weight_bounds (h : v.increments C c) :
    ∃ lo hi : ℝ≥0∞, 0 < lo ∧ hi < ∞ ∧ ∀ q, lo ≤ v.weight q ∧ v.weight q ≤ hi := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨q₀⟩ : Nonempty v.Array := inferInstance
  refine ⟨ENNReal.ofReal (Real.exp (-v.energy q₀ - C * Fintype.card (Site v.w v.w))),
    ENNReal.ofReal (Real.exp (-v.energy q₀ + C * Fintype.card (Site v.w v.w))),
    ENNReal.ofReal_pos.2 (Real.exp_pos _), ENNReal.ofReal_lt_top, fun q => ?_⟩
  have hq := abs_le.1 (energy_oscillation h q q₀)
  constructor <;> refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_) <;> linarith

theorem lmass_regular (h : v.increments C c) (S : v.Sites) (q : v.Array) :
    lmass v S q ≠ 0 ∧ lmass v S q ≠ ∞ := by
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := weight_bounds h
  have := Prescribed.weight_mass (fun _ => v.base) v.weight lo hi hlo hhi hb S q
  rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this

theorem ofReal_mass (h : v.increments C c) (S : v.Sites) (q : v.Array) :
    ENNReal.ofReal (v.mass S q) = lmass v S q := by
  rw [mass_eq_toReal, ENNReal.ofReal_toReal (lmass_regular h S q).2]

theorem mass_pos (h : v.increments C c) (S : v.Sites) (q : v.Array) : 0 < v.mass S q := by
  rw [mass_eq_toReal]
  exact ENNReal.toReal_pos (lmass_regular h S q).1 (lmass_regular h S q).2

variable (v)

/-- Marginalisation: against a function of the coordinates in `S`, the weight may be
replaced by the mass with `S` fixed, also under a prescription `P ⊆ S`. -/
theorem lintegral_weight_mul {P S : v.Sites} (hPS : P ⊆ S) (q : v.Array)
    {g : v.Array → ℝ≥0∞} (hg : Measurable g)
    (hgS : ∀ a b : v.Array, (∀ x ∈ S, a x = b x) → g a = g b) :
    ∫⁻ z, v.weight (probPatch P q z) * g (probPatch P q z) ∂prodBase v =
      ∫⁻ z, lmass v S (probPatch P q z) * g (probPatch P q z) ∂prodBase v := by
  have hP := Prescribed.measurable_patch_right (X := fun _ => X) P q
  have hF : Measurable fun z => v.weight (probPatch P q z) * g (probPatch P q z) :=
    ((measurable_weight v).comp hP).mul (hg.comp hP)
  rw [lintegral_probPatch (fun _ => v.base) S hF]
  refine lintegral_congr fun a => ?_
  have h1 : ∀ b : v.Array,
      probPatch P q (probPatch S a b) = probPatch S (probPatch P q a) b := by
    intro b
    funext x
    by_cases hxP : x ∈ P
    · simp [probPatch, hxP, hPS hxP]
    · simp [probPatch, hxP]
  have h2 : ∀ b : v.Array, g (probPatch S (probPatch P q a) b) = g (probPatch P q a) :=
    fun b => hgS _ _ fun x hx => by simp [probPatch, hx]
  simp_rw [h1, h2]
  exact lintegral_mul_const _
    ((measurable_weight v).comp (Prescribed.measurable_patch_right S _))

/-- The mass with fewer fixed coordinates averages the mass with more. -/
theorem lmass_eq_lintegral {S T : v.Sites} (hST : S ⊆ T) (q : v.Array) :
    lmass v S q = ∫⁻ z, lmass v T (probPatch S q z) ∂prodBase v := by
  have := lintegral_weight_mul v hST q (g := fun _ => 1) measurable_const (fun _ _ _ => rfl)
  simpa [lmass] using this

/-- Integrals against a prescribed law of functions of the coordinates in `S ⊇ P`. -/
theorem lintegral_given {P S : v.Sites} (hPS : P ⊆ S) (q : v.Array)
    {g : v.Array → ℝ≥0∞} (hg : Measurable g)
    (hgS : ∀ a b : v.Array, (∀ x ∈ S, a x = b x) → g a = g b) :
    ∫⁻ z, g z ∂v.given P q =
      (lmass v P q)⁻¹ *
        ∫⁻ z, lmass v S (probPatch P q z) * g (probPatch P q z) ∂prodBase v := by
  rw [VertexLaw.given, Prescribed.lintegral_law _ _ (measurable_weight v) P q hg,
    lintegral_weight_mul v hPS q hg hgS]
  rfl

theorem law_eq_given (q : v.Array) : v.law = v.given ∅ q := by
  have h : probPatch (X := fun _ : Site v.w v.w => X) ∅ q = id := by
    funext z x
    simp [probPatch]
  rw [VertexLaw.given, probPrescribedLaw, h, Measure.map_id]
  rfl

theorem lintegral_law {S : v.Sites} (q : v.Array) {g : v.Array → ℝ≥0∞} (hg : Measurable g)
    (hgS : ∀ a b : v.Array, (∀ x ∈ S, a x = b x) → g a = g b) :
    ∫⁻ z, g z ∂v.law = (lmass v ∅ q)⁻¹ * ∫⁻ z, lmass v S z * g z ∂prodBase v := by
  have h : probPatch (X := fun _ : Site v.w v.w => X) ∅ q = id := by
    funext z x
    simp [probPatch]
  rw [law_eq_given v q, lintegral_given v (Finset.empty_subset S) q hg hgS, h]
  rfl

variable {v}

theorem isProbabilityMeasure_law (h : v.increments C c) : IsProbabilityMeasure v.law := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨q⟩ : Nonempty v.Array := inferInstance
  constructor
  have h1 := lintegral_law v (S := ∅) q (g := fun _ => 1) measurable_const (fun _ _ _ => rfl)
  have h2 : ∀ z, lmass v ∅ z = lmass v ∅ q := fun z => lmass_congr v (by simp)
  simp only [lintegral_one, mul_one] at h1
  rw [h1]
  simp_rw [h2]
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.inv_mul_cancel (lmass_regular h ∅ q).1 (lmass_regular h ∅ q).2

end SigmaModel.GapBadSide
