module

public import SigmaModel.Statements.Gap.Density
public import SigmaModel.Proofs.Gap.ConditionalDensity.Proof
public import SigmaModel.Proofs.Gap.DirectInfluence.Influence

/-!
# Log masses of a finite vertex law (towards `GapRingEntropyStep`)

P2:L5778–5785. The logarithm `lm S z` of the integral of the weight with the coordinates in `S`
fixed to those of `z`: positivity, dependence on the coordinates, the tower identity, the integral
against a prescribed law, and the influence of far sites on a projected conditional density.
These are general facts about a `VertexLaw` with bounded one-site increments.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapRingEntropyStep

open Gap

variable {X : Type} [MeasurableSpace X] (v : VertexLaw X)

/-- The product base measure on all arrays. -/
noncomputable abbrev baseArray : Measure v.Array := Measure.pi fun _ => v.base

/-- The logarithm of the unnormalised integral with the coordinates in `S` fixed. -/
@[expose] noncomputable def lm (S : v.Sites) (z : v.Array) : ℝ := Real.log (v.mass S z)

/-- The one-site and mixed increment bounds with their constants. -/
structure Increments (C c : ℝ) : Prop where
  C_pos : 0 < C
  c_pos : 0 < c
  inc : v.increments C c

variable {v} {C c : ℝ}

theorem mass_pos (h : Increments v C c) (S : v.Sites) (q : v.Array) : 0 < v.mass S q :=
  (GapDirectInfluence.integrable_and_mass_pos v C h.inc.1 S q).2

theorem integrable_fibre (h : Increments v C c) (S : v.Sites) (q : v.Array) :
    Integrable (fun z => Real.exp (-v.energy (probPatch S q z))) (baseArray v) :=
  (GapDirectInfluence.integrable_and_mass_pos v C h.inc.1 S q).1

theorem measurable_mass (h : Increments v C c) (S : v.Sites) : Measurable (v.mass S) :=
  ((GapConditionalDensity.proof X v C c h.C_pos h.c_pos h.inc).1 S).1

theorem measurable_lm (h : Increments v C c) (S : v.Sites) : Measurable (lm v S) :=
  Real.measurable_log.comp (measurable_mass h S)

theorem exp_lm (h : Increments v C c) (S : v.Sites) (z : v.Array) :
    Real.exp (lm v S z) = v.mass S z :=
  Real.exp_log (mass_pos h S z)

theorem mass_congr (S : v.Sites) {q q' : v.Array} (hq : ∀ x ∈ S, q x = q' x) :
    v.mass S q = v.mass S q' := by
  unfold VertexLaw.mass
  rw [Prescribed.patch_eq_of_agree S hq]

theorem lm_congr (S : v.Sites) {q q' : v.Array} (hq : ∀ x ∈ S, q x = q' x) :
    lm v S q = lm v S q' := by
  unfold lm
  rw [mass_congr S hq]

theorem lm_patch_of_disjoint {S A : v.Sites} (h : Disjoint S A) (z u : v.Array) :
    lm v S (probPatch A z u) = lm v S u :=
  lm_congr S fun x hx => by simp [probPatch, Finset.disjoint_left.mp h hx]

theorem lm_patch_of_subset {S A : v.Sites} (h : S ⊆ A) (z u : v.Array) :
    lm v S (probPatch A z u) = lm v S z :=
  lm_congr S fun x hx => by simp [probPatch, h hx]

/-- The log conditional density of the sites `Y` given `P`. -/
@[expose] noncomputable def lcd (Y P : v.Sites) (z : v.Array) : ℝ := lm v (Y ∪ P) z - lm v P z

theorem log_conditionalDensity (h : Increments v C c) (Y P : v.Sites) (z : v.Array) :
    Real.log (v.conditionalDensity Y P z) = lcd (v := v) Y P z :=
  Real.log_div (mass_pos h _ z).ne' (mass_pos h _ z).ne'

theorem abs_lcd_le (h : Increments v C c) {Y P : v.Sites} (hYP : Disjoint Y P) (z : v.Array) :
    |lcd (v := v) Y P z| ≤ C * Y.card := by
  rw [← log_conditionalDensity h]
  exact (((GapConditionalDensity.proof X v C c h.C_pos h.c_pos h.inc).2.2 Y P hYP).2 z).2.1 z

theorem measurable_lcd (h : Increments v C c) (Y P : v.Sites) : Measurable (lcd (v := v) Y P) :=
  (measurable_lm h _).sub (measurable_lm h _)

theorem lcd_congr {Y P : v.Sites} {q q' : v.Array} (hq : ∀ x ∈ Y ∪ P, q x = q' x) :
    lcd (v := v) Y P q = lcd (v := v) Y P q' := by
  unfold lcd
  rw [lm_congr _ hq, lm_congr P fun x hx => hq x (Finset.mem_union_right _ hx)]

/-- Splitting the base integral into the coordinates of `A` and the others. -/
theorem integral_patch (A : v.Sites) {f : v.Array → ℝ} (hf : Integrable f (baseArray v)) :
    (∫ x, ∫ u, f (probPatch A x u) ∂baseArray v ∂baseArray v) = ∫ w, f w ∂baseArray v := by
  have hm := Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) A
  have hmap := GapConditionalDensity.map_prod_probPatch (fun _ : Site v.w v.w => v.base) A
  have hf' : Integrable f (((baseArray v).prod (baseArray v)).map
      fun p => probPatch A p.1 p.2) := by rwa [hmap]
  have hint : Integrable (fun p : v.Array × v.Array => f (probPatch A p.1 p.2))
      ((baseArray v).prod (baseArray v)) := hf'.comp_measurable hm
  rw [← integral_prod _ hint, ← integral_map hm.aemeasurable hf'.aestronglyMeasurable,
    hmap]

/-- The tower identity: integrating out the coordinates of `U` outside `P`. -/
theorem integral_mass_patch (h : Increments v C c) {P U : v.Sites} (hPU : P ⊆ U)
    (q : v.Array) :
    (∫ x, v.mass U (probPatch P q x) ∂baseArray v) = v.mass P q := by
  have key : ∀ x y : v.Array,
      probPatch U (probPatch P q x) y = probPatch P q (probPatch U x y) := by
    intro x y
    funext i
    by_cases hi : i ∈ P
    · simp [probPatch, hi, hPU hi]
    · by_cases hj : i ∈ U <;> simp [probPatch, hi, hj]
  have h1 : ∀ x, v.mass U (probPatch P q x) =
      ∫ y, Real.exp (-v.energy (probPatch P q (probPatch U x y))) ∂baseArray v := by
    intro x
    unfold VertexLaw.mass
    simp only [key]
  simp only [h1]
  exact integral_patch (v := v) U (integrable_fibre h P q)

/-- A measurable function bounded in absolute value is integrable. -/
theorem integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (h : ∀ z, |f z| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact h z)

/-- The integral against a prescribed law, as a weighted base integral. -/
theorem integral_given_weight (h : Increments v C c) (P : v.Sites) (q : v.Array)
    {f : v.Array → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂v.given P q) =
      (∫ x, Real.exp (-v.energy (probPatch P q x)) * f (probPatch P q x) ∂baseArray v) /
        v.mass P q := by
  have hm := Prescribed.measurable_patch_right (X := fun _ : Site v.w v.w => X) P q
  have hw : Measurable v.weight := (v.measurable_energy.neg.exp).ennreal_ofReal
  have htot : ((baseArray v).withDensity fun y => v.weight (probPatch P q y)) Set.univ =
      ENNReal.ofReal (v.mass P q) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, VertexLaw.mass,
      ofReal_integral_eq_lintegral_ofReal (integrable_fibre h P q)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    rfl
  unfold VertexLaw.given probPrescribedLaw
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, normalize, integral_smul_measure,
    htot, integral_withDensity_eq_integral_toReal_smul (f := fun y => v.weight (probPatch P q y))
      (hw.comp hm) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (mass_pos h P q).le, smul_eq_mul,
    div_eq_inv_mul]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [VertexLaw.weight, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- For a function of the coordinates in `U ⊇ P`, the density on `U` is `mass U / mass P`. -/
theorem integral_given (h : Increments v C c) {P U : v.Sites} (hPU : P ⊆ U) (q : v.Array)
    {f : v.Array → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (hfU : ∀ z z' : v.Array, (∀ x ∈ U, z x = z' x) → f z = f z') :
    (∫ z, f z ∂v.given P q) =
      (∫ x, v.mass U (probPatch P q x) * f (probPatch P q x) ∂baseArray v) / v.mass P q := by
  rw [integral_given_weight h P q hf]
  congr 1
  have hm := Prescribed.measurable_patch_right (X := fun _ : Site v.w v.w => X) P q
  have hint : Integrable
      (fun w => Real.exp (-v.energy (probPatch P q w)) * f (probPatch P q w)) (baseArray v) :=
    (integrable_fibre h P q).mul_bdd (hf.comp hm).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM _)
  rw [← integral_patch (v := v) U hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  have key : ∀ y : v.Array,
      probPatch U (probPatch P q x) y = probPatch P q (probPatch U x y) := by
    intro y
    funext i
    by_cases hi : i ∈ P
    · simp [probPatch, hi, hPU hi]
    · by_cases hj : i ∈ U <;> simp [probPatch, hi, hj]
  -- the outer variable carries the coordinates of `U`
  have hf' : ∀ y : v.Array, f (probPatch P q (probPatch U x y)) = f (probPatch P q x) := by
    intro y
    refine hfU _ _ fun i hi => ?_
    by_cases hiP : i ∈ P <;> simp [probPatch, hi, hiP]
  unfold VertexLaw.mass
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [key y, hf' y]

theorem law_eq_given (z : v.Array) : v.law = v.given ∅ z := by
  have h : probPatch (∅ : v.Sites) z = id := by
    funext y i
    simp [probPatch]
  simp only [VertexLaw.law, VertexLaw.given, probPrescribedLaw, h, Measure.map_id, id_eq]

theorem isProbabilityMeasure_given (h : Increments v C c) (P : v.Sites) (q : v.Array) :
    IsProbabilityMeasure (v.given P q) :=
  (((GapConditionalDensity.proof X v C c h.C_pos h.c_pos h.inc).2.2 ∅ P
    (Finset.disjoint_empty_left _)).2 q).1

theorem isProbabilityMeasure_law (h : Increments v C c) : IsProbabilityMeasure v.law :=
  (GapConditionalDensity.proof X v C c h.C_pos h.c_pos h.inc).2.1

theorem integral_law (h : Increments v C c) (U : v.Sites) (z₀ : v.Array)
    {f : v.Array → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (hfU : ∀ z z' : v.Array, (∀ x ∈ U, z x = z' x) → f z = f z') :
    (∫ z, f z ∂v.law) =
      (∫ x, v.mass U x * f x ∂baseArray v) / v.mass ∅ z₀ := by
  rw [law_eq_given z₀, integral_given h (Finset.empty_subset U) z₀ hf hM hfU]
  have : ∀ x : v.Array, probPatch (∅ : v.Sites) z₀ x = x := fun x => by
    funext i
    simp [probPatch]
  simp only [this]

/-- Influence of the sites outside `B` and `U` on the density of `Y ⊆ B` given `U`:
it is at most the direct interaction with the free block `B`. P2:L5853–5858. -/
theorem abs_lcd_sub_le (h : Increments v C c) {B Y U : v.Sites} (hYB : Y ⊆ B)
    (hUB : Disjoint U B) (z : v.Array) :
    |lcd (v := v) Y U z - lcd (v := v) Y (Finset.univ \ B) z| ≤
      interaction C c B (Finset.univ \ (B ∪ U)) := by
  set E := Finset.univ \ B with hE
  set T := Finset.univ \ (B ∪ U) with hT
  have hUE : U ⊆ E := fun i hi => by
    simp [hE, Finset.disjoint_left.mp hUB hi]
  have hYE : Disjoint Y E := Finset.disjoint_left.mpr fun i hi hiE => by
    rw [hE, Finset.mem_sdiff] at hiE
    exact hiE.2 (hYB hi)
  set I := interaction C c B T with hI
  set L := lcd (v := v) Y E z with hL
  -- the integrand: two masses on the exterior of `B`
  have hpt : ∀ x : v.Array,
      |lm v (Y ∪ E) (probPatch (Y ∪ U) z x) - lm v E (probPatch (Y ∪ U) z x) - L| ≤ I := by
    intro x
    set w := probPatch (Y ∪ U) z x with hw
    set w' : v.Array := probPatch (B \ Y) z w with hw'
    have h1 : lcd (v := v) Y E w = lcd (v := v) Y E w' := by
      refine lcd_congr fun i hi => ?_
      have : i ∉ B \ Y := by
        rcases Finset.mem_union.mp hi with hi | hi
        · simp [hi]
        · rw [hE, Finset.mem_sdiff] at hi
          simp [hi.2]
      simp only [hw', probPatch, ite_eq_right this]
    have h2 : ∀ i ∉ T, w' i = z i := by
      intro i hi
      simp only [hT, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
        Finset.mem_union] at hi
      by_cases hiY : i ∈ Y
      · have : i ∉ B \ Y := by simp [hiY]
        simp [hw', hw, probPatch, this, hiY]
      · by_cases hiB : i ∈ B
        · simp [hw', probPatch, hiB, hiY]
        · have hiU : i ∈ U := hi.resolve_left hiB
          simp [hw', hw, probPatch, hiB, hiU]
    have h3 := GapDirectInfluence.proof X v C c h.C_pos h.c_pos h.inc B T Y
      (Finset.disjoint_left.mpr fun i hi hiT => by
        rw [hT, Finset.mem_sdiff, Finset.mem_union] at hiT
        exact hiT.2 (Or.inl hi)) hYB w' z h2
    have hp : ∀ a : v.Array, 0 < v.conditionalDensity Y E a := fun a =>
      div_pos (mass_pos h _ a) (mass_pos h _ a)
    rw [← hE, Real.log_div (hp _).ne' (hp _).ne', log_conditionalDensity h,
      log_conditionalDensity h, ← h1] at h3
    exact h3
  -- tower identities for the two masses of `lcd Y U`
  have hnum : v.mass (Y ∪ U) z =
      ∫ x, v.mass (Y ∪ E) (probPatch (Y ∪ U) z x) ∂baseArray v :=
    (integral_mass_patch h (Finset.union_subset_union_right hUE) z).symm
  have hden : v.mass U z = ∫ x, v.mass E (probPatch (Y ∪ U) z x) ∂baseArray v := by
    rw [← integral_mass_patch h hUE z]
    refine integral_congr_ae (ae_of_all _ fun x => mass_congr E fun i hi => ?_)
    have : i ∉ Y := fun hiY => Finset.disjoint_left.mp hYE hiY hi
    simp [probPatch, this]
  have hint : ∀ S : v.Sites,
      Integrable (fun x => v.mass S (probPatch (Y ∪ U) z x)) (baseArray v) := by
    intro S
    refine integrable_of_abs_le (M := Real.exp
      (C * (Finset.univ : v.Sites).card - v.energy z))
      ((measurable_mass h S).comp (Prescribed.measurable_patch_right _ z)) fun x => ?_
    rw [abs_of_pos (mass_pos h _ _)]
    refine (integral_mono (integrable_fibre h S _) (integrable_const
      (Real.exp (C * (Finset.univ : v.Sites).card - v.energy z))) fun y => ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    rw [Real.exp_le_exp]
    have h1 := GapDirectInfluence.abs_piecewise_sub_le v.energy C h.inc.1 Finset.univ
      (probPatch S (probPatch (Y ∪ U) z x) y) z
    rw [Finset.piecewise_univ, abs_le] at h1
    linarith [h1.1]
  have hlow : Real.exp (L - I) * v.mass U z ≤ v.mass (Y ∪ U) z := by
    rw [hnum, hden, ← integral_const_mul]
    refine integral_mono ((hint E).const_mul _) (hint _) fun x => ?_
    simp only
    rw [← exp_lm h E, ← exp_lm h (Y ∪ E), ← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (hpt x)).1]
  have hhigh : v.mass (Y ∪ U) z ≤ Real.exp (L + I) * v.mass U z := by
    rw [hnum, hden, ← integral_const_mul]
    refine integral_mono (hint _) ((hint E).const_mul _) fun x => ?_
    simp only
    rw [← exp_lm h E, ← exp_lm h (Y ∪ E), ← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (hpt x)).2]
  rw [← exp_lm h U, ← exp_lm h (Y ∪ U), ← Real.exp_add, Real.exp_le_exp] at hlow hhigh
  unfold lcd
  unfold lcd at hL
  rw [abs_le]
  constructor <;> linarith

end SigmaModel.GapRingEntropyStep
