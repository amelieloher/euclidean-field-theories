module

public import SigmaModel.Statements.Cal.Failures
public import SigmaModel.Proofs.Cal.ForwardStage.ProductSeeds

/-!
# Sitewise independent seeds for a marked stage, P2:L4635–4646
A site carries independent seeds for noise, vertex draws, and the possible labels.
A label reads its priority and attempt stream at its centre.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.CalForwardStage

noncomputable section

variable {X Y J : Type} [Fintype J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

abbrev SiteUniforms (R : ℕ) := Site R R → unitInterval

abbrev LabelSeed (j : J) :=
  unitInterval × (ℕ → unitInterval × (ℕ → (d.rules j).Mark × unitInterval))

def SeedCoordinate : Option (Option J) → Type
  | none => unitInterval
  | some none => unitInterval
  | some (some j) => LabelSeed d j

instance (j : Option (Option J)) : MeasurableSpace (SeedCoordinate d j) := by
  rcases j with (_ | _ | j) <;> unfold SeedCoordinate <;> infer_instance

def coordinateLaw : (j : Option (Option J)) → Measure (SeedCoordinate d j)
  | none => (volume : Measure unitInterval)
  | some none => (volume : Measure unitInterval)
  | some (some j) => (volume : Measure unitInterval).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval).prod
        (Measure.infinitePi fun _ : ℕ => (d.rules j).reference.prod volume))

variable [Fintype X] [Fintype Y] [LinearOrder J] {C c₀ cPath : ℝ} {P : ℕ}

theorem coordinate_probability (h : RuleProperties d C P c₀ cPath) (j : Option (Option J)) :
    IsProbabilityMeasure (coordinateLaw d j) := by
  rcases j with (_ | _ | j)
  · exact (inferInstance : IsProbabilityMeasure (volume : Measure unitInterval))
  · exact (inferInstance : IsProbabilityMeasure (volume : Measure unitInterval))
  · let := (h.normalized j).1
    change IsProbabilityMeasure ((volume : Measure unitInterval).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval).prod
        (Measure.infinitePi fun _ : ℕ => (d.rules j).reference.prod volume)))
    infer_instance

abbrev SiteSeed := ∀ j, SeedCoordinate d j

def siteSeedLaw : Measure (SiteSeed d) := Measure.pi (coordinateLaw d)

abbrev noiseUniforms (u : Site R R → SiteSeed d) : SiteUniforms R := fun y => u y (some none)

abbrev extraUniforms (u : Site R R → SiteSeed d) : SiteUniforms R := fun y => u y none

abbrev markUniforms (u : Site R R → SiteSeed d) : Cal.Seeds d :=
  fun j => u (d.rules j).centre (some (some j))

def siteUniformLaw (R : ℕ) [NeZero R] : Measure (SiteUniforms R) :=
  Measure.pi fun _ => (volume : Measure unitInterval)

instance : IsProbabilityMeasure (siteUniformLaw R) := by unfold siteUniformLaw; infer_instance

def seedRead (u : Site R R → SiteSeed d) : (Cal.Seeds d × SiteUniforms R) × SiteUniforms R :=
  ((markUniforms d u, noiseUniforms d u), extraUniforms d u)

omit [NeZero R] [Fintype J] [Fintype X] [Fintype Y] [LinearOrder J] in
theorem measurable_seedRead : Measurable (seedRead d) := by
  unfold seedRead
  apply Measurable.prodMk
  · apply Measurable.prodMk
    · exact Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
    · exact Measurable.of_eval fun y => (measurable_pi_apply _).comp (measurable_pi_apply _)
  · exact Measurable.of_eval fun y => (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem seedLaw_probability (h : RuleProperties d C P c₀ cPath) :
    IsProbabilityMeasure (Cal.seedLaw d) := by
  have : ∀ j, IsProbabilityMeasure (coordinateLaw d j) := coordinate_probability d h
  change IsProbabilityMeasure (Measure.pi fun j => coordinateLaw d (some (some j)))
  infer_instance

theorem map_siteSeeds (h : RuleProperties d C P c₀ cPath) :
    (Measure.pi fun _ : Site R R => siteSeedLaw d).map (seedRead d) =
      ((Cal.seedLaw d).prod (siteUniformLaw R)).prod (siteUniformLaw R) := by
  let I := Option (Option J)
  let S := Site R R
  have : ∀ j, IsProbabilityMeasure (coordinateLaw d j) := coordinate_probability d h
  let X' : I → Type := fun i => S → SeedCoordinate d i
  let Y' : I → Type
    | none => SiteUniforms R
    | some none => SiteUniforms R
    | some (some j) => LabelSeed d j
  let (j : I) : MeasurableSpace (Y' j) := by
    rcases j with (_ | _ | j) <;> unfold Y' <;> infer_instance
  let f : ∀ j : I, X' j → Y' j
    | none => id
    | some none => id
    | some (some j) => fun v => v (d.rules j).centre
  let ν : ∀ j : I, Measure (Y' j)
    | none => siteUniformLaw R
    | some none => siteUniformLaw R
    | some (some j) => coordinateLaw d (some (some j))
  have hf (j : I) : Measurable (f j) := by
    rcases j with (_ | _ | j)
    · exact measurable_id
    · exact measurable_id
    · exact measurable_pi_apply _
  have hν (j : I) : (Measure.pi fun _ : S => coordinateLaw d j).map (f j) = ν j := by
    rcases j with (_ | _ | j)
    · exact Measure.map_id
    · exact Measure.map_id
    · exact (measurePreserving_eval (fun _ : S => coordinateLaw d (some (some j))) _).map_eq
  have (j : I) : IsProbabilityMeasure (ν j) := by
    rcases j with (_ | _ | j)
    · exact inferInstanceAs (IsProbabilityMeasure (siteUniformLaw R))
    · exact inferInstanceAs (IsProbabilityMeasure (siteUniformLaw R))
    · exact inferInstanceAs (IsProbabilityMeasure (coordinateLaw d (some (some j))))
  have (j : I) : SigmaFinite ((Measure.pi fun _ : S => coordinateLaw d j).map (f j)) := by
    rw [hν j]
    infer_instance
  let tr : (S → SiteSeed d) → (∀ j : I, X' j) := fun z j i => z i j
  let col : (∀ j : I, X' j) → (∀ j : I, Y' j) := fun z j => f j (z j)
  let split : (∀ j : I, Y' j) → (Cal.Seeds d × SiteUniforms R) × SiteUniforms R :=
    fun z => ((fun j => z (some (some j)), z (some none)), z none)
  have htr : Measurable tr := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hcol : Measurable col :=
    Measurable.of_eval fun j => (hf j).comp (measurable_pi_apply j)
  have hsplit : Measurable split :=
    ((Measurable.of_eval fun j => measurable_pi_apply (some (some j))).prodMk
      (measurable_pi_apply (some none))).prodMk (measurable_pi_apply none)
  have htranspose := map_pi_transpose (I := S) (fun j (_ : S) => coordinateLaw d j)
  have hcols : (Measure.pi fun j : I => Measure.pi fun _ : S => coordinateLaw d j).map col =
      Measure.pi ν := by
    rw [Measure.pi_map_pi (f := f) (fun j => (hf j).aemeasurable)]
    exact congrArg Measure.pi (funext hν)
  have hsplitlaw : (Measure.pi ν).map split =
      ((Cal.seedLaw d).prod (siteUniformLaw R)).prod (siteUniformLaw R) := by
    let e := MeasurableEquiv.piOptionEquivProd Y'
    let e' := MeasurableEquiv.piOptionEquivProd (fun j => Y' (some j))
    change (Measure.pi ν).map (Prod.map e' id ∘ e) = _
    have he' : Measurable (Prod.map e' (id : Y' none → Y' none)) :=
      (e'.measurable.comp measurable_fst).prodMk measurable_snd
    rw [← Measure.map_map he' e.measurable]
    rw [show (Measure.pi ν).map e = _ from map_pi_option ν]
    rw [← Measure.map_prod_map _ _ e'.measurable measurable_id, Measure.map_id]
    rw [show (Measure.pi fun j => ν (some j)).map e' = _ from map_pi_option (fun j => ν (some j))]
    rfl
  change (Measure.pi fun _ : S => siteSeedLaw d).map (split ∘ col ∘ tr) = _
  rw [← Measure.map_map hsplit (hcol.comp htr), ← Measure.map_map hcol htr,
    show (Measure.pi fun _ : S => siteSeedLaw d).map tr = _ from htranspose, hcols, hsplitlaw]

end
end SigmaModel.CalForwardStage


