module

public import SigmaModel.Proofs.Prob.Prescribed.Basic
public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Cal.ForwardCompose.Product
public import Mathlib.Probability.ProductMeasure

/-!
# Prescribed laws read on a block of coordinates

For TiltRectangleProduct (P2:L5314–5324, L5342–5351): currying a product indexed by blocks, and
the prescribed law with all other coordinates fixed, read on the free coordinates, as the
normalized density on the block alone.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- Currying a product indexed by a dependent sum gives the product of the block products. -/
theorem measurePreserving_pi_sigma_curry {I Y : Type*} [Fintype I] {κ : I → Type*}
    [∀ i, Fintype (κ i)] [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (a : (Σ i, κ i) → Y) (i : I) (x : κ i) => a ⟨i, x⟩)
      (Measure.pi fun _ => ν) (Measure.pi fun i => Measure.pi fun _ : κ i => ν) := by
  refine ⟨measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun x =>
    measurable_pi_apply _, ?_⟩
  have h := Measure.infinitePi_map_piCurry (X := fun (i : I) (_ : κ i) => Y) (fun _ _ => ν)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

/-- The prescribed law with exactly the coordinates outside `range ρ` fixed, read on the free
coordinates, is the normalized density on the free block. -/
theorem probPrescribedLaw_map_block {ι P Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype P]
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (w : (ι → Y) → ℝ≥0∞) (hw : Measurable w) (ρ : P → ι) (hρ : Function.Injective ρ)
    (s : Finset ι) (hs : ∀ i, i ∈ s ↔ ¬ ∃ p, ρ p = i) (y : ι → Y) :
    (probPrescribedLaw (fun _ : ι => ν) w s y).map (fun q p => q (ρ p)) =
      normalize ((Measure.pi fun _ : P => ν).withDensity
        (fun a => w (Function.extend ρ a y))) := by
  have hr := CalForwardCompose.measurePreserving_pi_comp_injective ν ρ hρ
  have hext : Measurable (fun a : P → Y => Function.extend ρ a y) := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : ∃ p, ρ p = i
    · obtain ⟨p, rfl⟩ := hi
      simp only [hρ.extend_apply]
      exact measurable_pi_apply p
    · simp only [Function.extend_apply' _ _ _ hi]
      exact measurable_const
  have hpatch (q : ι → Y) :
      probPatch s y q = Function.extend ρ (fun p => q (ρ p)) y := by
    funext i
    by_cases hi : ∃ p, ρ p = i
    · obtain ⟨p, rfl⟩ := hi
      have hp : ρ p ∉ s := fun h => (hs _).mp h ⟨p, rfl⟩
      simp [probPatch, hp, hρ.extend_apply]
    · have hp : i ∈ s := (hs i).mpr hi
      simp [probPatch, hp, Function.extend_apply' _ _ _ hi]
  have hcomp : (fun (q : ι → Y) (p : P) => q (ρ p)) ∘ probPatch s y =
      fun q p => q (ρ p) := by
    funext q p
    have hp : ρ p ∉ s := fun h => (hs _).mp h ⟨p, rfl⟩
    simp [probPatch, hp]
  have hdens : (fun q => w (probPatch s y q)) =
      (fun a => w (Function.extend ρ a y)) ∘ (fun (q : ι → Y) (p : P) => q (ρ p)) := by
    funext q
    exact congrArg w (hpatch q)
  rw [probPrescribedLaw, Measure.map_map hr.measurable (Prescribed.measurable_patch_right s y),
    hcomp, hdens, Bg.LawTower.normalize_map _ hr.measurable]
  exact congrArg normalize (Bg.LawTower.map_withDensity_comp hr
    (F := fun a => w (Function.extend ρ a y)) (hw.comp hext))

end SigmaModel
