module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Lifting a marginal tilt, and projecting a product on disjoint blocks
For TiltTerminalRestore, P2:L5207–5216 and L5763: every tilt of a marginal lifts to the joint
experiment at exactly its entropy, and the restrictions of a product field to disjoint windows are
independent.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltTerminalRestore

/-- A tilt of the law of `f` lifts to a tilt of the underlying law with the same entropy. -/
theorem exists_lift_klDiv {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → X} (hf : Measurable f)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : μ ≪ P.map f) :
    ∃ T : Measure Ω, IsProbabilityMeasure T ∧ T.map f = μ ∧
      klDiv T P = klDiv μ (P.map f) := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  set g : X → ℝ≥0∞ := μ.rnDeriv (P.map f) with hg_def
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  set T := P.withDensity (fun w => g (f w)) with hT_def
  have hmap : T.map f = μ := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hf hS, hT_def, withDensity_apply _ (hf hS),
      ← setLIntegral_map hS hg hf, ← withDensity_apply _ hS, hg_def,
      Measure.withDensity_rnDeriv_eq _ _ hμ]
  have hT : IsProbabilityMeasure T := by
    refine ⟨?_⟩
    have h := congrArg (fun m : Measure X => m Set.univ) hmap
    simpa only [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ] using h
  refine ⟨T, hT, hmap, ?_⟩
  have hac : T ≪ P := withDensity_absolutelyContinuous _ _
  have hd : T.rnDeriv P =ᵐ[P] fun w => g (f w) := Measure.rnDeriv_withDensity P (hg.comp hf)
  rw [klDiv_eq_lintegral_klFun_of_ac hac, klDiv_eq_lintegral_klFun_of_ac hμ,
    lintegral_map (by fun_prop) hf]
  refine lintegral_congr_ae ?_
  filter_upwards [hd] with w hw
  rw [hw]

/-- The restrictions of a product field to pairwise disjoint blocks are independent. -/
theorem map_pi_blocks {I J : Type*} [Fintype I] [Fintype J] {V : Type*} [MeasurableSpace V]
    (ν : I → Measure V) [∀ i, IsProbabilityMeasure (ν i)] (B : J → Finset I)
    (hB : ∀ a b, a ≠ b → Disjoint (B a) (B b)) :
    (Measure.pi ν).map (fun ω (j : J) (y : B j) => ω y.1) =
      Measure.pi fun j => Measure.pi fun y : B j => ν y.1 := by
  classical
  let e : (Σ j, B j) → I := fun p => p.2.1
  have he : Function.Injective e := by
    rintro ⟨a, x⟩ ⟨b, y⟩ hxy
    change x.1 = y.1 at hxy
    have hab : a = b := by
      by_contra hab
      exact Finset.disjoint_left.mp (hB a b hab) x.2 (hxy ▸ y.2)
    subst hab
    rw [Subtype.ext hxy]
  have hr : Measurable (fun (ω : I → V) (p : Σ j, B j) => ω (e p)) :=
    Measurable.of_eval fun p => measurable_pi_apply (e p)
  have h1 : (Measure.pi ν).map (fun ω p => ω (e p)) = Measure.pi fun p => ν (e p) := by
    have hind := (iIndepFun_pi (μ := ν) (X := fun _ => id) fun _ => aemeasurable_id).precomp he
    have hmap := hind.map_fun_eq_pi_map fun p => (measurable_pi_apply (e p)).aemeasurable
    exact hmap.trans (congrArg Measure.pi
      (funext fun p => (measurePreserving_eval ν (e p)).map_eq))
  have h2 := Measure.infinitePi_map_piCurry (X := fun (j : J) (_ : B j) => V)
    (fun j (y : B j) => ν y.1)
  simp only [Measure.infinitePi_eq_pi] at h2
  rw [← h2]
  change _ = (Measure.pi fun p => ν (e p)).map _
  rw [← h1, Measure.map_map (MeasurableEquiv.measurable _) hr]
  rfl

end SigmaModel.TiltTerminalRestore
