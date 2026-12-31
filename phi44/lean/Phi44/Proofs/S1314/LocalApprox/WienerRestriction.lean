module

public import Phi44.Proofs.S1314.TorusRev.Wiener.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
Restricting the Wiener driver to the sites of a box preserves its standard
Wiener law. This makes the same-noise construction in paper line 4983 use a
box observable whose driver law is independent of the torus size.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.LocalApprox

open TorusRev.Wiener TorusRev.Wiener.LevyCiesielski

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Restrict a continuous Wiener path along an injective list of coordinates. -/
@[expose] public def restrictWiener (e : J ↪ ι) (w : WienerPath ι) : WienerPath J where
  toFun t := WithLp.toLp 2 (fun j => w t (e j))
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => (PiLp.continuous_apply 2 _ (e j)).comp w.continuous)

private theorem measurable_restrictWiener (e : J ↪ ι) : Measurable (restrictWiener e) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.2 fun j => measurable_eval_coord t (e j))

/-- The box driver obtained by restriction has the canonical law in the
dimension of the box. -/
public theorem map_restrictWiener (e : J ↪ ι) :
    (wienerMeasure ι).map (restrictWiener e) = wienerMeasure J := by
  let f : Idx J → Idx ι := fun i => (e i.1, i.2)
  have hf : Function.Injective f := by
    intro i j h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun z : Idx ι => z.2) h)
  let F (ω : Idx ι → ℝ) (i : Idx J) := ω (f i)
  have hFm : Measurable F := measurable_pi_iff.2 fun i => measurable_pi_apply (f i)
  have hmap : (levyMeasure ι).map F = levyMeasure J := by
    have hi := (iIndepFun_levyCoordinate ι).precomp hf
    exact (hi.hasLaw_infinitePi (fun i => hasLaw_levyCoordinate ι (f i)) hFm.aemeasurable).map_eq
  have hgood : ∀ᵐ ω ∂levyMeasure ι, F ω ∈ goodSet (levyCoordinate J) := by
    have h := ae_mem_goodSet (hasLaw_levyCoordinate J)
    rw [← hmap] at h
    exact (ae_map_iff (p := fun ω => ω ∈ goodSet (levyCoordinate J)) hFm.aemeasurable
      (measurableSet_goodSet (measurable_levyCoordinate J))).mp h
  have heq : restrictWiener e ∘ levyPath =ᵐ[levyMeasure ι] levyPath ∘ F := by
    filter_upwards [hgood, ae_mem_goodSet (hasLaw_levyCoordinate ι)] with ω hj hi
    apply ContinuousMap.ext
    intro t
    apply PiLp.ext
    intro j
    change levyCiesielski (levyCoordinate ι) t ω (e j) =
      levyCiesielski (levyCoordinate J) t (F ω) j
    unfold levyCiesielski
    apply tsum_congr
    intro m
    simp only [lcTerm, Set.indicator_of_mem hi, Set.indicator_of_mem hj]
    rfl
  rw [wienerMeasure, Measure.map_map (measurable_restrictWiener e) measurable_levyPath,
    Measure.map_congr heq, ← Measure.map_map measurable_levyPath hFm, hmap]
  rfl

end Phi44.Proofs.LocalApprox
