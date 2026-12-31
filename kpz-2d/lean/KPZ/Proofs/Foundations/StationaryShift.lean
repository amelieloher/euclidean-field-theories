module

public import KPZ.Statements.Foundations.StationaryShift
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Foundations.StationaryShift.FiniteStart
import KPZ.Proofs.Foundations.StationaryShift.NoiseLimit
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Stationary joint law under space-time translation

The finite-start comparison implements the translation of the solution and its
driving noise in Steps 1 and 4 of the proof of Theorem 11.1. Sending the start to the remote past
includes all noise tests in the joint law.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open StationaryShift

public theorem stationaryShift : StationaryShift.Stmt := by
  intro η Ω _ P _ l ξ hξ d v hd hv hdl hlt μ hμ H hH hLaw a b k m t u r x hr
  classical
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let ζ := mapNoise (l' := l) (spaceTimeShift l (-a) (fun _ => -b)) 1 ξ
  have hζ := shifted_regular hl hξ (-a) (-b)
  let B := (Fin k → Height) × (Fin m → ℝ)
  let X (ω : Ω) : B :=
    ((fun i => (center l (H (t i + a) ω)).comp ⟨fun y => y + b, by fun_prop⟩),
      fun j => smoothedHeight (r j) (H (u j + a) ω) (x j + b) -
        smoothedHeight 1 (H a ω) b)
  let Y (ω : Ω) : B :=
    ((fun i => center l (H (t i) ω)),
      fun j => smoothedHeight (r j) (H (u j) ω) (x j) -
        smoothedHeight 1 (H 0 ω) 0)
  have hc := StationaryProof.measurable_center hl hlt
  have hs (r' s : ℝ) (z : Plane) :
      Measurable (fun ω => smoothedHeight r' (H s ω) z) :=
    maximiserMeasurable.1.comp (show Measurable (fun ω => ((r', H s ω), z)) from
      (measurable_const.prodMk (hH.measurable s)).prodMk measurable_const)
  have htrans : Measurable (fun h : Height => h.comp ⟨fun y => y + b, by fun_prop⟩) :=
    (ContinuousMap.continuous_precomp _).measurable
  have hX : Measurable X :=
    (measurable_pi_iff.2 fun i => htrans.comp (hc.comp (hH.measurable (t i + a)))).prodMk
      (measurable_pi_iff.2 fun j => (hs _ _ _).sub (hs _ _ _))
  have hY : Measurable Y :=
    (measurable_pi_iff.2 fun i => hc.comp (hH.measurable (t i))).prodMk
      (measurable_pi_iff.2 fun j => (hs _ _ _).sub (hs _ _ _))
  let I := Option (Fin k ⊕ Fin m)
  let e := Fintype.equivFin I
  let T (i : Fin (Fintype.card I)) : ℝ := (e.symm i).elim 0 (Sum.elim t u)
  have ht : ∀ᶠ n : ℕ in atTop, ∀ i, -(n : ℝ) < T i :=
    eventually_all.2 fun i => (cutoff_tendsto.eventually (eventually_le_atBot (T i - 1))).mono
      fun _ h => lt_of_le_of_lt h (sub_lt_self _ zero_lt_one)
  have h := full_joint_of_truncated hζ.toIsWhiteNoise hξ.toIsWhiteNoise hX hY ?_
  · let reassoc : B × (NoiseSpace l → ℝ) ≃ᵐ
        (Fin k → Height) × (Fin m → ℝ) × (NoiseSpace l → ℝ) := MeasurableEquiv.prodAssoc
    have hm (W : Ω → B) (hW : Measurable W) (χ : NoiseSpace l → Ω → ℝ)
        (hχ : IsWhiteNoise l χ P) :
        Measurable (fun ω => (W ω, fun f : NoiseSpace l => χ f ω)) :=
      hW.prodMk (measurable_pi_iff.2 fun _ => hχ.measurable_uncurry.of_uncurry_left)
    have he := congrArg (Measure.map reassoc) h
    rw [Measure.map_map reassoc.measurable (hm X hX ζ hζ.toIsWhiteNoise),
      Measure.map_map reassoc.measurable (hm Y hY ξ hξ.toIsWhiteNoise)] at he
    exact he
  · filter_upwards [ht] with n hn
    have he := truncated_joint hd hv hdl hlt hξ hμ hH hLaw a b (-(n : ℝ)) T hn
      (fun i => e (some (Sum.inl i))) (fun j => e (some (Sum.inr j))) (e none) r x hr
    simpa only [T, Equiv.symm_apply_apply, Option.elim_some, Option.elim_none, Sum.elim_inl,
      Sum.elim_inr, zero_add, X, Y, ζ] using he

end KPZ.Foundations
