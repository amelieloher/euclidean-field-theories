module

public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Proofs.Cal.TiltProjection.Markov
public import SigmaModel.Proofs.Cal.TestsLocal.Basic
public import SigmaModel.Proofs.Tilt.MomentTransport.MomentBounds

/-! Polynomial moments of the actual profile laws, P2:L4992,L5294–5298,L5424. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.TiltMomentTransport

open Compact Stiff Cal Tilt

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

/-- The reference run is the mixture of the terminal restarts with its own terminal law. -/
theorem reference_eq_terminal_restart (hE : E.Valid r) : E.T0 E.P = E.P := by
  let w := Fin.last s.J
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have := CalTiltProjection.isMarkov_givenV hE w
  have hm := CalTiltProjection.measurable_level (s := s) w
  have h := congrArg Measure.snd (hE.2.2.2.2.2.1.2.2.1 w)
  have hpair : Measurable (fun z : Run s true => (z.v w, z)) := hm.prodMk measurable_id
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd hpair] at h
  exact h.symm.trans Measure.map_id

/-- The site moment bound after restoring the fine run from the terminal marginal. -/
theorem restart_site_moment (hE : E.Valid r) (T : Measure (Run s true))
    [IsProbabilityMeasure T] (hT : T ≪ E.P) (i : Fin (s.J+1)) (y : s.LevelSite true i)
    {k : ℕ} (hk : k ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) (k : ℝ≥0) (fun z x => z.X hs i x) B) :
    Integrable (fun z => ‖z.X hs i y‖ ^ k) (E.T0 T) ∧
      (∫ z, ‖z.X hs i y‖ ^ k ∂E.T0 T) ≤ B ^ k := by
  let w := Fin.last s.J
  have hv := CalTiltProjection.measurable_level (s := s) w
  have : IsProbabilityMeasure (T.map (Run.v w)) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have hsupp : ∀ᵐ V ∂T.map (Run.v w), V ∈ levelSupport D r.t true w :=
    (hT.map hv) (hE.2.2.2.2.2.2.2.2.1 w)
  refine nonneg_moment_comp ((CalTestsLocal.measurable_X (hs := hs) i y).norm.pow_const k)
    (fun _ => by positivity) (pow_nonneg hB _) ?_
  filter_upwards [hsupp] with V hV
  obtain ⟨hLp, hLpB⟩ := hbound V hV y
  exact moment_of_lpNorm hk (by simpa only [ENNReal.coe_natCast] using hLp)
    (by simpa only [euclidLp, toReal_eLpNorm, ENNReal.coe_natCast] using hLpB)

/-- Passing from site moments to moments on the Euclidean profile carrier. -/
theorem profile_moment {Q : Measure (Run s true)} {j : ℕ} (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (hA : A.Nonempty) (x : s.LevelSite true (Fin.last s.J))
    (k : ℕ) {B : ℝ}
    (hb : ∀ y, Integrable (fun z : Run s true => ‖z.X hs (levelAt s j hj) y‖ ^ k) Q ∧
      (∫ z, ‖z.X hs (levelAt s j hj) y‖ ^ k ∂Q) ≤ B) :
    Integrable (fun v => ‖v‖ ^ k) (Q.map (runProfile hs j hj A x)) ∧
      (∫ v, ‖v‖ ^ k ∂Q.map (runProfile hs j hj A x)) ≤
        ((Fintype.card (A × Fin s.n) : ℝ) + 1)^k * (Fintype.card (A × Fin s.n) * B) := by
  have : Nonempty A := hA.to_subtype
  have : NeZero s.n := ⟨by have := hs.1; omega⟩
  have hm := measurable_runProfile hs j hj A x
  have hnorm : Continuous (fun v : EuclideanSpace ℝ (A × Fin s.n) => ‖v‖ ^ k) :=
    continuous_norm.pow k
  rw [integrable_map_measure hnorm.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hnorm.aestronglyMeasurable]
  apply euclidean_moment hm k
  intro a
  let y : s.LevelSite true (levelAt s j hj) := placed s.L j x a.1
  obtain ⟨hI, hB⟩ := hb y
  have hle (z : Run s true) : |runProfile hs j hj A x z a| ^ k ≤
      ‖z.X hs (levelAt s j hj) y‖ ^ k := by
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact PiLp.norm_apply_le (z.X hs (levelAt s j hj) y) a.2
  have hM : Measurable (fun z : Run s true => |runProfile hs j hj A x z a| ^ k) :=
    by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        ((PiLp.continuous_apply 2 _ a).measurable.comp hm).norm.pow_const k
  have hI' := hI.mono' hM.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact hle z)
  exact ⟨hI', (integral_mono hI' hI hle).trans hB⟩

end SigmaModel.TiltMomentTransport
