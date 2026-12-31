module

public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Proofs.Cal.ScalarLong.Markov
public import SigmaModel.Proofs.Cal.ScalarRelative.Support

/-!
# Facts on restarted runs for `CalScalarMoments` and `CalTailFinish`, P2:L4825, L5109–5111

The reverse steps keep the closed supports, so a supported run restarted at a finer level from the
law of its field there has the same fields up to that level. Also the measurability and the trivial
bound of the microscopic average.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalScalarMoments

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Reference D true}

/-- The reverse steps of a valid reference keep the closed supports. -/
theorem stepSupport (hE : E.Valid r) : CalScalarLong.StepSupport E r := fun i V hV =>
  ae_iff.mp (CalScalarRelative.downKernel_support hE i V hV)

theorem isProbability_restart (hE : E.Valid r) (w : Fin (s.J+1))
    (ν : Measure (Level s true w)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (E.restart w ν) := by
  have := CalScalarLong.isMarkov_givenV hE w
  unfold Reference.restart
  infer_instance

/-- Every level of a supported restart is supported. -/
theorem supported_level (hE : E.Valid r) (w0 w : Fin (s.J+1)) (hw : w0 ≤ w)
    (ν : Measure (Level s true w)) (hν : Cal.Supported ν (levelSupport D r.t true w)) :
    Cal.Supported ((E.restart w ν).map (Run.v w0)) (levelSupport D r.t true w0) := by
  have := hν.1
  have := isProbability_restart hE w ν
  have hm := CalScalarLong.measurable_level (s := s) w0
  have hS : MeasurableSet (levelSupport D r.t true w0) := isClosed_closure.measurableSet
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance, ?_⟩
  rw [Measure.map_apply hm hS.compl]
  change E.restart w ν {z : Run s true | ¬ z.v w0 ∈ levelSupport D r.t true w0} = 0
  rw [← ae_iff]
  refine Measure.ae_comp_of_ae_ae (hm hS) ?_
  refine (ae_iff.mpr hν.2 : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true w).mono fun V hV => ?_
  exact (hE.2.2.2.2.2.1.2.2.2.1 w V hV).mono fun z hz => hz.2 w0 hw

/-- A norm of a function of the fields up to `w0` is read on the run restarted at `w0`. -/
theorem eLpNorm_restart (hE : E.Valid r) (w0 w : Fin (s.J+1)) (hw : w0 ≤ w)
    (ν : Measure (Level s true w)) (hν : Cal.Supported ν (levelSupport D r.t true w))
    {F : Type*} [NormedAddCommGroup F] (f : Prefix s true w0 → F) (hf : StronglyMeasurable f)
    (p : ℝ≥0∞) :
    eLpNorm (fun z => f (Run.prefix w0 z)) p (E.restart w ν) =
      eLpNorm (fun z => f (Run.prefix w0 z)) p
        (E.restart w0 ((E.restart w ν).map (Run.v w0))) := by
  have hm := CalScalarLong.measurable_prefix (s := s) w0
  have h := CalScalarLong.restart_prefix hE (stepSupport hE) w0 w hw ν hν.2
  have h1 : eLpNorm f p ((E.restart w ν).map (Run.prefix w0)) =
      eLpNorm (fun z => f (Run.prefix w0 z)) p (E.restart w ν) :=
    eLpNorm_map_measure hf.aestronglyMeasurable hm.aemeasurable
  have h2 : eLpNorm f p ((E.restart w0 ((E.restart w ν).map (Run.v w0))).map (Run.prefix w0)) =
      eLpNorm (fun z => f (Run.prefix w0 z)) p
        (E.restart w0 ((E.restart w ν).map (Run.v w0))) :=
    eLpNorm_map_measure hf.aestronglyMeasurable hm.aemeasurable
  rw [← h1, ← h2, ← h]

theorem beta_pos (hs : s.Valid) : 0 < s.β := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := hs
  linarith

theorem continuous_average (i j : Fin (s.J+1)) (y : s.LevelSite true j) :
    Continuous fun f : s.LevelSite true i → Amb s.n => Cal.average s hs true i j f y := by
  unfold Cal.average
  dsimp only
  fun_prop

/-- The microscopic average of a level, as a function of the microscopic field. -/
theorem continuous_micro (j : Fin (s.J+1)) (y : s.LevelSite true j) :
    Continuous fun q : Level s true 0 =>
      s.β ^ spinNu s.n 1 • Cal.average s hs true 0 j (fun x => (q x : Amb s.n)) y := by
  have h : Continuous fun (q : Level s true 0) (x : s.LevelSite true 0) => (q x : Amb s.n) := by
    unfold Level
    fun_prop
  exact ((continuous_average (hs := hs) 0 j y).comp h).const_smul (s.β ^ spinNu s.n 1)

theorem measurable_X (j : Fin (s.J+1)) (y : s.LevelSite true j) :
    Measurable fun z : Run s true => z.X hs j y :=
  (continuous_micro (hs := hs) j y).measurable.comp measurable_fst.fst

theorem norm_X_le (z : Run s true) (j : Fin (s.J+1)) (y : s.LevelSite true j) :
    ‖z.X hs j y‖ ≤ s.β ^ spinNu s.n 1 := by
  have hβ := Real.rpow_nonneg (beta_pos hs).le (spinNu s.n 1)
  unfold Run.X
  rw [norm_smul, Real.norm_of_nonneg hβ]
  exact mul_le_of_le_one_right hβ
    (CalScalarLong.norm_average_le 0 j _ y zero_le_one fun x => (norm_eq_of_mem_sphere _).le)

end SigmaModel.CalScalarMoments
