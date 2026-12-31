module

public import SigmaModel.Proofs.Cal.ScalarLong.Test
public import SigmaModel.Proofs.Cal.ScalarLong.Tools
public import SigmaModel.Statements.Cal.Support

/-!
# The reverse run restarted at an intermediate level
For `CalScalarLong`, P2:L5043–5046. The law of the field at the level `w0` of a supported reverse
run is supported, every quantity of the levels up to `w0` has the same law under the run
restarted from it, and its bonds are controlled by those of the first start.
-/

public section

namespace SigmaModel.CalScalarLong

open MeasureTheory hiding average
open ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}

theorem restart_isProbability {E : Reference D true} (hE : E.Valid r) (w : Fin (s.J+1))
    (ν : Measure (Level s true w)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (E.restart w ν) := by
  have _ := isMarkov_givenV hE w
  unfold Reference.restart
  infer_instance

/-- The law of the field at a finer level of a supported reverse run is supported. -/
theorem supported_restart_map {E : Reference D true} (hE : E.Valid r) (w0 w : Fin (s.J+1))
    (hw : w0 ≤ w) (ν : Measure (Level s true w))
    (hν : Supported ν (levelSupport D r.t true w)) :
    Supported ((E.restart w ν).map (Run.v w0)) (levelSupport D r.t true w0) := by
  have _ := hν.1
  have _ := restart_isProbability hE w ν
  have hS : MeasurableSet (levelSupport D r.t true w0) := by
    have _ := s.levelNeZero hs true w0
    exact isClosed_closure.measurableSet
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_level w0).aemeasurable).2
    inferInstance, ?_⟩
  rw [Measure.map_apply (measurable_level w0) hS.compl]
  unfold Reference.restart
  rw [Measure.bind_apply (measurable_level w0 hS.compl) (Kernel.aemeasurable _)]
  have hae : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true w := hν.2
  refine (lintegral_congr_ae (hae.mono fun V hV => ?_)).trans lintegral_zero
  exact ((hE.2.2.2.2.2.1.2.2.2.1 w V hV).mono fun v hv => hv.2 w0 hw)

/-- Quantities of the levels up to `w0` see only the prefix of the run. -/
theorem euclidLp_prefix {G : Type*} [NormedAddCommGroup G] {w0 : Fin (s.J+1)}
    {μ μ' : Measure (Run s true)} (h : μ.map (Run.prefix w0) = μ'.map (Run.prefix w0))
    (F : Prefix s true w0 → G) (hF : StronglyMeasurable F) (p : ℝ≥0) :
    euclidLp μ p (fun v => F (Run.prefix w0 v)) =
      euclidLp μ' p (fun v => F (Run.prefix w0 v)) := by
  have hm : ∀ m : Measure (Run s true), eLpNorm (fun v => F (Run.prefix w0 v)) p m =
      eLpNorm F p (m.map (Run.prefix w0)) := fun m =>
    (eLpNorm_map_measure hF.aestronglyMeasurable (measurable_prefix w0).aemeasurable).symm
  unfold euclidLp
  rw [hm, hm, h]

theorem bondLp_prefix {w0 : Fin (s.J+1)} {μ μ' : Measure (Run s true)}
    (h : μ.map (Run.prefix w0) = μ'.map (Run.prefix w0)) (p : ℝ≥0) :
    bondLp true w0 hs μ p = bondLp true w0 hs μ' p := by
  unfold bondLp
  have _ := s.levelNeZero hs true w0
  refine iSup_congr fun e => ?_
  refine euclidLp_prefix h (fun q => chord (q.2 ⟨w0, le_rfl⟩) e) ?_ p
  have hm : Measurable (fun q : Prefix s true w0 => q.2 ⟨w0, le_rfl⟩) :=
    (measurable_pi_apply _).comp measurable_snd
  refine (Measurable.norm ?_).stronglyMeasurable
  exact ((measurable_spin w0 e.1).comp hm).sub ((measurable_spin w0 e.tip).comp hm)

/-- The defect at the level `j` has the same norm under two runs with the same prefix at a level
`w0` above the step. -/
theorem euclidLp_meanDefect_prefix {w0 : Fin (s.J+1)} {μ μ' : Measure (Run s true)}
    (h : μ.map (Run.prefix w0) = μ'.map (Run.prefix w0)) (z : Fin s.J → ℝ) (i : Fin s.J)
    (hi : i.succ ≤ w0) (j : Fin (s.J+1)) (y : s.LevelSite true j) (p : ℝ≥0) :
    euclidLp μ p (fun v => meanDefect hs z i j v y) =
      euclidLp μ' p (fun v => meanDefect hs z i j v y) := by
  have hc : i.castSucc ≤ w0 := (Fin.castSucc_lt_succ (i := i)).le.trans hi
  have hm : ∀ (k : Fin (s.J+1)) (hk : k ≤ w0), Measurable (fun q : Prefix s true w0 =>
      average s hs true k j (fun x => (q.2 ⟨k, hk⟩ x : Amb s.n)) y) := fun k hk =>
    (measurable_average_spin k j y).comp ((measurable_pi_apply _).comp measurable_snd)
  exact euclidLp_prefix h (fun q =>
    average s hs true i.castSucc j (fun x => (q.2 ⟨i.castSucc, hc⟩ x : Amb s.n)) y -
      z i • average s hs true i.succ j (fun x => (q.2 ⟨i.succ, hi⟩ x : Amb s.n)) y)
    ((hm _ hc).sub ((hm _ hi).const_smul (z i))).stronglyMeasurable p

/-- The support statement gives that the reverse steps of the run keep the support. -/
theorem stepSupport_of (support : CalReverseStepSupport.Stmt) (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
      ∀ E : Reference D true, E.Valid r → StepSupport E r := by
  obtain ⟨H₀, hH₀, h⟩ := support r hr
  refine ⟨H₀, hH₀, fun s hs D hH E hE k V hV => ?_⟩
  have h1 := ((h s hs D hH hE.1 true k).1 V hV).2
  have h2 := hE.2.2.2.2.1.2.1 k V hV
  exact (congrArg (fun m => m (levelSupport D r.t true k.castSucc)ᶜ) h2).trans h1

/-- The bonds of the level `w0` under the run started at `w`, from the bond recursion and the
bonds of the start, P2:L5046. -/
theorem bond_start {E : Reference D true} (hE : E.Valid r) (hCL : 0 < r.CL)
    {w0 w : Fin (s.J+1)} (hw : w0 ≤ w) (μ : Measure (Run s true)) (q : ℝ≥0) {C Cq : ℝ}
    (hCq : 0 ≤ Cq)
    (h1 : bondLp true w0 hs μ q ≤ C * spinNoise (D.b w0.val) +
      (1/2 : ℝ)^(w.val - w0.val) * bondLp true w hs μ q)
    (h2 : bondLp true w hs μ q ≤ Cq * spinNoise (D.b w.val)) :
    bondLp true w0 hs μ q ≤ (C + r.CL * Cq) * spinNoise (D.b w0.val) := by
  have h3 := mul_le_mul_of_nonneg_left h2
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (w.val - w0.val))
  rw [mul_left_comm] at h3
  have h4 := mul_le_mul_of_nonneg_left (bond_scale hE hCL hw) hCq
  refine h1.trans ((add_le_add le_rfl (h3.trans h4)).trans_eq ?_)
  ring

end SigmaModel.CalScalarLong
