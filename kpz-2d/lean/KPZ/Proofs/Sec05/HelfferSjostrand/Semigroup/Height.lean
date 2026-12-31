module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Periodic
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Compact-open convergence of periodic heights

The law of the height in (2.2) is given on the compact-open space. On the periodic locus
this topology agrees with the supremum topology used to take the derivative in (2.4).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KPZ.Foundations.SemigroupDerivative

variable {l : ℝ≥0∞}

/-- The full-plane representative embeds the supremum-norm space as a closed subspace. -/
public theorem closedEmbedding_height (hl : 0 < l) (hlt : l < ⊤) :
    IsClosedEmbedding (fun g : PeriodicHeight l => g.1.toContinuousMap) := by
  let F := fun g : PeriodicHeight l => g.1.toContinuousMap
  have ht {ι : Type} {u : Filter ι} {g : ι → PeriodicHeight l} {a : PeriodicHeight l} :
      Tendsto (F ∘ g) u (𝓝 (F a)) ↔ Tendsto g u (𝓝 a) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    have e : IsEmbedding (fun z : PeriodicHeight l => z.1) := IsEmbedding.subtypeVal
    rw [e.tendsto_nhds_iff (f := g) (y := a)]
    rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
    constructor
    · intro h S hS
      filter_upwards [h _ (isCompact_closedBall (0 : Plane) l.toReal) S hS] with i hi x
      have hg := Tools.apply_torusRep (h := F (g i)) (g i).isPeriodic x
      have ha := Tools.apply_torusRep (h := F a) a.isPeriodic x
      have hix := hi (torusRep l x)
        (mem_closedBall_zero_iff.mpr (Tools.norm_torusRep_le hl hlt x))
      change ((F a) (torusRep l x), (F (g i)) (torusRep l x)) ∈ S at hix
      rwa [hg, ha] at hix
    · intro h K _ S hS
      exact (h S hS).mono fun _ hi x _ => hi x
  have he : IsEmbedding F := by
    refine ⟨isInducing_iff_nhds.mpr fun a => eq_of_forall_le_iff fun u => ?_, ?_⟩
    · rw [← tendsto_id', ← tendsto_iff_comap]
      exact (ht (g := id)).symm
    · intro a b hab
      exact PeriodicHeight.ext fun x => DFunLike.congr_fun hab x
  have hr : range F = {h : Height | IsPeriodic l h} := by
    ext h
    constructor
    · rintro ⟨g, rfl⟩
      exact g.isPeriodic
    · intro hh
      exact ⟨toPeriodic l h, PeriodicHeight.toContinuousMap_toPeriodic hl hlt hh⟩
  refine ⟨he, ?_⟩
  rw [hr, show {h : Height | IsPeriodic l h} =
      ⋂ z ∈ lattice l, ⋂ x, {h : Height | h (x + z) = h x} by
    ext h
    simp [IsPeriodic]]
  exact isClosed_biInter fun z _ => isClosed_iInter fun x =>
    isClosed_eq (continuous_eval_const _) (continuous_eval_const _)

/-- Compact-open convergence of eventually periodic heights to a periodic height implies
convergence in the supremum norm. -/
public theorem tendsto_toPeriodic (hl : 0 < l) (hlt : l < ⊤)
    {ι : Type*} {u : Filter ι} {f : ι → Height} {h : Height}
    (hf : Tendsto f u (𝓝 h)) (hp : ∀ᶠ i in u, IsPeriodic l (f i)) (hh : IsPeriodic l h) :
    Tendsto (fun i => toPeriodic l (f i)) u (𝓝 (toPeriodic l h)) := by
  apply (closedEmbedding_height hl hlt).isEmbedding.tendsto_nhds_iff.mpr
  rw [PeriodicHeight.toContinuousMap_toPeriodic hl hlt hh]
  exact hf.congr' (hp.mono fun _ hi => (PeriodicHeight.toContinuousMap_toPeriodic hl hlt hi).symm)

public scoped instance : MeasurableSpace (PeriodicHeight l) := borel _
public scoped instance : BorelSpace (PeriodicHeight l) := ⟨rfl⟩

/-- Conversion is measurable on the compact-open space, including its zero extension. -/
public theorem measurable_toPeriodic (hl : 0 < l) (hlt : l < ⊤) :
    Measurable (fun h : Height => toPeriodic l h) := by
  classical
  let F := fun g : PeriodicHeight l => g.1.toContinuousMap
  let e := (closedEmbedding_height hl hlt).measurableEmbedding
  have he : Measurable (Function.extend F id (fun _ => (0 : PeriodicHeight l))) :=
    e.measurable_extend measurable_id measurable_const
  convert he using 1
  funext h
  by_cases hp : h ∈ range F
  · obtain ⟨g, rfl⟩ := hp
    rw [e.injective.extend_apply]
    exact PeriodicHeight.toPeriodic_coe g
  · rw [Function.extend_apply' _ _ _ hp]
    have hn : ¬∃ g : PeriodicHeight l, ⇑g.1 = ⇑h := by
      rintro ⟨g, hg⟩
      exact hp ⟨g, ContinuousMap.ext (congrFun hg)⟩
    exact dite_eq_right hn

end KPZ.Foundations.SemigroupDerivative
