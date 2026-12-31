module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measurable selection from a closed graph with compact fibres

General selection lemma for ProbCompactCompletion and ProbMeasurableSampler
(P2:L4701, P2:L4567). Approximate a point of each fibre by a dense sequence,
using measurable closed projections, and take the limit.
-/

public section

open MeasureTheory Set Filter TopologicalSpace Metric Topology

namespace SigmaModel.ProbSampler

variable {A X : Type*} [TopologicalSpace A] [MeasurableSpace A]
  [OpensMeasurableSpace A] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem measurable_hit (D : Set (A × X)) (hD : IsClosed D) (x : X) (r : ℝ) :
    MeasurableSet {a | ∃ y, (a, y) ∈ D ∧ dist y x ≤ r} := by
  have he : {a | ∃ y, (a, y) ∈ D ∧ dist y x ≤ r} =
      Prod.fst '' (D ∩ (univ ×ˢ closedBall x r)) := by
    ext a
    constructor
    · rintro ⟨y, hy, hd⟩
      exact ⟨(a, y), ⟨hy, mem_univ _, mem_closedBall.mpr hd⟩, rfl⟩
    · rintro ⟨⟨b, y⟩, ⟨hy, _, hd⟩, rfl⟩
      exact ⟨y, hy, mem_closedBall.mp hd⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ (hD.inter
    (isClosed_univ.prod isClosed_closedBall))).measurableSet

private structure Approx (D : Set (A × X)) (r : ℝ) where
  f : A → X
  measurable_f : Measurable f
  hit : ∀ a, ∃ y, (a, y) ∈ D ∧ dist y (f a) ≤ r

omit [BorelSpace X] in
private theorem initial_approx (D : Set (A × X)) (hD : IsClosed D)
    (h : ∀ a, ∃ y, (a,y) ∈ D) [Nonempty X] :
    Nonempty (Approx D 1) := by
  classical
  let d := denseSeq X
  let p (a : A) (k : ℕ) := ∃ y, (a,y) ∈ D ∧ dist y (d k) ≤ 1
  have hp (a : A) : ∃ k, p a k := by
    obtain ⟨y, hy⟩ := h a
    obtain ⟨k, hk⟩ := (denseRange_denseSeq X).exists_dist_lt y zero_lt_one
    exact ⟨k, y, hy, hk.le⟩
  have hm : Measurable (fun a => Nat.find (hp a)) :=
    measurable_find hp (fun k => measurable_hit D hD (d k) 1)
  exact ⟨⟨fun a => d (Nat.find (hp a)), (measurable_of_countable d).comp hm,
    fun a => Nat.find_spec (hp a)⟩⟩

private theorem next_approx (D : Set (A × X)) (hD : IsClosed D)
    [Nonempty X] {r s : ℝ} (hs : 0 < s) (g : Approx D r) :
    ∃ f : Approx D s, ∀ a, dist (g.f a) (f.f a) ≤ r + s := by
  classical
  let d := denseSeq X
  let p (a : A) (k : ℕ) :=
    (∃ y, (a,y) ∈ D ∧ dist y (d k) ≤ s) ∧ dist (g.f a) (d k) ≤ r + s
  have hp (a : A) : ∃ k, p a k := by
    obtain ⟨y, hy, hdr⟩ := g.hit a
    obtain ⟨k, hk⟩ := (denseRange_denseSeq X).exists_dist_lt y hs
    refine ⟨k, ⟨y, hy, hk.le⟩, ?_⟩
    exact (dist_triangle _ y _).trans
      (add_le_add (by simpa [dist_comm] using hdr) hk.le)
  have hm : Measurable (fun a => Nat.find (hp a)) :=
    measurable_find hp fun k => (measurable_hit D hD (d k) s).inter
      (measurableSet_le (g.measurable_f.dist measurable_const) measurable_const)
  exact ⟨⟨fun a => d (Nat.find (hp a)), (measurable_of_countable d).comp hm,
    fun a => (Nat.find_spec (hp a)).1⟩, fun a => (Nat.find_spec (hp a)).2⟩

omit [CompactSpace X] [MeasurableSpace A] [OpensMeasurableSpace A]
  [MeasurableSpace X] [BorelSpace X] in
private theorem limit_mem (D : Set (A × X)) (hD : IsClosed D)
    (F : ℕ → A → X) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hF : ∀ n a, ∃ y, (a,y) ∈ D ∧ dist y (F n a) ≤ r n)
    (a : A) (x : X) (hx : Tendsto (fun n => F n a) atTop (𝓝 x)) :
    (a,x) ∈ D := by
  classical
  choose z hz hdist using fun n => hF n a
  have hlim : Tendsto z atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => r n + dist (F n a) x)
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · exact (dist_triangle (z n) (F n a) x).trans
        (add_le_add (hdist n) le_rfl)
    · simpa only [zero_add] using hr.add (tendsto_iff_dist_tendsto_zero.mp hx)
  exact hD.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hlim)
    (Eventually.of_forall hz)

/-- A closed relation with compact metric output and nonempty fibres has a
measurable selector. The parameter space only needs measurable open sets. -/
theorem exists_measurable_of_closed_graph (D : Set (A × X)) (hD : IsClosed D)
    (h : ∀ a, ∃ y, (a,y) ∈ D) : ∃ f : A → X, Measurable f ∧ ∀ a, (a,f a) ∈ D := by
  classical
  rcases isEmpty_or_nonempty A with hA | hA
  · let f : A → X := fun a => isEmptyElim a
    refine ⟨f, ?_, fun a => isEmptyElim a⟩
    intro s _
    rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]
    exact MeasurableSet.empty
  have : Nonempty X := ⟨(h (Classical.choice hA)).choose⟩
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hrpos (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  let next (n : ℕ) (g : Approx D (r n)) : Approx D (r (n+1)) :=
    (next_approx D hD (hrpos (n+1)) g).choose
  let init : Approx D (r 0) := by
    simpa [r] using (initial_approx D hD h).some
  let F : (n : ℕ) → Approx D (r n) := Nat.rec init next
  have hstep (n : ℕ) (a : A) : dist ((F n).f a) ((F (n+1)).f a) ≤ r n + r (n+1) :=
    (next_approx D hD (hrpos (n+1)) (F n)).choose_spec a
  have hc (a : A) : CauchySeq (fun n => (F n).f a) := by
    apply cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
    intro n
    refine (hstep n a).trans ?_
    simp only [r, pow_succ]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) _
    linarith
  choose f hf using fun a => cauchySeq_tendsto_of_complete (hc a)
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨f, measurable_of_tendsto_metrizable (fun n => (F n).measurable_f)
    (tendsto_pi_nhds.mpr hf), ?_⟩
  intro a
  exact limit_mem D hD (fun n => (F n).f) r hr (fun n => (F n).hit) a (f a) (hf a)

end SigmaModel.ProbSampler
