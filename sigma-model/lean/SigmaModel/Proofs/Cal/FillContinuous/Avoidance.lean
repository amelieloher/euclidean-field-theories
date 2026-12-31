module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Uniform and measurable avoidance for the pole choice in CalFillContinuous,
P2:L4598–4602. -/

public section

namespace SigmaModel.CalFillContinuous

open Set Metric MeasureTheory
open scoped BoundedContinuousFunction NNReal

private theorem compact_lipschitz_family {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y] (L : ℝ≥0) :
    IsCompact {f : X →ᵇ Y | LipschitzWith L f} := by
  apply BoundedContinuousFunction.arzela_ascoli₁
  · simp only [lipschitzWith_iff_dist_le_mul, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  · intro x
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    let r := ε / (2 * ((L : ℝ) + 1))
    have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
    have hr : 0 < r := by dsimp [r]; positivity
    refine ⟨ball x r, ball_mem_nhds x hr, ?_⟩
    intro y hy z hz f
    have h := f.property.dist_le_mul y z
    have hy' := mem_ball.mp hy
    have hz' := mem_ball.mp hz
    have hyz : dist y z ≤ 2 * r := by linarith [dist_triangle y x z, dist_comm x z]
    have hrle : (L : ℝ) * (2 * r) < ε := by
      dsimp [r]
      have hden : 0 < 2 * ((L : ℝ) + 1) := by positivity
      rw [show (L : ℝ) * (2 * (ε / (2 * ((L : ℝ) + 1)))) =
        ((L : ℝ) * (2 * ε)) / (2 * ((L : ℝ) + 1)) by ring]
      apply (div_lt_iff₀ hden).mpr
      nlinarith
    exact (h.trans (mul_le_mul_of_nonneg_left hyz hL)).trans_lt hrle

private theorem uniform_avoidance {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (hdim : dimH (univ : Set X) < dimH (univ : Set Y)) (L : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : X → Y, LipschitzWith L f → ∃ p : Y, ∀ x, ε ≤ dist p (f x) := by
  classical
  let A := {f : X →ᵇ Y | LipschitzWith L f}
  have hc : IsCompact A := compact_lipschitz_family L
  have hA : A.Nonempty := by
    obtain ⟨p⟩ := ‹Nonempty Y›
    exact ⟨BoundedContinuousFunction.const X p, LipschitzWith.const' p⟩
  have hp (f : A) : ∃ (p : Y) (r : ℝ), 0 < r ∧ ∀ x, 2 * r ≤ dist p (f.val x) := by
    have hf : range (f.val : X → Y) ≠ univ :=
      fun he => (not_le_of_gt hdim) (he ▸ f.property.dimH_range_le)
    have hns : ¬ (univ : Set Y) ⊆ range (f.val : X → Y) :=
      fun h => hf (subset_antisymm (subset_univ _) h)
    obtain ⟨p, _, hp⟩ := not_subset.mp hns
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := X))
      ((continuous_const (y := p)).dist f.val.continuous).continuousOn
    have hdist : 0 < dist p (f.val x) := dist_pos.mpr (fun he => hp ⟨x, he.symm⟩)
    exact ⟨p, dist p (f.val x) / 2, half_pos hdist, fun y => by
      rw [mul_comm (2 : ℝ), div_mul_cancel₀ _ (by norm_num)]
      exact hx (mem_univ y)⟩
  choose p r hr hpr using hp
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun f : A => ball f.val (r f))
    (fun _ => isOpen_ball) (fun f hf => mem_iUnion.mpr ⟨⟨f, hf⟩, mem_ball_self (hr _)⟩)
  have hsn : s.Nonempty := by
    obtain ⟨f, hf⟩ := hA
    obtain ⟨g, hg, _⟩ := mem_iUnion₂.mp (hs hf)
    exact ⟨g, hg⟩
  let ε := s.inf' hsn r
  refine ⟨ε, ?_, ?_⟩
  · obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_inf' hsn r
    change 0 < s.inf' hsn r
    rw [hg]
    exact hr g
  · intro f hf
    let F : X →ᵇ Y := BoundedContinuousFunction.mkOfCompact ⟨f, hf.continuous⟩
    have hF : F ∈ A := hf
    obtain ⟨g, hg, hball⟩ := mem_iUnion₂.mp (hs hF)
    refine ⟨p g, fun x => ?_⟩
    have hfg : dist (F x) (g.val x) ≤ dist F g.val :=
      BoundedContinuousFunction.dist_coe_le_dist x
    have hε : ε ≤ r g := Finset.inf'_le r hg
    have htri := dist_triangle (p g) (F x) (g.val x)
    have hball' := mem_ball.mp hball
    change ε ≤ dist (p g) (F x)
    linarith [hpr g x]

private theorem measurable_first {P : Type*} [MeasurableSpace P]
    {good : P → ℕ → Prop} (hg : ∀ j, MeasurableSet {p | good p j}) :
    ∃ first : P → ℕ, Measurable first ∧ ∀ p, (∃ j, good p j) → good p (first p) := by
  classical
  let first (p : P) : ℕ := if h : ∃ j, good p j then Nat.find h else 0
  refine ⟨first, measurable_to_countable' fun j => ?_, ?_⟩
  · let hit : Set P := {p | good p j} ∩ ⋂ k : {k : ℕ // k < j}, {p | ¬good p k}
    let miss : Set P := ⋂ k : ℕ, {p | ¬good p k}
    have hmhit : MeasurableSet hit := (hg j).inter (MeasurableSet.iInter fun k => (hg k).compl)
    have hmmiss : MeasurableSet miss := MeasurableSet.iInter fun k => (hg k).compl
    have he : first ⁻¹' {j} = hit ∪ if j = 0 then miss else ∅ := by
      ext p
      change first p = j ↔ _
      by_cases h : ∃ k, good p k
      · have hn : p ∉ miss := by
          obtain ⟨k, hk⟩ := h
          simp only [miss, mem_iInter, mem_ofPred_eq, not_forall, not_not]
          exact ⟨k, hk⟩
        have hj : p ∉ (if j = 0 then miss else ∅ : Set P) := by split <;> simp [hn]
        simpa only [first, dite_eq_left h, mem_union, hj, or_false, hit, mem_inter_iff,
          mem_iInter, mem_ofPred_eq, Subtype.forall] using
          (Nat.find_eq_iff (h := h) (m := j))
      · have hnone (k : ℕ) : ¬good p k := fun hk => h ⟨k, hk⟩
        by_cases hj : j = 0 <;> simp [first, hit, miss, hnone, hj, eq_comm]
    rw [he]
    exact hmhit.union (by split <;> simp [hmmiss])
  · intro p hp
    simpa only [first, dite_eq_left hp] using Nat.find_spec hp

/-- A Lipschitz family whose compact domain has smaller Hausdorff dimension admits
a Borel selector in its compact target, uniformly separated from each image. -/
theorem exists_measurable_avoiding {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (hdim : dimH (univ : Set X) < dimH (univ : Set Y)) (L : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (P : Type*) [MeasurableSpace P] (F : P × X → Y), Measurable F →
        ∃ p : P → Y, Measurable p ∧ ∀ v, LipschitzWith L (fun x => F (v, x)) →
          ∀ x, ε ≤ dist (p v) (F (v, x)) := by
  classical
  obtain ⟨δ, hδ, havoid⟩ := uniform_avoidance hdim L
  obtain ⟨test, htest⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨poles, hpoles⟩ := TopologicalSpace.exists_dense_seq Y
  refine ⟨δ / 2, half_pos hδ, fun P _ F hF => ?_⟩
  let good (v : P) (j : ℕ) := ∀ k, δ / 2 ≤ dist (poles j) (F (v, test k))
  have hgood (j : ℕ) : MeasurableSet {v | good v j} := by
    simp only [good, ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le measurable_const
        (measurable_const.dist (hF.comp (measurable_id.prodMk measurable_const)))
  obtain ⟨first, hfirst, hhit⟩ := measurable_first hgood
  refine ⟨poles ∘ first, (measurable_of_countable poles).comp hfirst, fun v hv => ?_⟩
  obtain ⟨p, hp⟩ := havoid _ hv
  obtain ⟨q, hq, j, hj⟩ := (Metric.dense_iff.mp hpoles) p (δ / 2) (half_pos hδ)
  have hgoodv : good v j := by
    intro k
    have hq' : dist (poles j) p < δ / 2 := hj ▸ mem_ball.mp hq
    have ht := dist_triangle p (poles j) (F (v, test k))
    rw [dist_comm p (poles j)] at ht
    linarith [hp (test k)]
  have hclosed : IsClosed {x : X | δ / 2 ≤ dist (poles (first v)) (F (v, x))} :=
    isClosed_le continuous_const (continuous_const.dist hv.continuous)
  have hsub : range test ⊆ {x : X | δ / 2 ≤ dist (poles (first v)) (F (v, x))} := by
    rintro _ ⟨k, rfl⟩
    exact hhit v ⟨j, hgoodv⟩ k
  intro x
  exact closure_minimal hsub hclosed (htest x)

end SigmaModel.CalFillContinuous
