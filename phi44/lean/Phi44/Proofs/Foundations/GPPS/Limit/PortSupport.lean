module

public import Phi44.Proofs.Foundations.GPPS.Limit.FiniteLaw

/-! # Active endpoint labels in the mixed-current limit -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private def namesBondCopy (q : TangledPair Site) (x : Site) : ColouredPort Site → Prop
  | (_, .inr _) => False
  | (c, .inl (y, i)) => y ≠ some x ∧ i < (if c then q.1.2 else q.1.1) s(some x, y)

private theorem portList_member {U : Finset Site} {n : Current (Option Site)}
    {x : Site} {p : Port Site} (hp : p ∈ portList U n 0 x) :
    ∃ (y : Option Site) (i : ℕ), p = .inl (y, i) ∧ y ≠ some x ∧ i < n s(some x, y) := by
  unfold portList at hp
  simp only [Pi.zero_apply, List.range_zero, List.map_nil, List.append_nil, List.mem_flatMap] at hp
  obtain ⟨y, _, hy⟩ := hp
  by_cases h : y = some x
  · simp [h] at hy
  · simp only [h, ite_false, List.mem_map, List.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨y, i, rfl, h, hi⟩

private theorem labelTanglings_namesBondCopy {U : Finset Site}
    {n m : Current (Option Site)} {τ : LocalTanglings U n m 0 0}
    {x : Site} {p r : ColouredPort Site}
    (h : (labelTanglings U n m 0 0 τ).2 x p r = true) :
    namesBondCopy (labelTanglings U n m 0 0 τ) x p ∧
      namesBondCopy (labelTanglings U n m 0 0 τ) x r := by
  classical
  by_cases hx : x ∈ U
  · obtain ⟨c, p⟩ := p
    obtain ⟨d, r⟩ := r
    have hp : p ∈ portList U (if c then m else n) 0 x := by
      by_contra hn
      cases c
      · change p ∉ portList U n 0 x at hn
        simp [labelTanglings, hx, List.idxOf_lt_length_iff, hn] at h
      · change p ∉ portList U m 0 x at hn
        simp [labelTanglings, hx, List.idxOf_lt_length_iff, hn] at h
    have hr : r ∈ portList U (if d then m else n) 0 x := by
      by_contra hn
      cases d
      · change r ∉ portList U n 0 x at hn
        cases c <;> simp [labelTanglings, hx, List.idxOf_lt_length_iff, hn] at h
      · change r ∉ portList U m 0 x at hn
        cases c <;> simp [labelTanglings, hx, List.idxOf_lt_length_iff, hn] at h
    obtain ⟨y, i, rfl, hy, hi⟩ := portList_member hp
    obtain ⟨z, j, rfl, hz, hj⟩ := portList_member hr
    exact ⟨⟨hy, by cases c <;> exact hi⟩, ⟨hz, by cases d <;> exact hj⟩⟩
  · simp [labelTanglings, hx] at h

private theorem namesBondCopy_measurable (x : Site) (p : ColouredPort Site) :
    MeasurableSet {q | namesBondCopy q x p} := by
  obtain ⟨c, ⟨y, i⟩ | i⟩ := p
  · have hc : Measurable (fun q : TangledPair Site => (if c then q.1.2 else q.1.1) s(some x, y)) := by
      cases c
      · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
      · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    by_cases h : y = some x
    · simp [namesBondCopy, h]
    · convert hc (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi i)) using 1
      ext q
      exact ⟨And.right, fun hh => ⟨h, hh⟩⟩
  · simp [namesBondCopy]

private theorem namesBondCopy_of_counts (x : Site) (p : ColouredPort Site) :
    ∃ E : Finset (Edge (Option Site)), ∀ (a b : TangledPair Site),
      (∀ e ∈ E, a.1.1 e = b.1.1 e ∧ a.1.2 e = b.1.2 e) →
        (namesBondCopy a x p ↔ namesBondCopy b x p) := by
  obtain ⟨c, ⟨y, i⟩ | i⟩ := p
  · refine ⟨{s(some x, y)}, fun a b h => ?_⟩
    obtain ⟨h₁, h₂⟩ := h _ (Finset.mem_singleton_self _)
    cases c <;> simp [namesBondCopy, h₁, h₂]
  · exact ⟨∅, fun _ _ _ => Iff.rfl⟩

private theorem active_of_bondCopy {q : TangledPair Site} (hs : HasLatticeSupport q)
    {x : Site} {p : ColouredPort Site} (hp : namesBondCopy q x p) :
    IsActivePort q x p := by
  obtain ⟨c, ⟨y, i⟩ | i⟩ := p
  · obtain ⟨hne, hn⟩ := hp
    cases y with
    | none =>
      have he : q.1.1 s(some x, none) ≠ 0 ∨ q.1.2 s(some x, none) ≠ 0 := by
        cases c
        · exact Or.inl (Nat.ne_zero_of_lt hn)
        · exact Or.inr (Nat.ne_zero_of_lt hn)
      obtain ⟨z, k, hk⟩ := hs _ he
      simp at hk
    | some y =>
      exact ⟨Set.mem_univ _, Set.mem_univ _, hne, hn⟩
  · exact False.elim hp

/-- Block equivalence edges in a mixed-current limit join only active
ordinary lattice labels. -/
public theorem mixed_limit_active_tanglings {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P) :
    ∀ᵐ q ∂P, HasActiveTanglings q := by
  classical
  have hvalid (x : Site) (p r : ColouredPort Site) : ∀ᵐ q ∂P,
      q.2 x p r = true → namesBondCopy q x p ∧ namesBondCopy q x r := by
    let B : Set (TangledPair Site) :=
      {q | q.2 x p r = true ∧ ¬ (namesBondCopy q x p ∧ namesBondCopy q x r)}
    have ht : Measurable (fun q : TangledPair Site => q.2 x p r) :=
      (measurable_pi_apply r).comp ((measurable_pi_apply p).comp
        ((measurable_pi_apply x).comp measurable_snd))
    have hB : MeasurableSet B := (ht (measurableSet_singleton true)).inter
      ((namesBondCopy_measurable x p).inter (namesBondCopy_measurable x r)).compl
    have hc : IsCurrentCylinder B := by
      obtain ⟨E, hE⟩ := namesBondCopy_of_counts x p
      obtain ⟨F, hF⟩ := namesBondCopy_of_counts x r
      refine ⟨E ∪ F, {x}, fun a b he hs => ?_⟩
      change (_ ∧ ¬ (_ ∧ _)) ↔ (_ ∧ ¬ (_ ∧ _))
      rw [hs x (Finset.mem_singleton_self x),
        hE a b (fun e h => he e (Finset.mem_union_left _ h)),
        hF a b (fun e h => he e (Finset.mem_union_right _ h))]
    have hzero (r' : ℕ) : mixedLaw g lam ρ r' B = 0 := by
      unfold mixedLaw
      simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hB]
      rw [ENNReal.tsum_eq_zero.mpr ?_, mul_zero]
      exact fun _ => ENNReal.tsum_eq_zero.mpr fun _ => ENNReal.tsum_eq_zero.mpr fun τ => by
        rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem, mul_zero]
        exact fun h => h.2 (labelTanglings_namesBondCopy (τ := τ) h.1)
    have hlim : Tendsto (fun r' => mixedLaw g lam ρ r' B) atTop (𝓝 0) :=
      tendsto_const_nhds.congr (fun r' => (hzero r').symm)
    have hnull := tendsto_nhds_unique (hP.2.2 B hB hc) hlim
    have hne : ∀ᵐ q ∂P, q ∉ B := ae_iff.mpr (by rw [show {q | ¬ q ∉ B} = B by ext; simp]; exact hnull)
    filter_upwards [hne] with q hq hqr
    by_contra hn
    exact hq ⟨hqr, hn⟩
  have hb : ∀ᵐ q ∂P, ∀ x p r, q.2 x p r = true → namesBondCopy q x p ∧ namesBondCopy q x r :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr fun p => ae_all_iff.mpr fun r => hvalid x p r
  filter_upwards [mixed_limit_lattice_support hP, hb] with q hs hq
  intro x p r hr
  exact ⟨active_of_bondCopy hs (hq x p r hr).1, active_of_bondCopy hs (hq x p r hr).2⟩

end Phi44.Proofs.GPPSLimit
