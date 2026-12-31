module

public import SigmaModel.Proofs.Spin.Grouped.Lp
public import SigmaModel.Proofs.Spin.Grouped.Weak
public import SigmaModel.Proofs.Spin.Grouped.Derivative

/-! The energy estimate for a weighted sum of scalar defects, L3593–L3602. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.SpinGrouped

open Bg

theorem cOne_sum {G I : Type} [Fintype G] {n : ℕ}
    (s : Finset I) (F : I → (G → Amb n) → ℝ) (h : ∀ i ∈ s, SpinCOne (F i)) :
    SpinCOne (fun q => ∑ i ∈ s, F i q) := by
  classical
  choose U hU hF hq using h
  refine ⟨⋂ i : s, U i i.2, isOpen_iInter_of_finite (fun i => hU i i.2), ?_, ?_⟩
  · apply ContDiffOn.sum
    intro i hi
    exact (hF i hi).mono (Set.iInter_subset (fun i : s => U i i.2) ⟨i,hi⟩)
  · intro q
    exact Set.mem_iInter.mpr fun i => hq i i.2 q

theorem siteDeriv_sum_le {G I : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (s : Finset I) (F : I → (G → Amb n) → ℝ) (h : ∀ i ∈ s, SpinCOne (F i))
    (q : Config G n) (y : G) :
    (spinSiteDeriv (fun v => ∑ i ∈ s, F i v) q y).toReal ≤
      ∑ i ∈ s, (spinSiteDeriv (F i) q y).toReal := by
  apply siteDeriv_le _ _ _ _ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  intro v hv ht
  rw [(HasFDerivAt.fun_sum (fun i hi => (cOne_diff (h i hi) q).hasFDerivAt)).fderiv,
    sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => site_value_le _ _ _ _ hv ht)

/-- The scalar energy bound applied to a finite family, with two separate site budgets. -/
theorem energy_sum (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    open Classical in
    ∀ {V G I : Type} [TopologicalSpace V] [MeasurableSpace V]
      [OpensMeasurableSpace V] [Fintype G] {n : ℕ},
    ∀ (μ : Measure (Config G n × V)) [IsProbabilityMeasure μ]
    (π : V → Measure (Config G n))
    (_hFub : ∀ h : Config G n × V → ℝ, Integrable h μ →
      (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q, v) ∂π v) ∂μ.map Prod.snd)
    (s : Finset I) (D : I → (G → Amb n) → V → ℝ)
    (U : I → Config G n × V → G → Amb n)
    (err : I → Config G n × V → ℝ) (a b : I → G → ℝ) (e : I → ℝ)
    (_hc : ∀ x ∈ s, ∀ v, SpinCOne (fun q => D x q v))
    (_hcont : ∀ x ∈ s, Continuous (fun q : Config G n × V =>
      fderiv ℝ (fun v => D x v q.2) (ambientConfig q.1)))
    (_hD : ∀ x ∈ s, MemLp (fun q : Config G n × V => D x (ambientConfig q.1) q.2)
      (p : ℝ≥0∞) μ)
    (_hU : ∀ x ∈ s, StronglyMeasurable (U x))
    (_hw : ∀ x ∈ s, ∀ v, SpinWeakDivergence (π v) (fun q => U x (q,v))
      (fun q => D x (ambientConfig q) v - err x (q,v)))
    (_he : ∀ x ∈ s, 0 ≤ e x ∧ SpinLpLe μ p (err x) (e x))
    (_hs : ∀ x ∈ s, ∀ y, 0 ≤ a x y ∧ 0 ≤ b x y ∧
      SpinLpLe μ p (fun q => U x q y) (a x y) ∧
      SpinLpLe μ p (fun q => (spinSiteDeriv (fun v => D x v q.2) q.1 y).toReal) (b x y)),
    eLpNorm (fun q : Config G n × V => ∑ x ∈ s, D x (ambientConfig q.1) q.2)
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (C *
        (Real.sqrt (∑ y, (∑ x ∈ s, a x y) * (∑ x ∈ s, b x y)) + ∑ x ∈ s, e x)) := by
  classical
  obtain ⟨C, hC, hEnergy⟩ := SpinErrorEnergy.proof p hp
  refine ⟨C, hC, ?_⟩
  intro V G I _ _ _ _ n μ _ π hFub s D U err a b e hc hcont hD hU hw he hs
  have hp' : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  let D' : (G → Amb n) × V → ℝ := fun q => ∑ x ∈ s, D x q.1 q.2
  let U' : Config G n × V → G → Amb n := fun q => ∑ x ∈ s, U x q
  let err' := fun q => ∑ x ∈ s, err x q
  refine hEnergy μ π hFub D' U' err' _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · convert Finset.stronglyMeasurable_sum s hU using 1
    ext q y
    simp [U']
  · exact Finset.sum_nonneg fun x hx => (he x hx).1
  · intro y
    exact ⟨Finset.sum_nonneg fun x hx => (hs x hx y).1,
      Finset.sum_nonneg fun x hx => (hs x hx y).2.1⟩
  · intro v
    exact cOne_sum s (fun x q => D x q v) (fun x hx => hc x hx v)
  · intro v
    simpa only [D', U', err', Finset.sum_sub_distrib] using
      SpinWeakDivergence.sum s (fun x hx => hw x hx v)
  · convert memLp_finsetSum' s hD using 1
    ext q
    simp [D']
  · exact lp_finsetSum hp' (fun x hx => (he x hx).1) (fun x hx => (he x hx).2)
  · intro y
    constructor
    · simpa only [U', Finset.sum_apply] using
        lp_finsetSum hp' (fun x hx => (hs x hx y).1) (fun x hx => (hs x hx y).2.2.1)
    · refine lp_mono ?_ (lp_finsetSum hp' (fun x hx => (hs x hx y).2.1)
        (fun x hx => (hs x hx y).2.2.2)) ?_
      · apply Measurable.stronglyMeasurable
        apply siteDeriv_measurable (fun v V => D' (v,V)) _ y
        have hEq (q : Config G n × V) : fderiv ℝ (fun v => D' (v,q.2))
            (ambientConfig q.1) = ∑ x ∈ s, fderiv ℝ (fun v => D x v q.2)
              (ambientConfig q.1) :=
          (HasFDerivAt.fun_sum fun x hx => (cOne_diff (hc x hx q.2) q.1).hasFDerivAt).fderiv
        simp_rw [hEq]
        exact continuous_finsetSum s hcont
      · intro q
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact siteDeriv_sum_le s (fun x v => D x v q.2) (fun x hx => hc x hx q.2) q.1 y

end SigmaModel.SpinGrouped


