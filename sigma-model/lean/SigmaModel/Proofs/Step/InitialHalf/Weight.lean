module

public import SigmaModel.Proofs.Step.InitialHalf.Geometry
public import SigmaModel.Proofs.Step.InitialHalf.Energy

/-!
# InitialDensityHalf: component weights

The component of long bonds and its removed-energy exponential (L1096–L1103).
Every witness for a deleted square lies in the same component.
-/

@[expose] public section

namespace SigmaModel.InitialHalf

open Bg.Polymer ObsLoads
open scoped Classical

variable {G : Type} [AddCommGroup G] (T : Periods G) {n : ℕ}

/-- All bonds whose two endpoints are in the specified support. -/
noncomputable def insideEdges (P : Finset G) : Finset (EdgeOf G) :=
  (P ×ˢ Finset.univ).filter (fun e => T.tip e ∈ P)

theorem mem_insideEdges {P : Finset G} {e : EdgeOf G} :
    e ∈ insideEdges T P ↔ e.1 ∈ P ∧ T.tip e ∈ P := by
  simp [insideEdges]

/-- The deleted second square at a bond with at least one witness in the component. -/
noncomputable def secondLoss (S : StepGeometry) (u : ℝ) (J : Finset (EdgeOf G))
    (e : EdgeOf G) (q : Config G n) : ℝ :=
  if ∃ f ∈ J, hit T S.rStar u q e f then (1 - S.c₀) * ‖T.diff q e‖ ^ 2 / 2 else 0

noncomputable def removed (S : StepGeometry) (M : ℕ) (u : ℝ)
    (J : Finset (EdgeOf G)) (q : Config G n) : ℝ :=
  (∑ e ∈ J, firstLoss S u ‖T.diff q e‖) +
    ∑ e ∈ insideEdges T (support T M J), secondLoss T S u J e q

/-- A geometrically admissible label. The long-bond test is imposed on evaluation. -/
def label (M : ℕ) (P : Finset G) (J : Finset (EdgeOf G)) : Prop :=
  P = support T M J ∧ connected (neighbourhood T (M - 1)) J

noncomputable def weight (S : StepGeometry) (M : ℕ) (u β : ℝ) : WeightFamily ℝ n G :=
  fun P J q => if label T M P J ∧ ∀ e ∈ J, u < ‖T.diff q e‖ then
    Real.exp (-β * removed T S M u J q) else 0

theorem weight_active (S : StepGeometry) {M : ℕ} (hM : 2 ≤ M) (u β : ℝ)
    (P : Finset G) (J : Finset (EdgeOf G)) (q : Config G n)
    (hw : weight T S M u β P J q ≠ 0) :
    J.Nonempty ∧ T.sites J ⊆ P ∧ T.Connected P ∧ ∀ e ∈ J, u < ‖T.diff q e‖ := by
  have h : label T M P J ∧ ∀ e ∈ J, u < ‖T.diff q e‖ := by
    by_contra hn
    exact hw (by unfold weight; rw [ite_eq_right hn])
  obtain ⟨⟨rfl, hc⟩, hl⟩ := h
  obtain ⟨e, he⟩ := hc.nonempty
  exact ⟨⟨e, he⟩, sites_subset_support T M J, support_connected T hM hc, hl⟩

private theorem diff_congr {P : Finset G} {q q' : Config G n}
    (h : ∀ x ∈ P, q x = q' x) {e : EdgeOf G} (he : e ∈ insideEdges T P) :
    T.diff q e = T.diff q' e := by
  obtain ⟨h₁, h₂⟩ := (mem_insideEdges T).mp he
  simp [Periods.diff, h _ h₁, h _ h₂]

theorem support_inside (M : ℕ) (J : Finset (EdgeOf G)) :
    J ⊆ insideEdges T (support T M J) := by
  intro e he
  exact (mem_insideEdges T).mpr ⟨Finset.mem_biUnion.mpr
    ⟨e, he, neighbourhood_base T _ e⟩, Finset.mem_biUnion.mpr
    ⟨e, he, neighbourhood_tip T _ e⟩⟩

theorem weight_local (S : StepGeometry) (M : ℕ) (u β : ℝ)
    (P : Finset G) (J : Finset (EdgeOf G)) :
    DependsOn (weight T (n := n) S M u β P J) (P : Set G) := by
  intro q q' h
  by_cases hg : label T M P J
  · have hf (e : EdgeOf G) (he : e ∈ insideEdges T P) : T.diff q e = T.diff q' e :=
      diff_congr T (fun x hx => h x hx) he
    have hJ : J ⊆ insideEdges T P := by simpa only [hg.1] using support_inside T M J
    have hl : (∀ e ∈ J, u < ‖T.diff q e‖) ↔ (∀ e ∈ J, u < ‖T.diff q' e‖) := by
      exact forall₂_congr fun e he => by rw [hf e (hJ he)]
    have hh (e : EdgeOf G) :
        (∃ f ∈ J, hit T S.rStar u q e f) ↔ (∃ f ∈ J, hit T S.rStar u q' e f) := by
      apply exists_congr
      intro f
      by_cases hmem : f ∈ J
      · simp only [hmem, true_and, hit, hf f (hJ hmem)]
      · simp [hmem]
    have hrem : removed T S M u J q = removed T S M u J q' := by
      unfold removed
      rw [← hg.1]
      congr 1
      · exact Finset.sum_congr rfl fun e he => by rw [hf e (hJ he)]
      · exact Finset.sum_congr rfl fun e he => by
          unfold secondLoss
          by_cases ht : ∃ f ∈ J, hit T S.rStar u q e f
          · rw [ite_eq_left ht, ite_eq_left ((hh e).mp ht), hf e he]
          · rw [ite_eq_right ht, ite_eq_right (fun ht' => ht ((hh e).mpr ht'))]
    unfold weight
    by_cases ht : ∀ e ∈ J, u < ‖T.diff q e‖
    · rw [ite_eq_left ⟨hg, ht⟩, ite_eq_left ⟨hg, hl.mp ht⟩, hrem]
    · rw [ite_eq_right (fun h => ht h.2), ite_eq_right (fun h => ht (hl.mpr h.2))]
  · unfold weight
    rw [ite_eq_right (fun h => hg h.1), ite_eq_right (fun h => hg h.1)]

private theorem measurable_diff (e : EdgeOf G) :
    Measurable (fun q : Config G n => T.diff q e) :=
  (measurable_subtype_coe.comp (measurable_pi_apply _)).sub
    (measurable_subtype_coe.comp (measurable_pi_apply _))

private theorem measurable_hit (R u : ℝ) (e f : EdgeOf G) :
    MeasurableSet {q : Config G n | hit T R u q e f} := by
  have h : MeasurableSet (⋃ z : Lattice, {q : Config G n |
      T.proj z = f.1 - e.1 ∧ u * Real.exp (midDist e.2 f.2 z / R) < ‖T.diff q f‖}) := by
    apply MeasurableSet.iUnion
    intro z
    by_cases hz : T.proj z = f.1 - e.1
    · simpa only [hz, true_and] using measurableSet_lt measurable_const
        (measurable_diff T (n := n) f).norm
    · simp [hz]
  convert h using 1
  ext q
  simp [hit]

private theorem measurable_second (S : StepGeometry) (u : ℝ) (J : Finset (EdgeOf G))
    (e : EdgeOf G) : Measurable (secondLoss T S u J e : Config G n → ℝ) := by
  unfold secondLoss
  have hm : MeasurableSet {q : Config G n | ∃ f ∈ J, hit T S.rStar u q e f} := by
    have h := MeasurableSet.biUnion J.finite_toSet.countable
      (fun f _ => measurable_hit T (n := n) S.rStar u e f)
    convert h using 1
    ext q
    simp
  exact Measurable.ite hm
    ((measurable_const.mul ((measurable_diff T e).norm.pow_const 2)).div_const 2)
    measurable_const

theorem weight_measurable (S : StepGeometry) (M : ℕ) (u β : ℝ)
    (P : Finset G) (J : Finset (EdgeOf G)) :
    Measurable (weight T S M u β P J : Config G n → ℝ) := by
  by_cases hg : label T M P J
  · have hm : MeasurableSet {q : Config G n | ∀ e ∈ J, u < ‖T.diff q e‖} := by
      have h : MeasurableSet (⋂ e ∈ J, {q : Config G n | u < ‖T.diff q e‖}) :=
        MeasurableSet.biInter J.finite_toSet.countable
          (fun e _ => measurableSet_lt measurable_const (measurable_diff T (n := n) e).norm)
      convert h using 1
      ext q
      simp
    have hr : Measurable (removed T S M u J : Config G n → ℝ) := by
      apply Measurable.add
      · apply Finset.measurable_sum
        intro e _
        unfold firstLoss
        exact ((measurable_const.mul ((measurable_diff T e).norm.pow_const 2)).div_const 2).sub
          (measurable_const.mul (measurable_diff T e).norm)
      · exact Finset.measurable_sum _ fun e _ => measurable_second T S u J e
    have hExp : Measurable (fun q => Real.exp (-β * removed T S M u J q)) :=
      (measurable_const.mul hr).exp
    have heq : weight T (n := n) S M u β P J = fun q =>
        if ∀ e ∈ J, u < ‖T.diff q e‖ then Real.exp (-β * removed T S M u J q) else 0 := by
      funext q
      unfold weight
      by_cases hh : ∀ e ∈ J, u < ‖T.diff q e‖
      · rw [ite_eq_left ⟨hg, hh⟩, ite_eq_left hh]
      · rw [ite_eq_right (fun h => hh h.2), ite_eq_right hh]
    rw [heq]
    exact Measurable.ite hm hExp measurable_const
  · have heq : weight T (n := n) S M u β P J = fun _ => 0 := by
      funext q
      unfold weight
      rw [ite_eq_right (fun h => hg h.1)]
    rw [heq]
    exact measurable_const

theorem weight_invariant (S : StepGeometry) (M : ℕ) (u β : ℝ)
    (P : Finset G) (J : Finset (EdgeOf G)) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config G n) :
    weight T S M u β P J (rotConfig g q) = weight T S M u β P J q := by
  have hdiff (e : EdgeOf G) : ‖T.diff (rotConfig g q) e‖ = ‖T.diff q e‖ := by
    have h : T.diff (rotConfig g q) e = g (T.diff q e) := by
      simp [Periods.diff, rotConfig, rotSpin, map_sub]
    rw [h, g.norm_map]
  have hh (e : EdgeOf G) : (∃ f ∈ J, hit T S.rStar u (rotConfig g q) e f) ↔
      ∃ f ∈ J, hit T S.rStar u q e f := by simp only [hit, hdiff]
  have hr : removed T S M u J (rotConfig g q) = removed T S M u J q := by
    unfold removed
    simp only [hdiff]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    unfold secondLoss
    by_cases ht : ∃ f ∈ J, hit T S.rStar u q e f
    · rw [ite_eq_left ((hh e).mpr ht), ite_eq_left ht, hdiff]
    · rw [ite_eq_right (fun hh' => ht ((hh e).mp hh')), ite_eq_right ht]
  unfold weight
  have hl : (label T M P J ∧ ∀ e ∈ J, u < ‖T.diff (rotConfig g q) e‖) ↔
      (label T M P J ∧ ∀ e ∈ J, u < ‖T.diff q e‖) := by simp only [hdiff]
  by_cases h : label T M P J ∧ ∀ e ∈ J, u < ‖T.diff q e‖
  · rw [ite_eq_left (hl.mpr h), ite_eq_left h, hr]
  · rw [ite_eq_right (fun h' => h (hl.mp h')), ite_eq_right h]

theorem weight_bound (S : StepGeometry) (M : ℕ) {u β p : ℝ}
    (hd : 0 < S.dStar) (hs : S.dStar < S.c₀ / 16) (hc : S.c₀ ≤ 1)
    (hβ : 0 ≤ β) (hu : 0 ≤ u) (hcost : p ^ 2 / 2 ≤ β * u ^ 2)
    (P : Finset G) (J : Finset (EdgeOf G)) (q : Config G n) :
    ‖weight T S M u β P J q‖ ≤
      if label T M P J then Real.exp (-(S.c₀ / 8) * p ^ 2 * J.card) else 0 := by
  unfold weight
  split
  next h =>
    rw [ite_eq_left h.1, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h₁ : (J.card : ℝ) * (S.c₀ / 8 * p ^ 2) ≤
        β * ∑ e ∈ J, firstLoss S u ‖T.diff q e‖ := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ _e ∈ J, S.c₀ / 8 * p ^ 2 := by simp
        _ ≤ _ := Finset.sum_le_sum fun e he =>
          loss_lower S hd hs hβ hu (h.2 e he).le hcost
    have h₂ : 0 ≤ ∑ e ∈ insideEdges T (support T M J), secondLoss T S u J e q := by
      apply Finset.sum_nonneg
      intro e _
      unfold secondLoss
      have hnon : 0 ≤ 1 - S.c₀ := sub_nonneg.mpr hc
      split <;> positivity
    unfold removed
    nlinarith only [h₁, mul_nonneg hβ h₂]
  next _ =>
    rw [norm_zero]
    split <;> positivity

end SigmaModel.InitialHalf


