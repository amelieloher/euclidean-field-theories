module

public import Phi44Eps.Defs.S6.Signs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-!
# Random subsets of a finite set: images, limits, independent intersections

For the proof of Lemma 6.9 (paper `paper/phi44eps.tex`, lines 1584–1615).

* `mapSet`: the image of a random subset under a map of subsets.
* `exists_expect_le`: if finitely or infinitely many bounds of means hold up to every error `δ > 0`, then one random subset satisfies them without error, since the laws on the subsets of a
  finite set are a compact set (line 1614, "its law converges along a subsequence").
* `exists_inter`: the intersection of finitely many independent random subsets (lines 1594 and 1609–1613).
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.CubeSet

variable {X Y : Type*} {S : Finset X} {T : Finset Y}

theorem expect_nonneg (𝒢 : RandomSubset S) {F : Finset X → ℝ} (h : ∀ U ⊆ S, 0 ≤ F U) : 0 ≤ 𝒢.expect F :=
  sum_nonneg fun U hU => mul_nonneg (𝒢.nonneg U) (h U (mem_powerset.1 hU))

theorem prob_not_mem [DecidableEq X] (𝒢 : RandomSubset S) (y : X) : 𝒢.prob (fun U => y ∉ U) = 𝒢.expect fun U => if y ∈ U then 0 else 1 := by
  unfold RandomSubset.prob
  congr 1
  funext U
  by_cases h : y ∈ U <;> simp [h]

private theorem sum_image_mul (w : Finset X → ℝ) (f : Finset X → Finset Y) (hf : ∀ U ⊆ S, f U ⊆ T) (F : Finset Y → ℝ) :
    open Classical in ∑ W ∈ T.powerset, (∑ U ∈ S.powerset, if f U = W then w U else 0) * F W = ∑ U ∈ S.powerset, w U * F (f U) := by
  classical
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun U hU => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_powerset.2 (hf U (mem_powerset.1 hU)))]

/-- The random set `f(𝒢)`. -/
noncomputable def mapSet (𝒢 : RandomSubset S) (f : Finset X → Finset Y) (hf : ∀ U ⊆ S, f U ⊆ T) : RandomSubset T where
  law W := open Classical in ∑ U ∈ S.powerset, if f U = W then 𝒢.law U else 0
  nonneg W := sum_nonneg fun U _ => by split_ifs; exacts [𝒢.nonneg U, le_rfl]
  sum_eq_one := by simpa [𝒢.sum_eq_one] using sum_image_mul 𝒢.law f hf fun _ => 1

theorem expect_mapSet (𝒢 : RandomSubset S) (f : Finset X → Finset Y) (hf : ∀ U ⊆ S, f U ⊆ T) (F : Finset Y → ℝ) :
    (mapSet 𝒢 f hf).expect F = 𝒢.expect fun U => F (f U) := by
  unfold mapSet
  exact sum_image_mul 𝒢.law f hf F

/-- Bounds of means that hold up to every error hold for one random subset. -/
theorem exists_expect_le {κ : Type*} (F : κ → Finset X → ℝ) (c : κ → ℝ) (h : ∀ δ : ℝ, 0 < δ → ∃ 𝒢 : RandomSubset S, ∀ k, 𝒢.expect (F k) ≤ c k + δ) :
    ∃ 𝒢 : RandomSubset S, ∀ k, 𝒢.expect (F k) ≤ c k := by
  classical
  choose 𝒢 h𝒢 using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  let w (n : ℕ) (U : S.powerset) : ℝ := (𝒢 n).law U
  have hw1 (n : ℕ) : ∑ U, w n U = 1 := (sum_coe_sort S.powerset (𝒢 n).law).trans (𝒢 n).sum_eq_one
  have hw (n : ℕ) : w n ∈ Set.univ.pi fun _ : S.powerset => Set.Icc (0 : ℝ) 1 := fun U _ =>
    ⟨(𝒢 n).nonneg U, (single_le_sum (f := w n) (fun U _ => (𝒢 n).nonneg U) (mem_univ U)).trans_eq (hw1 n)⟩
  obtain ⟨a, ha0, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hw
  have ha1 : ∑ U, a U = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum univ fun U _ => tendsto_pi_nhds.1 hlim U) ?_
    simp only [Function.comp_apply, hw1]
    exact tendsto_const_nhds
  let law (U : Finset X) : ℝ := if hU : U ∈ S.powerset then a ⟨U, hU⟩ else 0
  have hlaw (U : S.powerset) : law U = a U := by simp [law, mem_powerset.1 U.2]
  refine ⟨⟨law, fun U => ?_, ?_⟩, fun k => ?_⟩
  · simp only [law]
    split_ifs
    exacts [(ha0 _ (Set.mem_univ _)).1, le_rfl]
  · rw [← sum_coe_sort, ← ha1]
    exact sum_congr rfl fun U _ => hlaw U
  · have e1 : Tendsto (fun n => (𝒢 (φ n)).expect (F k)) atTop (𝓝 (∑ U : S.powerset, a U * F k U)) := by
      have (n : ℕ) : (𝒢 (φ n)).expect (F k) = ∑ U : S.powerset, w (φ n) U * F k U :=
        (sum_coe_sort S.powerset fun U => (𝒢 (φ n)).law U * F k U).symm
      simp only [this]
      exact tendsto_finsetSum _ fun U _ => ((tendsto_pi_nhds.1 hlim U).mul_const _)
    have e2 : Tendsto (fun n => c k + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (c k + 0)) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).const_add _
    rw [add_zero] at e2
    refine le_of_eq_of_le ?_ (le_of_tendsto_of_tendsto' e1 e2 fun n => h𝒢 (φ n) k)
    change ∑ U ∈ S.powerset, law U * F k U = _
    rw [← sum_coe_sort]
    exact sum_congr rfl fun U _ => by rw [hlaw U]

section Inter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of the values `f` of independent random sets. -/
private noncomputable def jointLaw (H : ι → RandomSubset S) (f : ι → Finset X) : ℝ := ∏ i, (H i).law (f i)

private theorem sum_jointLaw_mul (H : ι → RandomSubset S) (φ : ι → Finset X → ℝ) :
    ∑ f ∈ Fintype.piFinset fun _ : ι => S.powerset, jointLaw H f * ∏ i, φ i (f i) = ∏ i, (H i).expect (φ i) := by
  simp only [RandomSubset.expect, prod_univ_sum, jointLaw, prod_mul_distrib]

private theorem sum_jointLaw_one (H : ι → RandomSubset S) (i : ι) (φ : Finset X → ℝ) :
    ∑ f ∈ Fintype.piFinset fun _ : ι => S.powerset, jointLaw H f * φ (f i) = (H i).expect φ := by
  have h := sum_jointLaw_mul H fun j => if j = i then φ else fun _ => 1
  have e1 (f : ι → Finset X) : ∏ j, (if j = i then φ else fun _ => 1) (f j) = φ (f i) := by
    rw [prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have e2 : ∏ j, (H j).expect (if j = i then φ else fun _ => 1) = (H i).expect φ := by
    rw [prod_eq_single i (fun j _ hj => by simp [hj, RandomSubset.expect_const]) (by simp)]
    simp
  simpa only [e1, e2] using h

private theorem sum_jointLaw_two (H : ι → RandomSubset S) {i j : ι} (hij : i ≠ j) (φ ψ : Finset X → ℝ) :
    ∑ f ∈ Fintype.piFinset fun _ : ι => S.powerset, jointLaw H f * (φ (f i) * ψ (f j)) = (H i).expect φ * (H j).expect ψ := by
  have h := sum_jointLaw_mul H fun k => if k = i then φ else if k = j then ψ else fun _ => 1
  have e1 (f : ι → Finset X) : ∏ k, (if k = i then φ else if k = j then ψ else fun _ => 1) (f k) = φ (f i) * ψ (f j) := by
    rw [prod_eq_mul i j hij (fun k _ hk => by simp [hk.1, hk.2]) (by simp) (by simp)]
    simp [hij.symm]
  have e2 : ∏ k, (H k).expect (if k = i then φ else if k = j then ψ else fun _ => 1) = (H i).expect φ * (H j).expect ψ := by
    rw [prod_eq_mul i j hij (fun k _ hk => by simp [hk.1, hk.2, RandomSubset.expect_const]) (by simp) (by simp)]
    simp [hij.symm]
  simpa only [e1, e2] using h

/-- **The intersection of independent random subsets.** `F` is a function that increases with the set. If `y` is missing in the intersection, it is missing in one of the sets, and then `F` is
compared with its value at another set, which is independent (line 1609). -/
theorem exists_inter (H : ι → RandomSubset S) :
    open Classical in
    ∃ 𝒮 : RandomSubset S,
      (∀ y ∈ S, 𝒮.prob (fun U => y ∉ U) ≤ ∑ i, (H i).prob fun U => y ∉ U) ∧
      ∀ F : Finset X → ℝ, (∀ U V, U ⊆ V → V ⊆ S → F U ≤ F V) →
        (∀ i, 𝒮.expect F ≤ (H i).expect F) ∧
        ((∀ U ⊆ S, 0 ≤ F U) → ∀ y ∈ S, ∀ σ : ι → ι, (∀ i, σ i ≠ i) →
          𝒮.expect (fun U => if y ∈ U then 0 else F U) ≤ ∑ i, (H i).prob (fun U => y ∉ U) * (H (σ i)).expect F) := by
  classical
  let I (f : ι → Finset X) : Finset X := S.filter fun x => ∀ i, x ∈ f i
  have hI (f : ι → Finset X) (i : ι) : I f ⊆ f i := fun x hx => (mem_filter.1 hx).2 i
  have hw (f : ι → Finset X) : 0 ≤ jointLaw H f := prod_nonneg fun i _ => (H i).nonneg _
  have hP {f : ι → Finset X} (hf : f ∈ Fintype.piFinset fun _ : ι => S.powerset) (i : ι) : f i ⊆ S := mem_powerset.1 (Fintype.mem_piFinset.1 hf i)
  have key (F : Finset X → ℝ) : ∑ W ∈ S.powerset, (∑ f ∈ Fintype.piFinset fun _ : ι => S.powerset, if I f = W then jointLaw H f else 0) * F W =
      ∑ f ∈ Fintype.piFinset fun _ : ι => S.powerset, jointLaw H f * F (I f) := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_powerset.2 (filter_subset _ _))]
  have hone : ∑ f ∈ Fintype.piFinset fun _ : ι => S.powerset, jointLaw H f = 1 := by
    have h := sum_jointLaw_mul H fun _ _ => 1
    simpa only [prod_const_one, mul_one, RandomSubset.expect_const] using h
  have hmiss {f : ι → Finset X} {y : X} (hy : y ∈ S) (hyf : y ∉ I f) : ∃ i, y ∉ f i := by
    by_contra hc
    push Not at hc
    exact hyf (mem_filter.2 ⟨hy, hc⟩)
  refine ⟨⟨fun W => ∑ f ∈ Fintype.piFinset fun _ : ι => S.powerset, if I f = W then jointLaw H f else 0, fun W => sum_nonneg fun f _ => ?_, ?_⟩, fun y hy => ?_, fun F hF => ⟨fun i => ?_, fun hF0 y hy σ hσ => ?_⟩⟩
  · split_ifs; exacts [hw f, le_rfl]
  · simpa [hone] using key fun _ => 1
  · refine (key _).trans_le ?_
    simp only [prob_not_mem, ← sum_jointLaw_one H]
    rw [sum_comm]
    refine sum_le_sum fun f _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw f)
    by_cases h : y ∈ I f
    · rw [ite_eq_right (not_not.2 h)]
      exact sum_nonneg fun i _ => by split_ifs <;> norm_num
    · obtain ⟨i, hi⟩ := hmiss hy h
      rw [ite_eq_left h]
      exact (ite_eq_right hi).ge.trans (single_le_sum (f := fun i => if y ∈ f i then (0 : ℝ) else 1) (fun i _ => by split_ifs <;> norm_num) (mem_univ i))
  · refine (key _).trans_le ?_
    rw [← sum_jointLaw_one H i]
    exact sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hF _ _ (hI f i) (hP hf i)) (hw f)
  · refine (key _).trans_le ?_
    simp only [prob_not_mem, ← sum_jointLaw_two H (hσ _).symm]
    rw [sum_comm]
    refine sum_le_sum fun f hf => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw f)
    have h0 (i : ι) : 0 ≤ (if y ∈ f i then (0 : ℝ) else 1) * F (f (σ i)) := mul_nonneg (by split_ifs <;> norm_num) (hF0 _ (hP hf _))
    by_cases h : y ∈ I f
    · rw [ite_eq_left h]
      exact sum_nonneg fun i _ => h0 i
    · obtain ⟨i, hi⟩ := hmiss hy h
      rw [ite_eq_right h]
      refine le_trans ?_ (single_le_sum (fun i _ => h0 i) (mem_univ i))
      rw [ite_eq_right hi, one_mul]
      exact hF _ _ (hI f _) (hP hf _)

end Inter

end Phi44Eps.Proofs.CubeSet
