module

public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The upper bound for the covariance of products of signs

Paper `paper/phi44eps.tex`, lines 800–802. Let `A` and `B` be the sources of the two products, and let `F(m) = 1` if every cluster of `m` contains an even number of points
of `A`, and `F(m) = 0` otherwise. By the switching lemma with `S = A` the pairs with `F(k + k') = 1` give the product of the moments. In the others some cluster contains
sites `x_i` and `y_j`, and the switching lemma with `S = {x_i, y_j}` gives the bound.
-/

public section

open Finset MeasureTheory
open scoped symmDiff ENNReal

namespace Phi44Eps.Proofs.Lebowitz

open TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem ind_symmDiff (A B : Finset V) (v : V) :
    (if v ∈ A ∆ B then (1 : ZMod 2) else 0) = (if v ∈ A then 1 else 0) + if v ∈ B then 1 else 0 := by
  by_cases h : v ∈ A <;> by_cases h' : v ∈ B <;> simp only [mem_symmDiff, h, h', ite_true, ite_false] <;> decide

omit [Fintype V] in
private theorem ind_inj {A B : Finset V} (h : ∀ v, (if v ∈ A then (1 : ZMod 2) else 0) = if v ∈ B then 1 else 0) : A = B := by
  ext v
  have := h v
  by_cases h1 : v ∈ A <;> by_cases h2 : v ∈ B <;> simp_all

private theorem oddSites_sum {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → V) (y : κ → V) :
    oddSites (Sum.elim x y) = oddSites x ∆ oddSites y :=
  ind_inj fun v => by
    rw [ind_symmDiff, cast_oddSites, cast_oddSites, cast_oddSites, Fintype.sum_sum_type]
    rfl

/-- The sources after `x_i` and `y_j` are left out. -/
private theorem oddSites_erase {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (x : ι → V) (y : κ → V) (i : ι) (j : κ) :
    (oddSites fun a : (univ.erase i : Finset ι) => x a) ∆ (oddSites fun a : (univ.erase j : Finset κ) => y a) =
      (oddSites x ∆ oddSites y) ∆ oddSites ![x i, y j] := by
  refine ind_inj fun v => ?_
  have h1 := add_sum_erase univ (fun a => if x a = v then (1 : ZMod 2) else 0) (mem_univ i)
  have h2 := add_sum_erase univ (fun a => if y a = v then (1 : ZMod 2) else 0) (mem_univ j)
  have h3 : _ = (if x i = v then (1 : ZMod 2) else 0) + if y j = v then 1 else 0 := (cast_oddSites ![x i, y j] v).trans (Fin.sum_univ_two _)
  simp only [ind_symmDiff, h3, cast_oddSites]
  rw [← h1, ← h2, sum_coe_sort (univ.erase i) fun a => if x a = v then (1 : ZMod 2) else 0,
    sum_coe_sort (univ.erase j) fun a => if y a = v then (1 : ZMod 2) else 0]
  linear_combination (-1 : ZMod 2) * CharTwo.add_self_eq_zero (if x i = v then (1 : ZMod 2) else 0) -
    CharTwo.add_self_eq_zero (if y j = v then (1 : ZMod 2) else 0)

/-- Every cluster contains an even number of points of the family iff the sums of the indicators vanish. -/
private theorem evenOnClusters_iff {ι : Type} [Fintype ι] (m : Current V) (x : ι → V) :
    m.EvenOnClusters (oddSites x) ↔ ∀ v, ∑ i, (if x i ∈ m.cluster v then (1 : ZMod 2) else 0) = 0 := by
  refine forall_congr' fun v => ?_
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h : ((m.cluster v ∩ oddSites x).card : ZMod 2) = ∑ i, if x i ∈ m.cluster v then (1 : ZMod 2) else 0 := by
    rw [← filter_mem_eq_inter, natCast_card_filter]
    simp only [cast_oddSites]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_ite_eq]
  rw [h]

private theorem evenOnClusters_of_sources {ι : Type} [Fintype ι] {k : Current V} (k' : Current V) {x : ι → V} (h : k.sources = oddSites x) :
    (k + k').EvenOnClusters (oddSites x) := by
  rw [evenOnClusters_iff]
  intro v
  refine Eq.trans ?_ (sum_degree_eq_zero k ((k + k').cluster v) fun a b hab ha =>
    mem_cluster_trans ha (mem_cluster_add_left (mem_cluster.2 hab.reachable)))
  simp only [cast_degree, h, cast_oddSites]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm
  rw [sum_ite_eq]

/-- If a cluster contains an odd number of the `x_i`, then some cluster contains some `x_i` and some `y_j`. -/
private theorem exists_common_cluster {ι κ : Type} [Fintype ι] [Fintype κ] {m : Current V} {x : ι → V} {y : κ → V}
    (hm : m.sources = oddSites x ∆ oddSites y) (h : ¬ m.EvenOnClusters (oddSites x)) : ∃ i j, y j ∈ m.cluster (x i) := by
  rw [evenOnClusters_iff, not_forall] at h
  obtain ⟨v, hv⟩ := h
  rw [← oddSites_sum] at hm
  have h0 : (∑ i, if x i ∈ m.cluster v then (1 : ZMod 2) else 0) + ∑ j, (if y j ∈ m.cluster v then (1 : ZMod 2) else 0) = 0 :=
    (Fintype.sum_sum_type _).symm.trans (sum_mem_cluster m hm v)
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hv
  have hv' : ∑ j, (if y j ∈ m.cluster v then (1 : ZMod 2) else 0) ≠ 0 := fun h => hv (by rwa [h, add_zero] at h0)
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hv'
  have hi' : x i ∈ m.cluster v := by by_contra hc; exact hi (ite_eq_right hc)
  have hj' : y j ∈ m.cluster v := by by_contra hc; exact hj (ite_eq_right hc)
  exact ⟨i, j, mem_cluster_trans (mem_cluster_comm.1 hi') hj'⟩

variable {J : Matrix V V ℝ}

open Classical in
/-- The pairs for which every cluster contains an even number of points of `A` give the product of the moments. -/
private theorem pairSum_even (hJ : J.IsSymm) {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → V) (y : κ → V) :
    pairSum J (oddSites x ∆ oddSites y) ∅ (fun k k' => if (k + k').EvenOnClusters (oddSites x) then 1 else 0) =
      currentSum J (oddSites x) * currentSum J (oddSites y) := by
  have h := pairSum_switch hJ (oddSites x) (oddSites y) (oddSites x) (F := fun m => if m.EvenOnClusters (oddSites x) then 1 else 0)
    ⟨1, fun m => by split_ifs <;> simp⟩ fun m _ h0 => by by_contra hc; exact h0 (ite_eq_right hc)
  rw [symmDiff_self, bot_eq_empty, pairSum_swap J ∅] at h
  have hs : (fun k k' : Current V => if (k' + k).EvenOnClusters (oddSites x) then (1 : ℝ) else 0) =
      fun k k' => if (k + k').EvenOnClusters (oddSites x) then 1 else 0 := by
    funext k k'
    rw [add_comm]
  rw [hs] at h
  rw [symmDiff_comm (oddSites x), ← h, pairSum_congr J (F' := fun _ _ => 1) fun k k' hk _ => ?_, pairSum_const hJ, one_mul]
  exact ite_eq_left (evenOnClusters_of_sources k' hk)

open Classical in
/-- The pairs for which `v` is in the cluster of `u`. -/
private theorem pairSum_mem (hJ : J.IsSymm) (A : Finset V) (u v : V) :
    pairSum J A ∅ (fun k k' => if v ∈ (k + k').cluster u then 1 else 0) =
      currentSum J (A ∆ oddSites ![u, v]) * currentSum J (oddSites ![u, v]) := by
  rw [pairSum_switch hJ A ∅ (oddSites ![u, v]) (F := fun m => if v ∈ m.cluster u then 1 else 0) ⟨1, fun m => by split_ifs <;> simp⟩
    fun m _ h0 => evenOnClusters_pair (by by_contra hc; exact h0 (ite_eq_right hc)),
    show (∅ : Finset V) ∆ oddSites ![u, v] = oddSites ![u, v] from bot_symmDiff _,
    pairSum_congr J (F' := fun _ _ => 1) fun k k' _ hk' => ?_, pairSum_const hJ, one_mul]
  exact ite_eq_left (mem_cluster_add_right (mem_cluster_of_sources hk'))

/-- The bound for sums over currents. -/
private theorem currentSum_bound (hJ : IsFerromagnetic J) {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → V) (y : κ → V) :
    currentPartition J * currentSum J (oddSites x ∆ oddSites y) - currentSum J (oddSites x) * currentSum J (oddSites y) ≤
      ∑ i, ∑ j, currentSum J ((oddSites x ∆ oddSites y) ∆ oddSites ![x i, y j]) * currentSum J (oddSites ![x i, y j]) := by
  classical
  let F : Current V → Current V → ℝ := fun k k' => if (k + k').EvenOnClusters (oddSites x) then 1 else 0
  let H : ι × κ → Current V → Current V → ℝ := fun p k k' => if y p.2 ∈ (k + k').cluster (x p.1) then 1 else 0
  have hF : ∃ C, ∀ k k', |F k k'| ≤ C := ⟨1, fun k k' => by dsimp only [F]; split_ifs <;> simp⟩
  have hH : ∀ p, ∃ C, ∀ k k', |H p k k'| ≤ C := fun p => ⟨1, fun k k' => by dsimp only [H]; split_ifs <;> simp⟩
  have hsum : ∀ s : Finset (ι × κ), (∃ C, ∀ k k', |∑ p ∈ s, H p k k'| ≤ C) ∧
      pairSum J (oddSites x ∆ oddSites y) ∅ (fun k k' => ∑ p ∈ s, H p k k') = ∑ p ∈ s, pairSum J (oddSites x ∆ oddSites y) ∅ (H p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨0, fun _ _ => by simp⟩, by simp only [sum_empty]; rw [pairSum_const hJ.1, zero_mul]⟩
    | insert p s hp ih =>
      obtain ⟨⟨C, hC⟩, he⟩ := ih
      obtain ⟨D, hD⟩ := hH p
      simp only [sum_insert hp]
      exact ⟨⟨D + C, fun k k' => (abs_add_le _ _).trans (add_le_add (hD k k') (hC k k'))⟩, by
        rw [pairSum_add hJ.1 _ _ ⟨D, hD⟩ ⟨C, hC⟩, he]⟩
  have h1 : pairSum J (oddSites x ∆ oddSites y) ∅ (fun k k' => 1 - F k k') ≤
      pairSum J (oddSites x ∆ oddSites y) ∅ fun k k' => ∑ p, H p k k' := by
    obtain ⟨C, hC⟩ := (hsum univ).1
    refine (summable_pairTerm hJ.1 _ _ ⟨2, fun k k' => ?_⟩).tsum_le_tsum (fun p => ?_) (summable_pairTerm hJ.1 _ _ ⟨C, hC⟩)
    · dsimp only [F]; split_ifs <;> norm_num
    unfold pairTerm
    split_ifs with hp
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (weight_nonneg hJ _) (weight_nonneg hJ _))
      have h0 : ∀ q ∈ (univ : Finset (ι × κ)), 0 ≤ H q p.1 p.2 := fun q _ => by dsimp only [H]; split_ifs <;> norm_num
      by_cases he : (p.1 + p.2).EvenOnClusters (oddSites x)
      · simpa [F, he] using sum_nonneg h0
      · have hs : (p.1 + p.2).sources = oddSites x ∆ oddSites y := by
          rw [sources_add, hp.1, hp.2]
          exact symmDiff_bot _
        obtain ⟨i, j, hij⟩ := exists_common_cluster hs he
        calc 1 - F p.1 p.2 = H (i, j) p.1 p.2 := by simp [F, H, he, hij]
          _ ≤ _ := single_le_sum h0 (mem_univ (i, j))
    · exact le_rfl
  rw [pairSum_sub hJ.1 _ _ ⟨1, fun _ _ => by simp⟩ hF, pairSum_const hJ.1, (hsum univ).2, Fintype.sum_prod_type] at h1
  have h2 : pairSum J (oddSites x ∆ oddSites y) ∅ F = currentSum J (oddSites x) * currentSum J (oddSites y) := by
    convert pairSum_even hJ.1 x y
  have h3 (i : ι) (j : κ) : pairSum J (oddSites x ∆ oddSites y) ∅ (H (i, j)) =
      currentSum J ((oddSites x ∆ oddSites y) ∆ oddSites ![x i, y j]) * currentSum J (oddSites ![x i, y j]) := by
    convert pairSum_mem hJ.1 (oddSites x ∆ oddSites y) (x i) (y j)
  simp only [h2, h3, ← currentPartition_eq] at h1
  linarith

/-- **The upper bound in (e.ferro.cov) for signs** (lines 800–802). -/
theorem covarianceBound_signs (hJ : IsFerromagnetic J) : CovarianceBound (ferroLaw ⊤ 1 J 0) := by
  intro m n x y
  have := Signs.isProbabilityMeasure_ferroLaw_top 1 J 0
  have hZ := currentPartition_pos hJ.1
  have hx := ferroExpect_eq_currentSum hJ.1 x
  have hy := ferroExpect_eq_currentSum hJ.1 y
  have hxy := ferroExpect_eq_currentSum hJ.1 (Sum.elim x y)
  have hG (i : Fin m) (j : Fin n) := ferroExpect_eq_currentSum hJ.1 ![x i, y j]
  have hE (i : Fin m) (j : Fin n) := ferroExpect_eq_currentSum hJ.1
    (Sum.elim (fun a : (univ.erase i : Finset (Fin m)) => x a) fun a : (univ.erase j : Finset (Fin n)) => y a)
  have hb := currentSum_bound hJ x y
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, oddSites_sum, oddSites_erase, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ferroExpect] at hx hy hxy hG hE
  rw [ProbabilityTheory.covariance_eq_sub (by
      rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]; exact Signs.integrable_ferroLaw_top _ _ _ _) (by
      rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]; exact Signs.integrable_ferroLaw_top _ _ _ _)]
  simp only [Pi.mul_apply]
  rw [hx, hy, hxy]
  have hR (i : Fin m) (j : Fin n) : pairMoment (ferroLaw ⊤ 1 J 0) (x i) (y j) *
      ∫ φ, (∏ i' ∈ univ.erase i, φ (x i')) * ∏ j' ∈ univ.erase j, φ (y j') ∂ferroLaw ⊤ 1 J 0 =
      (currentSum J ((oddSites x ∆ oddSites y) ∆ oddSites ![x i, y j]) * currentSum J (oddSites ![x i, y j])) / currentPartition J ^ 2 := by
    have h := hE i j
    simp only [fun φ : V → ℝ => prod_coe_sort (univ.erase i) fun a => φ (x a),
      fun φ : V → ℝ => prod_coe_sort (univ.erase j) fun a => φ (y a)] at h
    rw [pairMoment, hG, h]
    field_simp
  simp only [hR, ← sum_div]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hb
  field_simp

end Phi44Eps.Proofs.Lebowitz
