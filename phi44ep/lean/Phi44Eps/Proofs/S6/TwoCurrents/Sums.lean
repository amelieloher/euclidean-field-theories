module

public import Phi44Eps.Defs.Core.Cumulant
public import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Cumulant
import Phi44Eps.Proofs.S6.TwoCurrents.Outside
import Phi44Eps.Proofs.S6.TwoCurrents.Parity

/-!
# Sums over two currents (paper, proof of Lemma 6.4, lines 1229–1247)

`𝒞` is the cluster of `u` in `k + k'`. The proof is the one of the paper, with sums over pairs of currents instead of the numbers `t`, `t₁`, `t₂`, `t₃`.

* `sum_mem`: (e.bubble.one), by the switching lemma with `S = {v,w}`.
* `sum_four`: (e.bubble.four). Four sources are in one cluster or in two clusters with two of them in each, so `1 = a + b + c - 2e` for the indicators `a`, `b`, `c` of
  the three pairings and `e` of one cluster; the switching lemma gives the sums of `a`, `b`, `c`.
* `sum_mem_mem`: the equality before (e.bubble.two), line 1241.
-/

public section

open Finset MeasureTheory
open scoped symmDiff

namespace Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

omit [Fintype V] [DecidableEq V] in
theorem bounded_ite {P : Current V → Prop} [∀ m, Decidable (P m)] : ∃ C, ∀ m : Current V, |if P m then (1 : ℝ) else 0| ≤ C :=
  ⟨1, fun m => by split_ifs <;> simp⟩

omit [Fintype V] [DecidableEq V] in
theorem bounded_ite₂ (P : Current V → Prop) [∀ m, Decidable (P m)] : ∃ C, ∀ k k' : Current V, |if P (k + k') then (1 : ℝ) else 0| ≤ C :=
  ⟨1, fun k k' => by split_ifs <;> simp⟩

theorem mem_of_ite_ne {P : Prop} [Decidable P] (h : (if P then (1 : ℝ) else 0) ≠ 0) : P := by
  by_contra hP
  exact h (ite_eq_right hP)

theorem symmDiff_empty' (A : Finset V) : A ∆ ∅ = A := symmDiff_bot A

theorem empty_symmDiff' (A : Finset V) : ∅ ∆ A = A := bot_symmDiff A

theorem sources_add_empty {k k' : Current V} {A : Finset V} (h : k.sources = A) (h' : k'.sources = ∅) : (k + k').sources = A := by
  rw [sources_add, h, h', symmDiff_empty']

open Classical in
theorem sum_mem (hJ : J.IsSymm) (u v w : V) :
    pairSum J (oddSites ![u, v]) ∅ (fun k k' => if w ∈ (k + k').cluster u then 1 else 0) =
      currentSum J (oddSites ![u, w]) * currentSum J (oddSites ![w, v]) := by
  rw [pairSum_switch hJ _ _ (oddSites ![v, w]) (F := fun m => if w ∈ m.cluster u then 1 else 0) bounded_ite fun m hm h0 => ?_,
    oddSites_symmDiff_cancel, empty_symmDiff', pairSum_congr J (F' := fun _ _ => 1) fun k k' hk _ => ?_, pairSum_const hJ, one_mul, oddSites_comm v w]
  · exact ite_eq_left (mem_cluster_add_left (mem_cluster_of_sources hk))
  · rw [symmDiff_empty'] at hm
    exact evenOnClusters_pair (mem_cluster_trans (mem_cluster_comm.1 (mem_cluster_of_sources hm)) (mem_of_ite_ne h0))

open Classical in
/-- The sum over the pairs with four sources in one current for which `b` is in the cluster of `a`, and `d` in the cluster of `c`. -/
theorem sum_pairing (hJ : J.IsSymm) (a b c d : V) {D : Finset V} (hD : oddSites ![a, b] ∆ oddSites ![c, d] = D) :
    pairSum J D ∅ (fun k k' => if b ∈ (k + k').cluster a ∧ d ∈ (k + k').cluster c then 1 else 0) =
      currentSum J (oddSites ![a, b]) * currentSum J (oddSites ![c, d]) := by
  have h := pairSum_switch hJ (oddSites ![a, b]) (oddSites ![c, d]) (oddSites ![c, d]) (F := fun m => if b ∈ m.cluster a ∧ d ∈ m.cluster c then 1 else 0)
    bounded_ite fun m _ h0 => evenOnClusters_pair (mem_of_ite_ne h0).2
  rw [hD, symmDiff_self, bot_eq_empty] at h
  rw [← h, pairSum_congr J (F' := fun _ _ => 1) fun k k' hk hk' => ?_, pairSum_const hJ, one_mul]
  exact ite_eq_left ⟨mem_cluster_add_left (mem_cluster_of_sources hk), mem_cluster_add_right (mem_cluster_of_sources hk')⟩

theorem symmDiff_pairs₂ (u v w w' : V) : oddSites ![u, w] ∆ oddSites ![v, w'] = oddSites ![u, v, w, w'] := by
  rw [← oddSites_symmDiff]
  ext x
  simp only [mem_symmDiff, mem_oddSites_pair]
  tauto

theorem symmDiff_pairs₃ (u v w w' : V) : oddSites ![u, w'] ∆ oddSites ![v, w] = oddSites ![u, v, w, w'] := by
  rw [← oddSites_symmDiff]
  ext x
  simp only [mem_symmDiff, mem_oddSites_pair]
  tauto

theorem bounded_off (J : Matrix V V ℝ) (u w w' : V) : ∃ C, ∀ k k' : Current V, |signTwoPointOff J ((k + k').cluster u) w w'| ≤ C :=
  bounded_of_finite (fun U => signTwoPointOff J U w w') fun k k' : Current V => (k + k').cluster u

open Classical in
/-- The contribution `t` of the pairs for which all four sites are in one cluster (lines 1231–1239). -/
theorem sum_one_cluster (hJ : J.IsSymm) (u v w w' : V) :
    pairSum J (oddSites ![u, v, w, w']) ∅ (fun k k' => if v ∈ (k + k').cluster u ∧ w ∈ (k + k').cluster u ∧ w' ∈ (k + k').cluster u then 1 else 0) =
      currentSum J (oddSites ![u, v]) * currentSum J (oddSites ![w, w']) -
        pairSum J (oddSites ![u, v]) ∅ fun k k' => signTwoPointOff J ((k + k').cluster u) w w' := by
  have h := pairSum_switch hJ (oddSites ![u, v]) (oddSites ![w, w']) (oddSites ![w, w'])
    (F := fun m => if v ∈ m.cluster u ∧ w ∈ m.cluster u ∧ w' ∈ m.cluster u then 1 else 0)
    bounded_ite fun m _ h0 => evenOnClusters_pair (mem_cluster_trans (mem_cluster_comm.1 (mem_of_ite_ne h0).2.1) (mem_of_ite_ne h0).2.2)
  rw [oddSites_symmDiff, symmDiff_self, bot_eq_empty] at h
  have h' := pairSum_outside hJ u w w' ∅ (oddSites ![u, v]) fun _ => 1
  simp only [empty_symmDiff', empty_subset, true_and, ite_true, mul_one] at h'
  rw [← h, ← h', ← one_mul (currentSum J _ * _), ← pairSum_const hJ, ← pairSum_sub hJ _ _ ⟨1, fun _ _ => by simp⟩
    (bounded_ite₂ fun m => w ∉ m.cluster u ∧ w' ∉ m.cluster u)]
  refine pairSum_congr J fun k k' hk hk' => ?_
  have hv : v ∈ (k + k').cluster u := mem_cluster_add_left (mem_cluster_of_sources hk)
  have hw : w' ∈ (k + k').cluster w := mem_cluster_add_right (mem_cluster_of_sources hk')
  have hiff : w ∈ (k + k').cluster u ↔ w' ∈ (k + k').cluster u :=
    ⟨fun h => mem_cluster_trans h hw, fun h => mem_cluster_trans h (mem_cluster_comm.1 hw)⟩
  by_cases hc : w' ∈ (k + k').cluster u <;> simp [hv, hiff, hc]

open Classical in
theorem indicator_identity {m : Current V} {u v w w' : V} (h : m.sources = oddSites ![u, v, w, w']) :
    (1 : ℝ) = (if v ∈ m.cluster u ∧ w' ∈ m.cluster w then 1 else 0) + (if w ∈ m.cluster u ∧ w' ∈ m.cluster v then 1 else 0) +
      (if w' ∈ m.cluster u ∧ w ∈ m.cluster v then 1 else 0) - 2 * if v ∈ m.cluster u ∧ w ∈ m.cluster u ∧ w' ∈ m.cluster u then 1 else 0 := by
  rcases four_sources h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · have a : w' ∈ m.cluster w := mem_cluster_trans (mem_cluster_comm.1 h₂) h₃
    have b : w' ∈ m.cluster v := mem_cluster_trans (mem_cluster_comm.1 h₁) h₃
    have c : w ∈ m.cluster v := mem_cluster_trans (mem_cluster_comm.1 h₁) h₂
    simp only [h₁, h₂, h₃, a, b, c, and_self, ite_true]
    norm_num
  all_goals simp [h₁, h₂, h₃, h₄]

/-- The sum over the currents with four sources (line 1235). -/
theorem sum_four (hJ : J.IsSymm) (u v w w' : V) :
    currentSum J (oddSites ![u, v, w, w']) * currentPartition J =
      currentSum J (oddSites ![u, v]) * currentSum J (oddSites ![w, w']) + currentSum J (oddSites ![u, w]) * currentSum J (oddSites ![v, w']) +
        currentSum J (oddSites ![u, w']) * currentSum J (oddSites ![v, w]) -
      2 * (currentSum J (oddSites ![u, v]) * currentSum J (oddSites ![w, w']) -
        pairSum J (oddSites ![u, v]) ∅ fun k k' => signTwoPointOff J ((k + k').cluster u) w w') := by
  classical
  have hb₁ := bounded_ite₂ fun m : Current V => v ∈ m.cluster u ∧ w' ∈ m.cluster w
  have hb₂ := bounded_ite₂ fun m : Current V => w ∈ m.cluster u ∧ w' ∈ m.cluster v
  have hb₃ := bounded_ite₂ fun m : Current V => w' ∈ m.cluster u ∧ w ∈ m.cluster v
  have hb₄ := bounded_ite₂ fun m : Current V => v ∈ m.cluster u ∧ w ∈ m.cluster u ∧ w' ∈ m.cluster u
  have add {F F' : Current V → Current V → ℝ} (h : ∃ C, ∀ k k', |F k k'| ≤ C) (h' : ∃ C, ∀ k k', |F' k k'| ≤ C) :
      ∃ C, ∀ k k', |F k k' + F' k k'| ≤ C := by
    obtain ⟨C, hC⟩ := h
    obtain ⟨C', hC'⟩ := h'
    exact ⟨C + C', fun k k' => (abs_add_le _ _).trans (add_le_add (hC k k') (hC' k k'))⟩
  have mul {F : Current V → Current V → ℝ} (h : ∃ C, ∀ k k', |F k k'| ≤ C) : ∃ C, ∀ k k', |2 * F k k'| ≤ C := by
    obtain ⟨C, hC⟩ := h
    exact ⟨2 * C, fun k k' => by rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (hC k k') zero_le_two⟩
  rw [← sum_one_cluster hJ, ← sum_pairing hJ u v w w' oddSites_symmDiff, ← sum_pairing hJ u w v w' (symmDiff_pairs₂ u v w w'),
    ← sum_pairing hJ u w' v w (symmDiff_pairs₃ u v w w'), ← pairSum_mul_left, ← pairSum_add hJ _ _ hb₁ hb₂, ← pairSum_add hJ _ _ (add hb₁ hb₂) hb₃,
    ← pairSum_sub hJ _ _ (add (add hb₁ hb₂) hb₃) (mul hb₄), currentPartition_eq, ← one_mul (currentSum J _ * _), ← pairSum_const hJ]
  exact pairSum_congr J fun k k' hk hk' => indicator_identity (sources_add_empty hk hk')

theorem expect_one (hJ : J.IsSymm) (u : V) : ∫ σ, σ u ∂signLaw J = 0 := by
  have h := ferroExpect_eq_currentSum hJ ![u]
  have h0 : currentSum J (oddSites ![u]) = 0 := by
    rw [currentSum, tsum_congr fun k : Current V => ite_eq_right (sources_ne_single k u), tsum_zero]
  rw [h0, zero_div] at h
  simpa only [Fin.prod_univ_one, Matrix.cons_val_zero, ferroExpect] using h

/-- The signed cumulant of four signs. -/
theorem cumulant_signs (hJ : J.IsSymm) (u v w w' : V) :
    signedCumulant (signLaw J) ![u, v, w, w'] = signTwoPoint J u v * signTwoPoint J w w' + signTwoPoint J u w * signTwoPoint J v w' +
      signTwoPoint J u w' * signTwoPoint J v w - currentSum J (oddSites ![u, v, w, w']) / currentPartition J := by
  rw [signedCumulant_four _ _ fun i => expect_one hJ _, ← ferroExpect_eq_currentSum hJ]
  rfl

theorem subset_cluster {m : Current V} {u v : V} (h : v ∈ m.cluster u) : oddSites ![u, v] ⊆ m.cluster u := fun x hx => by
  by_cases hu : u = x
  · exact hu ▸ m.self_mem_cluster u
  · by_cases hv : v = x
    · exact hv ▸ h
    · exact absurd (iff_of_false hu hv) (mem_oddSites_pair.1 hx)

/-- If the cluster of `w` and `w'` is not `𝒞`, two currents without sources outside `𝒞` connect them (line 1241). -/
theorem sum_other_cluster (hJ : J.IsSymm) (u v w w' : V) : open Classical in
    pairSum J (oddSites ![u, v]) ∅ (fun k k' => if w' ∈ (k + k').cluster w ∧ w ∉ (k + k').cluster u ∧ v ∈ (k + k').cluster u then 1 else 0) =
      pairSum J (oddSites ![u, v]) ∅ fun k k' => signTwoPointOff J ((k + k').cluster u) w w' ^ 2 := by
  classical
  have h₁ := pairSum_outside hJ u w w' ∅ (oddSites ![u, v, w, w']) fun U => if v ∈ U then 1 else 0
  have h₂ := pairSum_outside hJ u w w' (oddSites ![u, v]) ∅ fun U => signTwoPointOff J U w w'
  rw [oddSites_symmDiff, pairSum_swap, pairSum_swap J ∅ (oddSites ![u, v])] at h₂
  rw [pairSum_switch hJ _ _ (oddSites ![w, w']) (F := fun m => if w' ∈ m.cluster w ∧ w ∉ m.cluster u ∧ v ∈ m.cluster u then 1 else 0) bounded_ite
    fun m _ h0 => evenOnClusters_pair (mem_of_ite_ne h0).1, oddSites_symmDiff]
  refine (pairSum_congr J fun k k' _ hk' => ?_).trans (h₁.trans ((pairSum_congr J fun k k' _ _ => ?_).trans (h₂.trans (pairSum_congr J fun k k' hk _ => ?_))))
  · rw [empty_symmDiff'] at hk'
    have hw : w' ∈ (k + k').cluster w := mem_cluster_add_right (mem_cluster_of_sources hk')
    have hiff : w ∈ (k + k').cluster u ↔ w' ∈ (k + k').cluster u :=
      ⟨fun h => mem_cluster_trans h hw, fun h => mem_cluster_trans h (mem_cluster_comm.1 hw)⟩
    by_cases hc : w' ∈ (k + k').cluster u <;> simp [hw, hiff, hc]
  · rw [add_comm k' k, ite_eq_left (empty_subset _)]
    by_cases hv : v ∈ (k + k').cluster u
    · rw [ite_eq_left hv, mul_one]
      by_cases hc : w ∈ (k + k').cluster u ∨ w' ∈ (k + k').cluster u
      · rw [signTwoPointOff_of_mem hc, ite_eq_right fun h => hc.elim h.2.1 h.2.2]
      · exact (ite_eq_left ⟨subset_cluster hv, not_or.1 hc⟩).symm
    · rw [ite_eq_right hv, mul_zero, ite_eq_right]
      intro h
      refine hv (h.1 ?_)
      by_contra hn
      rw [mem_oddSites_pair, not_not] at hn
      exact hv (hn.2 rfl ▸ (k + k').self_mem_cluster u)
  · rw [add_comm k' k, ite_eq_left (subset_cluster (mem_cluster_add_left (mem_cluster_of_sources hk))), sq]

/-- The equality before (e.bubble.two), line 1241. -/
theorem sum_mem_mem (hJ : J.IsSymm) (u v w w' : V) : open Classical in
    pairSum J (oddSites ![u, v]) ∅ (fun k k' => if w ∈ (k + k').cluster u ∧ w' ∈ (k + k').cluster u then 1 else 0) =
      currentSum J (oddSites ![u, v, w, w']) * currentSum J (oddSites ![w, w']) -
        pairSum J (oddSites ![u, v]) ∅ fun k k' => signTwoPointOff J ((k + k').cluster u) w w' ^ 2 := by
  classical
  have h := pairSum_switch hJ (oddSites ![u, v]) ∅ (oddSites ![w, w']) (F := fun m => if w' ∈ m.cluster w then 1 else 0) bounded_ite
    fun m _ h0 => evenOnClusters_pair (mem_of_ite_ne h0)
  rw [oddSites_symmDiff, empty_symmDiff', pairSum_congr J (A := oddSites ![u, v, w, w']) (F' := fun _ _ => 1) fun k k' _ hk' =>
    ite_eq_left (mem_cluster_add_right (mem_cluster_of_sources hk')), pairSum_const hJ, one_mul] at h
  rw [← h, ← sum_other_cluster hJ, ← pairSum_sub hJ _ _ (bounded_ite₂ fun m => w' ∈ m.cluster w)
    (bounded_ite₂ fun m => w' ∈ m.cluster w ∧ w ∉ m.cluster u ∧ v ∈ m.cluster u)]
  refine pairSum_congr J fun k k' hk _ => ?_
  have hv : v ∈ (k + k').cluster u := mem_cluster_add_left (mem_cluster_of_sources hk)
  by_cases hw : w ∈ (k + k').cluster u
  · have hiff : w' ∈ (k + k').cluster u ↔ w' ∈ (k + k').cluster w :=
      ⟨fun h => mem_cluster_trans (mem_cluster_comm.1 hw) h, fun h => mem_cluster_trans hw h⟩
    simp [hw, hiff]
  · by_cases hc : w' ∈ (k + k').cluster w <;> simp [hw, hv, hc]

end Phi44Eps.Proofs.TwoCurrents
