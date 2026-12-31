module

public import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Split
import Phi44Eps.Proofs.S6.TwoCurrents.SplitSum

/-!
# Two sources outside a cluster

Paper, proof of Lemma 6.4, line 1239: "Outside `𝒞` the pairs counted in `t₁` have the sources `∅` and `{w,w'}`. Compared with pairs without these two sources, their weight
has the additional factor `G^𝒞(w,w')`." Here `𝒞` is the cluster of `u` in `k + k'`.

Only one of the two currents carries the sources `w`, `w'`, so the other one is held fixed (`tsum_outside_fixed`), and the sum over the values of `𝒞` is finite
(`pairSum_outside`).
-/

public section

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

private theorem summable_cluster (hJ : J.IsSymm) (l : Current V) (u : V) (A U : Finset V) :
    Summable fun k : Current V => if k.sources = A ∧ (k + l).cluster u = U then k.weight J else 0 := by
  refine Summable.of_norm_bounded (summable_abs_weight hJ) fun k => ?_
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact abs_nonneg _

private theorem signTwoPointOff_of_notMem {U : Finset V} {w w' : V} (hw : w ∈ Uᶜ) (hw' : w' ∈ Uᶜ) :
    signTwoPointOff J U w w' = signTwoPoint (fun a b : ↥Uᶜ => J a b) ⟨w, hw⟩ ⟨w', hw'⟩ := dite_eq_left ⟨hw, hw'⟩

theorem signTwoPointOff_of_mem {U : Finset V} {w w' : V} (h : w ∈ U ∨ w' ∈ U) : signTwoPointOff J U w w' = 0 :=
  dite_eq_right fun hc => h.elim (mem_compl.1 hc.1) (mem_compl.1 hc.2)

/-- The factor `G^U(w,w')` for one current, if the cluster has the value `U`. -/
private theorem tsum_outside_fixed (hJ : J.IsSymm) (l : Current V) (u : V) {A U : Finset V} (hA : A ⊆ U) {w w' : V} (hw : w ∉ U) (hw' : w' ∉ U) :
    (∑' k : Current V, if k.sources = A ∆ oddSites ![w, w'] ∧ (k + l).cluster u = U then k.weight J else 0) =
      signTwoPointOff J U w w' * ∑' k : Current V, if k.sources = A ∧ (k + l).cluster u = U then k.weight J else 0 := by
  let J' : Matrix ↥Uᶜ ↥Uᶜ ℝ := fun a b => J a b
  have hJ' : J'.IsSymm := Matrix.IsSymm.ext fun a b => hJ.apply a.1 b.1
  let g (k : Current V) : ℝ := if k.sources = A ∧ (k + l).cluster u = U then k.weight J else 0
  let h (T : Finset ↥Uᶜ) (b : Current ↥Uᶜ) : ℝ := if b.sources = T then b.weight J' else 0
  have key (B : Finset V) (T : Finset ↥Uᶜ) (hAB : ∀ x ∈ U, x ∈ B ↔ x ∈ A) (hTB : ∀ x : ↥Uᶜ, x.1 ∈ B ↔ x ∈ T) (k : Current V) :
      (if k.sources = B ∧ (k + l).cluster u = U then k.weight J else 0) = g (inner U k) * h T (outer U k) := by
    by_cases hc : (k + l).cluster u = U
    · have hs := sources_eq_iff (closed_of_cluster hc) hA hAB hTB
      simp only [g, h, cluster_inner_iff, hc, and_true, hs]
      by_cases h₁ : (inner U k).sources = A <;> by_cases h₂ : (outer U k).sources = T <;> simp [h₁, h₂, weight_eq J U k, J']
    · simp [g, cluster_inner_iff, hc]
  obtain ⟨c, hc⟩ := exists_tsum_split U g
  have total (B : Finset V) (T : Finset ↥Uᶜ) (hAB : ∀ x ∈ U, x ∈ B ↔ x ∈ A) (hTB : ∀ x : ↥Uᶜ, x.1 ∈ B ↔ x ∈ T) :
      (∑' k : Current V, if k.sources = B ∧ (k + l).cluster u = U then k.weight J else 0) = c * currentSum J' T := by
    have hs := summable_cluster hJ l u B U
    simp only [key B T hAB hTB] at hs ⊢
    exact hc (h T) hs
  have hS (x : V) (hx : x ∈ U) : x ∉ oddSites ![w, w'] := by
    rw [mem_oddSites_pair, not_not]
    exact iff_of_false (fun h => hw (h ▸ hx)) fun h => hw' (h ▸ hx)
  rw [total _ (oddSites ![⟨w, mem_compl.2 hw⟩, ⟨w', mem_compl.2 hw'⟩]) (fun x hx => ?_) (fun x => ?_), total A ∅ (fun _ _ => Iff.rfl) fun x => ?_,
    signTwoPointOff_of_notMem (mem_compl.2 hw) (mem_compl.2 hw'), signTwoPoint_eq hJ', currentPartition_eq]
  · have := (currentPartition_pos hJ').ne'
    rw [currentPartition_eq] at this
    rw [mul_left_comm, div_mul_cancel₀ _ this]
  · exact iff_of_false (fun h => mem_compl.1 x.2 (hA h)) (notMem_empty _)
  · rw [mem_symmDiff]
    have := hS x hx
    tauto
  · have hx : x.1 ∉ A := fun h => mem_compl.1 x.2 (hA h)
    rw [mem_symmDiff, mem_oddSites_pair, mem_oddSites_pair]
    simp only [hx, false_and, not_false_eq_true, and_true, false_or, Subtype.ext_iff]

open Classical in
/-- The factor `G^𝒞(w,w')` for one current, with a function of the cluster. -/
private theorem tsum_outside (hJ : J.IsSymm) (l : Current V) (u w w' : V) (A : Finset V) (H : Finset V → ℝ) :
    (∑' k : Current V, if k.sources = A ∆ oddSites ![w, w'] then
        k.weight J * (if A ⊆ (k + l).cluster u ∧ w ∉ (k + l).cluster u ∧ w' ∉ (k + l).cluster u then H ((k + l).cluster u) else 0) else 0) =
      ∑' k : Current V, if k.sources = A then
        k.weight J * (if A ⊆ (k + l).cluster u then signTwoPointOff J ((k + l).cluster u) w w' * H ((k + l).cluster u) else 0) else 0 := by
  have h₁ (k : Current V) : (if k.sources = A ∆ oddSites ![w, w'] then
        k.weight J * (if A ⊆ (k + l).cluster u ∧ w ∉ (k + l).cluster u ∧ w' ∉ (k + l).cluster u then H ((k + l).cluster u) else 0) else 0) =
      ∑ U : Finset V, (if A ⊆ U ∧ w ∉ U ∧ w' ∉ U then H U else 0) *
        if k.sources = A ∆ oddSites ![w, w'] ∧ (k + l).cluster u = U then k.weight J else 0 := by
    rw [sum_eq_single ((k + l).cluster u) (fun U _ hU => mul_eq_zero_of_right _ (ite_eq_right fun h => hU h.2.symm)) fun h => absurd (mem_univ _) h]
    by_cases h : k.sources = A ∆ oddSites ![w, w'] <;> simp [h, mul_comm]
  have h₂ (k : Current V) : (if k.sources = A then
        k.weight J * (if A ⊆ (k + l).cluster u then signTwoPointOff J ((k + l).cluster u) w w' * H ((k + l).cluster u) else 0) else 0) =
      ∑ U : Finset V, (if A ⊆ U then signTwoPointOff J U w w' * H U else 0) *
        if k.sources = A ∧ (k + l).cluster u = U then k.weight J else 0 := by
    rw [sum_eq_single ((k + l).cluster u) (fun U _ hU => mul_eq_zero_of_right _ (ite_eq_right fun h => hU h.2.symm)) fun h => absurd (mem_univ _) h]
    by_cases h : k.sources = A <;> simp [h, mul_comm]
  rw [tsum_congr h₁, tsum_congr h₂, Summable.tsum_finsetSum fun U _ => (summable_cluster hJ l u _ U).mul_left _,
    Summable.tsum_finsetSum fun U _ => (summable_cluster hJ l u _ U).mul_left _]
  refine sum_congr rfl fun U _ => ?_
  rw [tsum_mul_left, tsum_mul_left]
  by_cases hA : A ⊆ U
  · by_cases hw : w ∈ U ∨ w' ∈ U
    · rw [signTwoPointOff_of_mem hw, ite_eq_right fun h => hw.elim h.2.1 h.2.2]
      simp
    · obtain ⟨h, h'⟩ := not_or.1 hw
      rw [tsum_outside_fixed hJ l u hA h h', ite_eq_left ⟨hA, h, h'⟩, ite_eq_left hA]
      ring
  · rw [ite_eq_right fun h => hA h.1, ite_eq_right hA, zero_mul, zero_mul]

/-- A function of a finite type is bounded. -/
theorem bounded_of_finite {α β γ : Type*} [Finite γ] (H : γ → ℝ) (f : α → β → γ) : ∃ C, ∀ a b, |H (f a b)| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun c => |H c|).bddAbove
  exact ⟨C, fun a b => hC ⟨_, rfl⟩⟩

open Classical in
/-- **Two sources outside the cluster of `u`** give the factor `G^𝒞(w,w')` (line 1239). -/
theorem pairSum_outside (hJ : J.IsSymm) (u w w' : V) (A B : Finset V) (H : Finset V → ℝ) :
    pairSum J B (A ∆ oddSites ![w, w']) (fun k k' => if A ⊆ (k + k').cluster u ∧ w ∉ (k + k').cluster u ∧ w' ∉ (k + k').cluster u then
        H ((k + k').cluster u) else 0) =
      pairSum J B A fun k k' => if A ⊆ (k + k').cluster u then signTwoPointOff J ((k + k').cluster u) w w' * H ((k + k').cluster u) else 0 := by
  rw [pairSum_eq_tsum_tsum hJ _ _ (bounded_of_finite (fun U : Finset V => if A ⊆ U ∧ w ∉ U ∧ w' ∉ U then H U else 0) fun k k' => (k + k').cluster u),
    pairSum_eq_tsum_tsum hJ _ _ (bounded_of_finite (fun U : Finset V => if A ⊆ U then signTwoPointOff J U w w' * H U else 0) fun k k' => (k + k').cluster u)]
  refine tsum_congr fun k => congrArg _ ?_
  simp only [add_comm k]
  exact tsum_outside hJ k u w w' A H

end Phi44Eps.Proofs.TwoCurrents
