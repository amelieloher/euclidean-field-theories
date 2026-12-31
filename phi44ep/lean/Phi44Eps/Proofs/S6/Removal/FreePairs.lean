module

public import Phi44Eps.Defs.S6.Signs
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Split
import Phi44Eps.Proofs.S6.TwoCurrents.SplitSum
import Mathlib.Tactic.FieldSimp

/-!
# Pairs of currents without sources, with different couplings (paper, Step 2 of the proof of Lemma 6.3, lines 1419–1430)

For a set `U` that does not meet `𝒯` let `A(K₁,K₂)` be the weight of the pairs of currents with the couplings `K₁`, `K₂` for which the cluster of `w` is `U`. If `J` is replaced
by the cut couplings in one of the currents, then only the part of this current outside `U` changes its weight, by a factor `z` that does not depend on the other current
(`exists_cluster_factor`). So `A(J,J')² = A(J,J) A(J',J')` (`sq_freePairs`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.SetRemoval

open _root_.Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

omit [Fintype V] in
theorem cutMatrix_isFerromagnetic (hJ : IsFerromagnetic J) (T : Finset V) : IsFerromagnetic (cutMatrix J T) := by
  refine ⟨Matrix.IsSymm.ext fun a b => ?_, fun a b hab => ?_⟩
  · simp only [cutMatrix, or_comm, hJ.1.apply a b]
  · unfold cutMatrix
    split_ifs
    · exact le_rfl
    · exact hJ.2 a b hab

/-- The weight of the pairs of currents without sources and with the couplings `K₁`, `K₂`, for which `k + k'` has the property `P`. -/
noncomputable def freePairs (K₁ K₂ : Matrix V V ℝ) (P : Current V → Prop) : ℝ :=
  open Classical in ∑' p : Current V × Current V, if p.1.sources = ∅ ∧ p.2.sources = ∅ ∧ P (p.1 + p.2) then p.1.weight K₁ * p.2.weight K₂ else 0

variable {K₁ K₂ : Matrix V V ℝ}

open Classical in
theorem summable_freePairs (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) (P : Current V → Prop) :
    Summable fun p : Current V × Current V => if p.1.sources = ∅ ∧ p.2.sources = ∅ ∧ P (p.1 + p.2) then p.1.weight K₁ * p.2.weight K₂ else 0 := by
  refine Summable.of_norm_bounded ((summable_abs_weight h₁).mul_of_nonneg (summable_abs_weight h₂) (fun _ => abs_nonneg _) fun _ => abs_nonneg _) fun p => ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul]
  · rw [norm_zero]; positivity

theorem freePairs_nonneg (h₁ : IsFerromagnetic K₁) (h₂ : IsFerromagnetic K₂) (P : Current V → Prop) : 0 ≤ freePairs K₁ K₂ P := by
  refine tsum_nonneg fun p => ?_
  split_ifs
  · exact mul_nonneg (weight_nonneg h₁ _) (weight_nonneg h₂ _)
  · exact le_rfl

open Classical in
private theorem freePairs_swap (K₁ K₂ : Matrix V V ℝ) (P : Current V → Prop) : freePairs K₁ K₂ P = freePairs K₂ K₁ P := by
  rw [freePairs, freePairs, ← (Equiv.prodComm _ _).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm p.2, mul_comm (p.2.weight K₁)]
  exact ite_congr (propext and_left_comm) (fun _ => rfl) fun _ => rfl

theorem freePairs_true (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) : freePairs K₁ K₂ (fun _ => True) = currentPartition K₁ * currentPartition K₂ := by
  rw [currentPartition, currentPartition, tsum_mul_tsum_of_summable_norm (summable_currentSum h₁ ∅).norm (summable_currentSum h₂ ∅).norm]
  refine tsum_congr fun p => ?_
  by_cases h : p.1.sources = ∅ <;> by_cases h' : p.2.sources = ∅ <;> simp [h, h']

theorem freePairs_add_not (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) (P : Current V → Prop) :
    freePairs K₁ K₂ P + freePairs K₁ K₂ (fun m => ¬ P m) = currentPartition K₁ * currentPartition K₂ := by
  rw [← freePairs_true h₁ h₂, freePairs, freePairs, ← (summable_freePairs h₁ h₂ P).tsum_add (summable_freePairs h₁ h₂ fun m => ¬ P m)]
  refine tsum_congr fun p => ?_
  by_cases h : P (p.1 + p.2) <;> simp [h]

/-- The pairs whose cluster does not meet `T`, sorted by the cluster. -/
theorem freePairs_disjoint (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) (T : Finset V) (w : V) :
    freePairs K₁ K₂ (fun m => Disjoint (m.cluster w) T) = ∑ U with Disjoint U T, freePairs K₁ K₂ fun m => m.cluster w = U := by
  simp only [freePairs]
  rw [← Summable.tsum_finsetSum fun U _ => summable_freePairs h₁ h₂ fun m => m.cluster w = U]
  refine tsum_congr fun p => ?_
  by_cases hd : Disjoint ((p.1 + p.2).cluster w) T
  · refine Eq.symm ((sum_eq_single_of_mem ((p.1 + p.2).cluster w) ?_ ?_).trans ?_)
    · rw [mem_filter]
      exact ⟨mem_univ _, hd⟩
    · intro U _ hU
      rw [ite_eq_right]
      exact fun h => hU h.2.2.symm
    · simp only [hd, and_true]
  · rw [ite_eq_right fun h => hd h.2.2]
    refine Eq.symm (sum_eq_zero fun U hU => ?_)
    rw [mem_filter] at hU
    rw [ite_eq_right]
    exact fun h => hd (h.2.2 ▸ hU.2)

/-- Inside a set that does not meet `T`, a current without edges to the outside has the same weight for the cut couplings. -/
private theorem weight_inner_cut (hJ : J.IsSymm) {T U : Finset V} (hU : Disjoint U T) {k : Current V} (hk : Closed U k) :
    (TwoCurrents.inner U k).weight (cutMatrix J T) = (TwoCurrents.inner U k).weight J := by
  refine prod_congr rfl fun e _ => ?_
  by_cases h0 : TwoCurrents.inner U k e = 0
  · rw [h0, pow_zero, pow_zero]
  have hm : Meets U e := by
    by_contra h
    exact h0 (ite_eq_right h)
  have hke : k e ≠ 0 := by
    rwa [TwoCurrents.inner, ite_eq_left hm] at h0
  have hall := hk e hke hm
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have ha := disjoint_left.1 hU (hall a (Sym2.mem_mk_left a b))
    have hb := disjoint_left.1 hU (hall b (Sym2.mem_mk_right a b))
    have hs : (cutMatrix J T).IsSymm := Matrix.IsSymm.ext fun a b => by simp only [cutMatrix, or_comm, hJ.apply a b]
    rw [bondCoupling_mk hJ, bondCoupling_mk hs, cutMatrix, ite_eq_right (not_or.2 ⟨ha, hb⟩)]

open Classical in
/-- Replacing the couplings of one current by the cut ones gives a factor that does not depend on the other current. -/
private theorem exists_cluster_factor (hJ : J.IsSymm) (T : Finset V) (w : V) {U : Finset V} (hU : Disjoint U T) : ∃ z : ℝ, ∀ l : Current V,
    (∑' k : Current V, if k.sources = ∅ ∧ (k + l).cluster w = U then k.weight (cutMatrix J T) else 0) =
      z * ∑' k : Current V, if k.sources = ∅ ∧ (k + l).cluster w = U then k.weight J else 0 := by
  have hs : (cutMatrix J T).IsSymm := Matrix.IsSymm.ext fun a b => by simp only [cutMatrix, or_comm, hJ.apply a b]
  let r (K : Matrix V V ℝ) : Matrix ↥Uᶜ ↥Uᶜ ℝ := fun a b => K a b
  have hr {K : Matrix V V ℝ} (hK : K.IsSymm) : (r K).IsSymm := Matrix.IsSymm.ext fun a b => hK.apply a.1 b.1
  refine ⟨currentPartition (r (cutMatrix J T)) / currentPartition (r J), fun l => ?_⟩
  let g (k : Current V) : ℝ := if k.sources = ∅ ∧ (k + l).cluster w = U then k.weight J else 0
  let h (K : Matrix V V ℝ) (b : Current ↥Uᶜ) : ℝ := if b.sources = ∅ then b.weight (r K) else 0
  have key (K : Matrix V V ℝ) (hK : ∀ k, Closed U k → (TwoCurrents.inner U k).weight K = (TwoCurrents.inner U k).weight J) (k : Current V) :
      (if k.sources = ∅ ∧ (k + l).cluster w = U then k.weight K else 0) = g (TwoCurrents.inner U k) * h K (outer U k) := by
    by_cases hc : (k + l).cluster w = U
    · have hcl := closed_of_cluster hc
      have hss := sources_eq_iff (B := ∅) (T := ∅) hcl (empty_subset U) (fun _ _ => Iff.rfl) fun x => iff_of_false (notMem_empty _) (notMem_empty _)
      simp only [g, h, cluster_inner_iff, hc, and_true, hss]
      by_cases h₁ : (TwoCurrents.inner U k).sources = ∅ <;> by_cases h₂ : (outer U k).sources = ∅ <;> simp [h₁, h₂, weight_eq K U k, hK k hcl, r]
    · simp [g, cluster_inner_iff, hc]
  obtain ⟨c, hc⟩ := exists_tsum_split U g
  have total (K : Matrix V V ℝ) (hK : ∀ k, Closed U k → (TwoCurrents.inner U k).weight K = (TwoCurrents.inner U k).weight J) (hKs : K.IsSymm) :
      (∑' k : Current V, if k.sources = ∅ ∧ (k + l).cluster w = U then k.weight K else 0) = c * currentPartition (r K) := by
    have hsum : Summable fun k : Current V => if k.sources = ∅ ∧ (k + l).cluster w = U then k.weight K else 0 := by
      refine Summable.of_norm_bounded (summable_abs_weight hKs) fun k => ?_
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact abs_nonneg _
    simp only [key K hK] at hsum ⊢
    exact hc (h K) hsum
  rw [total _ (fun k hk => weight_inner_cut hJ hU hk) hs, total J (fun _ _ => rfl) hJ]
  have := (currentPartition_pos (hr hJ)).ne'
  field_simp

private theorem freePairs_iterated (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) (w : V) (U : Finset V) : open Classical in
    freePairs K₁ K₂ (fun m => m.cluster w = U) = ∑' l : Current V, (if l.sources = ∅ then l.weight K₂ else 0) *
      ∑' k : Current V, if k.sources = ∅ ∧ (k + l).cluster w = U then k.weight K₁ else 0 := by
  classical
  rw [freePairs_swap, freePairs, (summable_freePairs h₂ h₁ fun m => m.cluster w = U).tsum_prod]
  refine tsum_congr fun l => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  by_cases h : l.sources = ∅ <;> by_cases h' : k.sources = ∅ <;> simp [h, h', add_comm l k]

/-- `A(J,J')² = A(J,J) A(J',J')` for the cut couplings `J'`. -/
theorem sq_freePairs (hJ : J.IsSymm) {T : Finset V} (hs : (cutMatrix J T).IsSymm) (w : V) {U : Finset V} (hU : Disjoint U T) :
    freePairs J (cutMatrix J T) (fun m => m.cluster w = U) ^ 2 =
      freePairs J J (fun m => m.cluster w = U) * freePairs (cutMatrix J T) (cutMatrix J T) fun m => m.cluster w = U := by
  classical
  obtain ⟨z, hz⟩ := exists_cluster_factor hJ T w hU
  have h {K : Matrix V V ℝ} (hK : K.IsSymm) :
      freePairs (cutMatrix J T) K (fun m => m.cluster w = U) = z * freePairs J K fun m => m.cluster w = U := by
    rw [freePairs_iterated hs hK, freePairs_iterated hJ hK, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [hz l, mul_left_comm]
  have h1 := h hJ
  rw [freePairs_swap] at h1
  rw [h hs, h1]
  ring

theorem tsum_hitTerm (J : Matrix V V ℝ) (T : Finset V) (w : V) :
    ∑' p, hitTerm J T w p = freePairs J (cutMatrix J T) fun m => ¬ Disjoint (m.cluster w) T := by
  rw [freePairs]
  refine tsum_congr fun p => ?_
  unfold hitTerm
  congr!

theorem summable_hitTerm (hJ : IsFerromagnetic J) (T : Finset V) (w : V) : Summable (hitTerm J T w) := by
  refine (summable_freePairs hJ.1 (cutMatrix_isFerromagnetic hJ T).1 fun m => ¬ Disjoint (m.cluster w) T).congr fun p => ?_
  unfold hitTerm
  congr!

open Classical in
/-- `ρ(w,𝒯)` as a bracket with both sources at `w`. -/
theorem bracket_hit (J : Matrix V V ℝ) (T : Finset V) (w : V) :
    currentBracket J w w (fun k k' => if ¬ Disjoint ((k + k').cluster w) T then 1 else 0) =
      (currentPartition J ^ 2)⁻¹ * freePairs J J fun m => ¬ Disjoint (m.cluster w) T := by
  rw [currentBracket, freePairs]
  refine congrArg _ (tsum_congr fun p => ?_)
  rw [bracketTerm, oddSites_pair_self]
  by_cases h : p.1.sources = ∅ <;> by_cases h' : p.2.sources = ∅ <;> simp [h, h']

end Phi44Eps.Proofs.SetRemoval
