module

public import SigmaModel.Proofs.Euclid.Cumulants.CumulantDerivative
import SigmaModel.Proofs.Euclid.Cumulants.PartitionInsert
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Grade

/-! The labeled partition recursion for logarithmic derivatives, P2:L2610–2614. -/

public section

open Finset SigmaModel.Bg.Cumulants

namespace SigmaModel.EuclidCumulants

variable {J : Type*} [DecidableEq J]

/-- The log derivative polynomial, with moment arguments indexed by blocks. -/
@[expose] noncomputable def logPartition (c : ℝ) (M : Finset (Finset J) → ℝ) (s : Finset J) : ℝ :=
  ∑ Q : Finpartition s, c ^ (#Q.parts-1) * subsetCumulant M Q.parts

theorem logPartition_singleton (c : ℝ) (M : Finset (Finset J) → ℝ) (a : J) :
    logPartition c M {a} = M {{a}} := by
  let _ : Unique (Finpartition ({a} : Finset J)) :=
    (Finset.isAtom_singleton a).uniqueFinpartition (P := ⊤)
  rw [logPartition, Fintype.sum_unique]
  change c ^ (#({{a}} : Finset (Finset J))-1) * subsetCumulant M {{a}} = _
  simp [subsetCumulant_singleton]

private theorem swap_map_eq {A : Type*} [DecidableEq A] (s : Finset A)
    {a b : A} (ha : a ∉ s) (hb : b ∉ s) :
    s.map (Equiv.swap a b).toEmbedding = s := by
  rw [map_eq_image]
  apply (image_congr (f := (Equiv.swap a b)) (g := id) (fun x hx => ?_)).trans image_id
  exact Equiv.swap_apply_of_ne_of_ne (fun he : x = a => ha (he ▸ hx))
    (fun he : x = b => hb (he ▸ hx))

private theorem swap_map_replace {A : Type*} [DecidableEq A] (s : Finset A)
    {a b : A} (ha : a ∈ s) (hb : b ∉ s) :
    s.map (Equiv.swap a b).toEmbedding = insert b (s.erase a) := by
  conv_lhs => rw [← insert_erase ha, map_insert, Equiv.toEmbedding_apply,
    Equiv.swap_apply_left]
  rw [swap_map_eq _ (notMem_erase _ _) (fun h => hb (mem_of_mem_erase h))]

/-- Inserting a fresh derivative label has two possibilities: a new singleton
score or a derivative of one previously grouped potential derivative. -/
theorem hasDerivAt_logPartition {s : Finset J} {a : J} (ha : a ∉ s)
    (hs : s.Nonempty) (M : ℝ → Finset (Finset J) → ℝ) (t c : ℝ)
    (hM : ∀ (Q : Finpartition s) B, B ⊆ Q.parts →
      HasDerivAt (fun u => M u B)
        (c * (M t (insert {a} B) - M t {{a}} * M t B) +
          ∑ i ∈ B, M t (B.map (Equiv.swap i (insert a i)).toEmbedding)) t) :
    HasDerivAt (fun u => logPartition c (M u) s) (logPartition c (M t) (insert a s)) t := by
  classical
  unfold logPartition
  rw [partition_sum_insert ha (fun B => c ^ (B.card-1) * subsetCumulant (M t) B)]
  apply HasDerivAt.fun_sum
  intro Q _
  have hnot (B : Finset J) (hB : B ∈ Q.parts) : a ∉ B := fun h => ha (Q.le hB h)
  have hnew : {a} ∉ Q.parts := fun h => hnot _ h (mem_singleton_self _)
  have hrep (i : Finset J) : insert a i ∉ Q.parts :=
    fun h => hnot _ h (mem_insert_self _ _)
  have hN : ∀ i ∈ Q.parts, ∀ B ⊆ Q.parts, i ∉ B →
      M t (B.map (Equiv.swap i (insert a i)).toEmbedding) = M t B := by
    intro i _ B hB hi
    rw [swap_map_eq _ hi (fun h => hrep i (hB h))]
  have h := (hasDerivAt_moving_cumulant hnew (Q.parts_nonempty hs.ne_empty)
    M (fun i B => M t (B.map (Equiv.swap i (insert a i)).toEmbedding))
    t c hN (hM Q)).const_mul (c ^ (#Q.parts-1))
  convert h using 1
  rw [mul_add, mul_sum, card_insert_of_notMem hnew]
  congr 1
  · have hcard : 0 < #Q.parts := card_pos.mpr (Q.parts_nonempty hs.ne_empty)
    rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hcard]
  · apply sum_congr rfl
    intro i hi
    have hm := swap_map_replace Q.parts hi (hrep i)
    rw [← hm, card_map, subsetCumulant_map]

end SigmaModel.EuclidCumulants
