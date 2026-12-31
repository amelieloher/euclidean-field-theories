module

public import YMFlow.M3.Proofs.VacuumGraphs.Pair
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Fin.Basic

/-!
# The recursion of the pairing sum

Pair the slot `0` of `Fin (m+2)` with the slot `succ j`; the remaining slots are `emb j k = succ (j.succAbove k)`,
`k : Fin m`, in increasing order. So

`pairSum C x = ∑ j, C (x 0) (x (succ j)) * pairSum C (x ∘ emb j)`  (`pairSum_succ`).
-/

@[expose] public section

namespace YMFlow.M3.Proofs.VacuumGraphs

open Finset

variable {ι : Type}

/-- The slots of `Fin (m+2)` other than `0` and `succ j`, in increasing order. -/
def emb {m : ℕ} (j : Fin (m + 1)) (k : Fin m) : Fin (m + 2) := (j.succAbove k).succ

theorem emb_strictMono {m : ℕ} (j : Fin (m + 1)) : StrictMono (emb j) :=
  Fin.strictMono_succ.comp (Fin.strictMono_succAbove j)

theorem emb_injective {m : ℕ} (j : Fin (m + 1)) : Function.Injective (emb j) :=
  (emb_strictMono j).injective

theorem emb_ne_zero {m : ℕ} (j : Fin (m + 1)) (k : Fin m) : emb j k ≠ 0 := Fin.succ_ne_zero _

theorem emb_ne {m : ℕ} (j : Fin (m + 1)) (k : Fin m) : emb j k ≠ j.succ := by
  simp only [emb, ne_eq, Fin.succ_inj]; exact Fin.succAbove_ne j k

theorem cases3 {m : ℕ} (j : Fin (m + 1)) (s : Fin (m + 2)) : s = 0 ∨ s = j.succ ∨ ∃ k, s = emb j k := by
  refine Fin.cases (Or.inl rfl) (fun t => ?_) s
  by_cases h : t = j
  · exact Or.inr (Or.inl (by rw [h]))
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
    exact Or.inr (Or.inr ⟨k, by rw [emb, hk]⟩)

/-- The pairing of `Fin (m+2)` which pairs `0` with `succ j` and acts by `q` on the other slots. -/
def ext {m : ℕ} (j : Fin (m + 1)) (q : Fin m → Fin m) : Fin (m + 2) → Fin (m + 2) :=
  Fin.cons j.succ (Fin.insertNth j 0 (emb j ∘ q))

theorem ext_zero {m : ℕ} (j : Fin (m + 1)) (q : Fin m → Fin m) : ext j q 0 = j.succ := by
  simp [ext]

theorem ext_succ {m : ℕ} (j : Fin (m + 1)) (q : Fin m → Fin m) : ext j q j.succ = 0 := by
  simp [ext]

theorem ext_emb {m : ℕ} (j : Fin (m + 1)) (q : Fin m → Fin m) (k : Fin m) : ext j q (emb j k) = emb j (q k) := by
  simp [ext, emb]

theorem isPair_ext {m : ℕ} (j : Fin (m + 1)) {q : Fin m → Fin m} (hq : IsPair q) : IsPair (ext j q) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rcases cases3 j s with rfl | rfl | ⟨k, rfl⟩
    · rw [ext_zero, ext_succ]
    · rw [ext_succ, ext_zero]
    · rw [ext_emb, ext_emb, hq.1]
  · rcases cases3 j s with rfl | rfl | ⟨k, rfl⟩
    · rw [ext_zero]; exact Fin.succ_ne_zero j
    · rw [ext_succ]; exact (Fin.succ_ne_zero j).symm
    · rw [ext_emb]; exact fun h => hq.2 k (emb_injective j h)

theorem ext_inj {m : ℕ} (j : Fin (m + 1)) {q q' : Fin m → Fin m} (h : ext j q = ext j q') : q = q' := by
  funext k
  have := congrFun h (emb j k)
  rw [ext_emb, ext_emb] at this
  exact emb_injective j this

theorem exists_ext {m : ℕ} (j : Fin (m + 1)) {p : Fin (m + 2) → Fin (m + 2)} (hp : IsPair p)
    (h0 : p 0 = j.succ) : ∃ q, IsPair q ∧ ext j q = p := by
  have h1 : p j.succ = 0 := by rw [← h0, hp.1]
  have hk : ∀ k, ∃ k', emb j k' = p (emb j k) := by
    intro k
    rcases cases3 j (p (emb j k)) with h | h | h
    · exact absurd (by rw [← hp.1 (emb j k), h, h0]) (emb_ne j k)
    · exact absurd (by rw [← hp.1 (emb j k), h, h1]) (emb_ne_zero j k)
    · obtain ⟨k', hk'⟩ := h; exact ⟨k', hk'.symm⟩
  choose q hq using hk
  have he : ext j q = p := by
    funext s
    rcases cases3 j s with rfl | rfl | ⟨k, rfl⟩
    · rw [ext_zero, h0]
    · rw [ext_succ, h1]
    · rw [ext_emb, hq]
  refine ⟨q, ⟨fun k => emb_injective j ?_, fun k h => ?_⟩, he⟩
  · rw [hq, hq, hp.1]
  · exact hp.2 (emb j k) (by rw [← hq, h])

theorem linesProd_ext (C : ι → ι → ℝ) {m : ℕ} (j : Fin (m + 1)) (q : Fin m → Fin m) (x : Fin (m + 2) → ι) :
    linesProd C (ext j q) x = C (x 0) (x j.succ) * linesProd C q (x ∘ emb j) := by
  unfold linesProd
  rw [Fin.prod_univ_succ, Fin.prod_univ_succAbove _ j]
  have a0 : (0 : Fin (m + 2)) < j.succ := Fin.succ_pos j
  have a1 : ¬ j.succ < (0 : Fin (m + 2)) := Fin.not_lt_zero _
  rw [ext_zero, if_pos a0, ext_succ, if_neg a1, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have e : (j.succAbove k).succ = emb j k := rfl
  rw [e, ext_emb]
  simp only [(emb_strictMono j).lt_iff_lt, Function.comp_apply]

theorem pair_fiber (C : ι → ι → ℝ) {m : ℕ} (x : Fin (m + 2) → ι) (j : Fin (m + 1)) :
    (∑ p : Fin (m + 2) → Fin (m + 2), if IsPair p ∧ p 0 = j.succ then linesProd C p x else 0) =
      C (x 0) (x j.succ) * pairSum C (x ∘ emb j) := by
  unfold pairSum
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (ext j) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    exact ⟨isPair_ext j hq, ext_zero j q⟩
  · intro q _ q' _ h; exact ext_inj j h
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp
    obtain ⟨q, hq, rfl⟩ := exists_ext j hp.1 hp.2
    exact ⟨q, by simpa using hq, rfl⟩
  · intro q _; rw [linesProd_ext]

theorem pairSum_succ (C : ι → ι → ℝ) {m : ℕ} (x : Fin (m + 2) → ι) :
    pairSum C x = ∑ j : Fin (m + 1), C (x 0) (x j.succ) * pairSum C (x ∘ emb j) := by
  simp_rw [← pair_fiber]
  rw [Finset.sum_comm]
  unfold pairSum
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : IsPair p
  · obtain ⟨t, ht⟩ := Fin.exists_succ_eq.mpr (hp.2 0)
    simp only [hp, true_and, ← ht, Fin.succ_inj, if_true]
    rw [Finset.sum_ite_eq]; simp
  · simp [hp]

end YMFlow.M3.Proofs.VacuumGraphs
