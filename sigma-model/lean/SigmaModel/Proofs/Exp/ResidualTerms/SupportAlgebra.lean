module

public import SigmaModel.Proofs.Exp.ResidualTerms.Series
public import SigmaModel.Proofs.Exp.ResidualTerms.Scalar
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected support coefficients of matrix expressions (L1621)

An entry may carry the empty support only for an identity step. Every other
coefficient includes both endpoint blocks and has connected raw support.
The property is preserved by matrix products and by convergent sums.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  (H : SimpleGraph I) (block : J → I)

omit [Fintype I] in
private theorem connected_union {P Q : Finset I} (hP : (H.induce (P : Set I)).Connected)
    (hQ : (H.induce (Q : Set I)).Connected) {x : I} (hxP : x ∈ P) (hxQ : x ∈ Q) :
    (H.induce ((P ∪ Q : Finset I) : Set I)).Connected := by
  let a : (P ∪ Q : Finset I) := ⟨x, Finset.mem_union_left _ hxP⟩
  let f : H.induce (P : Set I) →g H.induce ((P ∪ Q : Finset I) : Set I) :=
    ⟨fun i => ⟨i, Finset.mem_union_left _ i.property⟩, fun h => h⟩
  let g : H.induce (Q : Set I) →g H.induce ((P ∪ Q : Finset I) : Set I) :=
    ⟨fun i => ⟨i, Finset.mem_union_right _ i.property⟩, fun h => h⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨a, fun y => ?_⟩
  rcases Finset.mem_union.mp y.property with hy | hy
  · exact (hP ⟨x, hxP⟩ ⟨y, hy⟩).map f
  · exact (hQ ⟨x, hxQ⟩ ⟨y, hy⟩).map g

/-- The admissible supports for a coefficient of the entry from i to j. -/
def LinkSupport (i j : J) (P : Finset I) : Prop :=
  (P = ∅ ∧ i = j) ∨ (block i ∈ P ∧ block j ∈ P ∧ (H.induce (P : Set I)).Connected)

omit [Fintype I] [Fintype J] in
theorem LinkSupport.union {i j k : J} {P Q : Finset I}
    (hP : LinkSupport H block i k P) (hQ : LinkSupport H block k j Q) :
    LinkSupport H block i j (P ∪ Q) := by
  rcases hP with ⟨rfl, rfl⟩ | ⟨hi, hk, hcP⟩
  · simpa using hQ
  rcases hQ with ⟨rfl, rfl⟩ | ⟨hk', hj, hcQ⟩
  · rw [Finset.union_empty]
    exact Or.inr ⟨hi, hk, hcP⟩
  exact Or.inr ⟨Finset.mem_union_left _ hi, Finset.mem_union_right _ hj,
    connected_union H hcP hcQ hk hk'⟩

/-- Coefficients outside the connected entry support vanish. -/
def Supported (F : Finset I → Matrix J J ℝ) : Prop :=
  ∀ i j P, ¬ LinkSupport H block i j P → coefficient (fun R => F R i j) P = 0

omit [Fintype I] [Fintype J] in
theorem Supported.add {F G : Finset I → Matrix J J ℝ} (hF : Supported H block F)
    (hG : Supported H block G) : Supported H block (fun R => F R + G R) := by
  intro i j P hp
  simp only [Matrix.add_apply, coefficient_add, hF i j P hp, hG i j P hp, add_zero]

omit [Fintype I] [Fintype J] in
theorem Supported.smul {F : Finset I → Matrix J J ℝ} (hF : Supported H block F) (a : ℝ) :
    Supported H block (fun R => a • F R) := by
  intro i j P hp
  simp only [Matrix.smul_apply, smul_eq_mul, coefficient_smul, hF i j P hp, mul_zero]

omit [Fintype I] [Fintype J] in
theorem Supported.entry_mul {F : Finset I → Matrix J J ℝ} (hF : Supported H block F)
    (a : J → J → ℝ) : Supported H block (fun R i j => a i j * F R i j) := by
  intro i j P hp
  rw [coefficient_smul, hF i j P hp, mul_zero]

omit [Fintype I] in
private theorem coefficient_sum {K : Type*} (S : Finset K) (f : K → Finset I → ℝ)
    (P : Finset I) : coefficient (fun R => ∑ k ∈ S, f k R) P =
    ∑ k ∈ S, coefficient (f k) P := by
  unfold coefficient
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem Supported.mul {F G : Finset I → Matrix J J ℝ}
    (hF : Supported H block F) (hG : Supported H block G) :
    Supported H block (fun R => F R * G R) := by
  intro i j P hP
  simp only [Matrix.mul_apply, coefficient_sum]
  apply Finset.sum_eq_zero
  intro k _
  let f (R : Finset I) := F R i k
  let g (R : Finset I) := G R k j
  have he := coefficient_mul (coefficient f) (coefficient g) P
  simp_rw [evaluate_coefficient] at he
  change coefficient (fun R => f R * g R) P = 0
  rw [he]
  apply Finset.sum_eq_zero
  intro Q _
  apply Finset.sum_eq_zero
  intro S _
  by_cases h : Q ∪ S = P
  · simp only [h, ite_true]
    by_cases hQ : LinkSupport H block i k Q
    · have hS : ¬ LinkSupport H block k j S :=
        fun hS => hP (h ▸ hQ.union H block hS)
      rw [show coefficient g S = 0 from hG k j S hS, mul_zero]
    · rw [show coefficient f Q = 0 from hF i k Q hQ, zero_mul]
  · simp [h]

variable [DecidableEq J]

omit [Fintype I] [Fintype J] in
theorem Supported.one : Supported H block (fun _ => 1) := by
  intro i j P hp
  have he : coefficient (fun _ : Finset I => (1 : Matrix J J ℝ) i j) P =
      if (∅ : Finset I) = P then (1 : Matrix J J ℝ) i j else 0 := by
    simpa using coefficient_mask ((1 : Matrix J J ℝ) i j) (∅ : Finset I) P
  rw [he]
  by_cases h : (∅ : Finset I) = P
  · have hij : i ≠ j := fun he => hp (Or.inl ⟨h.symm, he⟩)
    simp [h, hij]
  · simp [h]

theorem Supported.pow {F : Finset I → Matrix J J ℝ} (hF : Supported H block F) (k : ℕ) :
    Supported H block (fun R => F R ^ k) := by
  induction k with
  | zero => simpa using Supported.one H block
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul H block hF

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem Supported.tsum {A : Type*} (F : A → Finset I → Matrix J J ℝ)
    (hf : ∀ R i j, Summable fun a => F a R i j) (hF : ∀ a, Supported H block (F a)) :
    Supported H block (fun R i j => ∑' a, F a R i j) := by
  intro i j P hp
  rw [coefficient_tsum _ P (fun R => hf R i j)]
  simp_rw [hF _ i j P hp, tsum_zero]

omit [Fintype I] in
private theorem pair_connected (i j : I) (h : i = j ∨ H.Adj i j) :
    (H.induce ({i, j} : Finset I)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨i, Finset.mem_insert_self _ _⟩, fun y => ?_⟩
  rcases Finset.mem_insert.mp y.property with hi | hj
  · have he : y = ⟨i, Finset.mem_insert_self _ _⟩ := Subtype.ext hi
    subst y
    exact ⟨SimpleGraph.Walk.nil⟩
  · have hy : (y : I) = j := Finset.mem_singleton.mp hj
    rcases h with h | h
    · have he : y = ⟨i, Finset.mem_insert_self _ _⟩ := Subtype.ext (hy.trans h.symm)
      subst y
      exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons (show H.Adj i y from hy.symm ▸ h) SimpleGraph.Walk.nil⟩

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem Supported.masked (A : Matrix J J ℝ)
    (hA : ∀ i j, A i j ≠ 0 → block i = block j ∨ H.Adj (block i) (block j)) :
    Supported H block (masked block A) := by
  intro i j P hP
  change coefficient (fun R => if {block i, block j} ⊆ R then A i j else 0) P = 0
  rw [coefficient_mask]
  by_cases h : {block i, block j} = P
  · simp only [h, ite_true]
    by_contra hne
    apply hP
    rw [← h]
    exact Or.inr ⟨Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      pair_connected H _ _ (hA i j hne)⟩
  · simp [h]

omit [DecidableEq J] [Fintype I] [Fintype J] in
theorem Supported.neg {F : Finset I → Matrix J J ℝ} (hF : Supported H block F) :
    Supported H block (fun R => -F R) := by
  simpa only [neg_one_smul] using hF.smul H block (-1)

omit [DecidableEq J] [Fintype I] [Fintype J] in
theorem Supported.sub {F G : Finset I → Matrix J J ℝ} (hF : Supported H block F)
    (hG : Supported H block G) : Supported H block (fun R => F R - G R) := by
  simpa only [sub_eq_add_neg] using hF.add H block (hG.neg H block)

omit [DecidableEq J] [Fintype I] [Fintype J] in
theorem Supported.transpose {F : Finset I → Matrix J J ℝ} (hF : Supported H block F) :
    Supported H block (fun R => (F R)ᵀ) := by
  intro i j P hP
  apply hF j i P
  intro h
  apply hP
  rcases h with ⟨he, hij⟩ | ⟨hj, hi, hc⟩
  · exact Or.inl ⟨he, hij.symm⟩
  · exact Or.inr ⟨hi, hj, hc⟩

end SigmaModel.ResidualWalks

