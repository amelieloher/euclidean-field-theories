module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Phi44Eps.Proofs.S10.Calculus.Gauss
import Mathlib.Order.Interval.Finset.Fin

/-!
# The labels of the points in a join

In the join `𝒥_B(μ,μ')` (paper, line 1808) the points with labels in `B` are listed in the order of the labels. The point with the label `i ∈ S` has the number `rank S i` in the
configuration of the points with labels in `S`; `joinTests S q c` are the tests `(q_i)_{i ∈ S}, k^c` of line 3557.
-/

noncomputable section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.KernelNorm

variable {n : ℕ}

/-- The number of the label `i` in `S`. -/
@[expose] public def rank (S : Finset (Fin n)) (i : Fin n) : ℕ := #{j ∈ S | j < i}

public theorem rank_lt {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) : rank S i < #S :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩)

private theorem rank_orderEmb (S : Finset (Fin n)) (k : Fin #S) : rank S (S.orderEmbOfFin rfl k) = k := by
  have h : ({j ∈ S | j < S.orderEmbOfFin rfl k} : Finset (Fin n)) = (Finset.Iio k).map (S.orderEmbOfFin rfl).toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨l, rfl⟩ : j ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact h1
      exact ⟨l, (S.orderEmbOfFin rfl).lt_iff_lt.1 h2, rfl⟩
    · rintro ⟨l, h1, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (S.orderEmbOfFin rfl).lt_iff_lt.2 h1⟩
  rw [rank, h, Finset.card_map, Fin.card_Iio]

public theorem pointAt_of_lt {m : ℕ} (z : Fin m → Space) {k : ℕ} (h : k < m) : pointAt z k = z ⟨k, h⟩ := dite_eq_left h

/-- A product over the labels in `S` as one over the points of the configuration. -/
public theorem prod_rank {M : Type*} [CommMonoid M] (S : Finset (Fin n)) (f : Fin n → Space → M) (x : Fin (#S + 1) → Space) :
    ∏ k : Fin #S, f (S.orderEmbOfFin rfl k) (x k.castSucc) = ∏ i ∈ S, f i (pointAt x (rank S i)) := by
  have h0 (g : Fin n → M) : ∏ k : Fin #S, g (S.orderEmbOfFin rfl k) = ∏ i ∈ S, g i := by
    have h1 := Finset.prod_map Finset.univ (S.orderEmbOfFin rfl).toEmbedding g
    rw [Finset.map_orderEmbOfFin_univ] at h1
    exact h1.symm
  rw [← h0 fun i => f i (pointAt x (rank S i))]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h : rank S (S.orderEmbOfFin rfl k) < #S + 1 := by rw [rank_orderEmb]; omega
  have h2 : (⟨rank S (S.orderEmbOfFin rfl k), h⟩ : Fin (#S + 1)) = k.castSucc := Fin.ext (rank_orderEmb S k)
  rw [pointAt_of_lt x h, h2]

/-- The tests `(q_i)_{i ∈ S}, k^c`. -/
@[expose] public def joinTests (S : Finset (Fin n)) (q : Fin n → Space → ℝ) (c : Space) : Fin (#S + 1) → Space → ℝ :=
  Fin.snoc (α := fun _ => Space → ℝ) (fun k => q (S.orderEmbOfFin rfl k)) (halfKernel c)

public theorem joinTests_castSucc (S : Finset (Fin n)) (q : Fin n → Space → ℝ) (c : Space) (k : Fin #S) : joinTests S q c k.castSucc = q (S.orderEmbOfFin rfl k) :=
  Fin.snoc_castSucc (α := fun _ => Space → ℝ) _ _ _

public theorem joinTests_last (S : Finset (Fin n)) (q : Fin n → Space → ℝ) (c : Space) : joinTests S q c (Fin.last _) = halfKernel c :=
  Fin.snoc_last (α := fun _ => Space → ℝ) _ _

/-- The product of the tests with labels in `S` at a configuration that is translated by `a`. -/
@[expose] public def sideProd (S : Finset (Fin n)) (q : Fin n → Space → ℝ) (z : Fin (#S + 1) → Space) (a : Space) : ℝ :=
  ∏ k : Fin #S, q (S.orderEmbOfFin rfl k) (a + z k.castSucc)

public theorem sideProd_eq (S : Finset (Fin n)) (q : Fin n → Space → ℝ) (z : Fin (#S + 1) → Space) (a : Space) :
    sideProd S q z a = ∏ i ∈ S, q i (a + pointAt z (rank S i)) := prod_rank S (fun i y => q i (a + y)) z

public theorem prod_joinTests (S : Finset (Fin n)) (q : Fin n → Space → ℝ) (c : Space) (z : Fin (#S + 1) → Space) (a : Space) :
    ∏ k, joinTests S q c k (a + z k) = sideProd S q z a * halfKernel c (a + z (Fin.last _)) := by
  rw [Fin.prod_univ_castSucc, joinTests_last]
  simp only [joinTests_castSucc, sideProd]

/-- The product of all tests at the points of the join. -/
public theorem prod_joinPoints (B : Finset (Fin n)) (q : Fin n → Space → ℝ) (z : Fin (#B + 1) → Space) (z' : Fin (#Bᶜ + 1) → Space) (v a : Space) :
    ∏ i, q i (a + joinPoints B z z' v i) = sideProd B q z (a - z (Fin.last _)) * sideProd Bᶜ q z' (a + v - z' (Fin.last _)) := by
  have hl {k : ℕ} (x : Fin (k + 1) → Space) : pointAt x (k + 1 - 1) = x (Fin.last _) := pointAt_of_lt x (Nat.lt_succ_self k)
  rw [← Finset.prod_mul_prod_compl B, sideProd_eq, sideProd_eq]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp only [joinPoints, hi, ite_true, hl, rank]
    congr 1
    abel
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp only [joinPoints, Finset.mem_compl.1 hi, ite_false, hl, rank]
    congr 1
    abel

end Phi44Eps.Proofs.KernelNorm
