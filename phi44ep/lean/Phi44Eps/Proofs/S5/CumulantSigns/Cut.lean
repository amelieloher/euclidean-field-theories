module

public import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Split
import Phi44Eps.Proofs.S6.TwoCurrents.SplitSum

/-!
# Removing bonds that meet a set of sites

The current partition function of the cut matrix is the partition function
on the complement. Every bond meeting the cut has zero occupation in every
term with nonzero weight.
-/

open Finset

namespace Phi44Eps.Proofs.CumulantSigns

open TwoCurrents

variable {V : Type} [DecidableEq V]

/-- Set to zero every matrix entry with at least one endpoint in the given set. -/
@[expose] public def cut (U : Finset V) (J : Matrix V V ℝ) : Matrix V V ℝ :=
  fun x y => if x ∈ U ∨ y ∈ U then 0 else J x y

public theorem cut_symm (U : Finset V) {J : Matrix V V ℝ} (hJ : J.IsSymm) : (cut U J).IsSymm :=
  Matrix.IsSymm.ext fun x y => by simp only [cut, or_comm, hJ.apply]

public theorem cut_ferro (U : Finset V) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) :
    IsFerromagnetic (cut U J) := ⟨cut_symm U hJ.1, fun x y h => by
      unfold cut
      split_ifs
      · exact le_rfl
      · exact hJ.2 _ _ h⟩

variable [Fintype V]

omit [DecidableEq V] [Fintype V] in
private theorem inner_eq_zero_iff (U : Finset V) (k : Current V) :
    TwoCurrents.inner U k = 0 ↔ ∀ e, Meets U e → k e = 0 := by
  classical
  constructor
  · intro h e he
    simpa only [TwoCurrents.inner, ite_eq_left he, Pi.zero_apply] using congrFun h e
  · intro h
    funext e
    by_cases he : Meets U e <;> simp [TwoCurrents.inner, he, h]

private theorem inner_outer_zero_iff (U : Finset V) (k : Current V) :
    TwoCurrents.inner U k = 0 ∧ outer U k = 0 ↔ k = 0 := by
  constructor
  · rintro ⟨hi, ho⟩
    funext e
    by_cases he : Meets U e
    · exact (inner_eq_zero_iff U k).1 hi e he
    · obtain ⟨e', rfl⟩ := (not_meets_iff e).1 he
      exact congrFun ho e'
  · rintro rfl
    exact ⟨(inner_eq_zero_iff U 0).2 (fun _ _ => rfl), rfl⟩

private theorem current_sources_zero : (0 : Current V).sources = ∅ := by
  ext x
  simp [Current.sources, Current.degree]

private theorem cut_term (U : Finset V) {J : Matrix V V ℝ} (hJ : J.IsSymm) (k : Current V) :
    (if k.sources = ∅ then k.weight (cut U J) else 0) =
      (if TwoCurrents.inner U k = 0 then (1 : ℝ) else 0) *
        (if (outer U k).sources = ∅ then (outer U k).weight (fun a b : ↥Uᶜ => J a b) else 0) := by
  classical
  by_cases hk : TwoCurrents.inner U k = 0
  · have hc : Closed U k := fun e he hm => (he ((inner_eq_zero_iff U k).1 hk e hm)).elim
    have hs : k.sources = ∅ ↔ (outer U k).sources = ∅ := by
      have h := sources_eq_iff hc (A := ∅) (B := ∅) (T := ∅) (empty_subset U)
        (fun _ _ => Iff.rfl) (fun _ => by simp only [notMem_empty])
      simpa only [hk, current_sources_zero, true_and] using h
    have hw : k.weight (cut U J) = (outer U k).weight (fun a b : ↥Uᶜ => J a b) := by
      rw [weight_eq (cut U J) U k, hk]
      simp only [Current.weight, Pi.zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, prod_const_one, one_mul]
      refine prod_congr rfl fun ⟨e, he⟩ _ => ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hj' : Matrix.IsSymm (fun a b : ↥Uᶜ => cut U J a b) := Matrix.IsSymm.ext fun a b => (cut_symm U hJ).apply a b
        have hj'' : Matrix.IsSymm (fun a b : ↥Uᶜ => J a b) := Matrix.IsSymm.ext fun a b => hJ.apply a b
        rw [bondCoupling_mk hj' he, bondCoupling_mk hj'' he]
        rw [cut, ite_eq_right (not_or.2 ⟨mem_compl.1 a.2, mem_compl.1 b.2⟩)]
    simp only [hk, hs, hw, ite_true, one_mul]
  · have hw : k.weight (cut U J) = 0 := by
      obtain ⟨⟨e, he⟩, hen⟩ := not_forall.mp (mt (inner_eq_zero_iff U k).2 hk)
      obtain ⟨hmeet, hz⟩ := not_imp.mp hen
      refine prod_eq_zero (mem_univ (⟨e, he⟩ : Bond V)) ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hh : a ∈ U ∨ b ∈ U := by
          obtain ⟨x, hx, hxU⟩ := hmeet
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact Or.inl hxU
          · exact Or.inr hxU
        rw [bondCoupling_mk (cut_symm U hJ) he, cut, ite_eq_left hh, zero_pow hz, zero_div]
    simp [hk, hw]

/-- Leaving the sites of `U` isolated does not change the current partition function on the complement. -/
public theorem currentPartition_cut (U : Finset V) {J : Matrix V V ℝ} (hJ : J.IsSymm) :
    currentPartition (cut U J) = currentPartition (fun a b : ↥Uᶜ => J a b) := by
  classical
  let f (k : Current V) := if k = 0 then (1 : ℝ) else 0
  let g (l : Current ↥Uᶜ) := if l = 0 then (1 : ℝ) else 0
  obtain ⟨c, hc⟩ := exists_tsum_split U f
  have he (k : Current V) : f (TwoCurrents.inner U k) * g (outer U k) = f k := by
    unfold f g
    simp only [← inner_outer_zero_iff U k]
    by_cases hi : TwoCurrents.inner U k = 0 <;> by_cases ho : outer U k = 0 <;> simp [hi, ho]
  have hs : Summable f := summable_of_ne_finset_zero (s := {0}) fun k hk =>
    ite_eq_right (fun h => hk (mem_singleton.2 h))
  have hf₁ : ∑' k, f k = 1 := by
    exact (tsum_eq_single 0 (fun k hk => ite_eq_right hk)).trans (ite_eq_left rfl)
  have hg₁ : ∑' k, g k = 1 := by
    exact (tsum_eq_single 0 (fun k hk => ite_eq_right hk)).trans (ite_eq_left rfl)
  have hc₁ := hc g (hs.congr fun k => (he k).symm)
  simp only [he, hf₁, hg₁, mul_one] at hc₁
  have hh := hc (fun l => if l.sources = ∅ then l.weight (fun a b : ↥Uᶜ => J a b) else 0)
    ((summable_currentSum (cut_symm U hJ) ∅).congr (cut_term U hJ))
  simp only [← hc₁, one_mul] at hh
  change (∑' k : Current V, if k.sources = ∅ then k.weight (cut U J) else 0) = _
  exact (tsum_congr (cut_term U hJ)).trans hh

end Phi44Eps.Proofs.CumulantSigns
