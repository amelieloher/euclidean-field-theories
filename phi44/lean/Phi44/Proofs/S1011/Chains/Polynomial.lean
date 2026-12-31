module

public import Phi44.Defs.S1011.Chains

/-! Wick products as finite sums of monomials with a uniform coefficient bound
(paper line 3515). -/

open Finset

namespace Phi44.Proofs

/-- Upper bounds for the sum of absolute coefficients in the Wick recursion. -/
@[expose] public def chainsWickCoeff (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | d + 2 => chainsWickCoeff B (d + 1) + (d + 1 : ℕ) * B * chainsWickCoeff B d

public theorem chains_wickCoeff_pos {B : ℝ} (hB : 0 ≤ B) : ∀ d, 0 < chainsWickCoeff B d
  | 0 => by simp [chainsWickCoeff]
  | 1 => by simp [chainsWickCoeff]
  | d + 2 => by
    rw [chainsWickCoeff]
    exact add_pos_of_pos_of_nonneg (chains_wickCoeff_pos hB (d + 1))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (chains_wickCoeff_pos hB d).le)

/-- Wick products of degree d only involve monomials of degree at most d. -/
public theorem chains_wick_monomials {X : Type} (Cv : X → X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hCv : ∀ x y, |Cv x y| ≤ B) :
    ∀ d (xs : Fin d → X),
    ∃ (I : Type) (hI : Fintype I), letI := hI
    ∃ (a : I → ℝ) (degree : I → ℕ) (u : ∀ j, Fin (degree j) → X),
      (∀ j, degree j ≤ d) ∧ (∑ j, |a j|) ≤ chainsWickCoeff B d ∧
      ∀ φ : X → ℝ, wickProduct Cv d xs φ = ∑ j, a j * ∏ i, φ (u j i)
  | 0, xs => by
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => xs,
      fun _ => le_rfl, by simp [chainsWickCoeff], by simp [wickProduct]⟩
  | 1, xs => by
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun _ => xs,
      fun _ => le_rfl, by simp [chainsWickCoeff], by simp [wickProduct]⟩
  | d + 2, xs => by
    classical
    obtain ⟨I, hI, a, degree, u, hd, ha, he⟩ := chains_wick_monomials Cv hB hCv (d + 1) (Fin.tail xs)
    choose J hJ b degree' v hd' hb he' using fun j : Fin (d + 1) =>
      chains_wick_monomials Cv hB hCv d (Fin.removeNth j (Fin.tail xs))
    let := hI
    let (j : Fin (d + 1)) := hJ j
    let T := I ⊕ (Σ j : Fin (d + 1), J j)
    let coeff : T → ℝ := Sum.elim a (fun j => -(Cv (xs 0) (Fin.tail xs j.1) * b j.1 j.2))
    let deg : T → ℕ := Sum.elim (fun j => degree j + 1) (fun j => degree' j.1 j.2)
    let coord (i : T) : Fin (deg i) → X :=
      match i with
      | Sum.inl j => Fin.snoc (u j) (xs 0)
      | Sum.inr j => v j.1 j.2
    refine ⟨T, inferInstance, coeff, deg, coord, ?_, ?_, ?_⟩
    · rintro (j | j)
      · exact Nat.succ_le_succ (hd j)
      · exact (hd' j.1 j.2).trans (by omega)
    · rw [Fintype.sum_sum_type, Fintype.sum_sigma, chainsWickCoeff]
      refine add_le_add ha ?_
      calc
        _ ≤ ∑ j : Fin (d + 1), B * chainsWickCoeff B d := by
          refine sum_le_sum fun j _ => ?_
          simp only [coeff, Sum.elim_inr, abs_neg, abs_mul, ← mul_sum]
          exact mul_le_mul (hCv _ _) (hb j) (sum_nonneg fun _ _ => abs_nonneg _)
            hB
        _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    · intro φ
      rw [wickProduct, he φ, Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [coeff, Sum.elim_inl, Sum.elim_inr, coord, neg_mul, Finset.sum_neg_distrib]
      simp_rw [he' _ φ, Finset.mul_sum]
      rw [sub_eq_add_neg]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        change φ (xs 0) * (a j * ∏ i, φ (u j i)) =
          a j * ∏ i : Fin (degree j + 1), φ (Fin.snoc (α := fun _ => X) (u j) (xs 0) i)
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring
      · refine congrArg Neg.neg (sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_)
        change Cv (xs 0) (Fin.tail xs j) * (b j k * ∏ i, φ (v j k i)) =
          (Cv (xs 0) (Fin.tail xs j) * b j k) * ∏ i, φ (v j k i)
        rw [mul_assoc]

end Phi44.Proofs
