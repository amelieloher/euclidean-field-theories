module

public import Phi44.Defs.S7.Torus
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Option

/-!
# Completing a spatial cutoff family

An additional cutoff makes the sum of squares constant. For
cutoffs supported within the individual blocks, at most two
indices contribute to the change across a bond.
-/

namespace Phi44.Proofs.TwoGrad

private theorem sum_bound_two {I : Type*} [Fintype I] (f : I → ℝ)
    (a b : I) (t : ℝ) (ht : 0 ≤ t) (h : ∀ i, f i ≤ t)
    (hs : ∀ i, i ≠ a → i ≠ b → f i = 0) : ∑ i, f i ≤ 2 * t := by
  classical
  let S : Finset I := {a,b}
  have hS : S.card ≤ 2 := by dsimp [S]; exact (Finset.card_insert_le _ _).trans (by simp)
  have he : ∑ i ∈ S, f i = ∑ i, f i := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have hh := fun h : i = a ∨ i = b => hi (by simp [S,h])
    exact hs i (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))
  rw [← he]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans (by
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) ht)

private theorem abs_sqrt_sub_le_half {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / 2 := by
  have h₁ : 1 ≤ Real.sqrt a := (Real.sqrt_le_sqrt ha).trans' (by simp)
  have h₂ : 1 ≤ Real.sqrt b := (Real.sqrt_le_sqrt hb).trans' (by simp)
  have hsum : 2 ≤ Real.sqrt a + Real.sqrt b := by linarith
  have he : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    rw [show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
      (Real.sqrt a) ^ 2 - (Real.sqrt b) ^ 2 by ring, Real.sq_sqrt (zero_le_one.trans ha),
      Real.sq_sqrt (zero_le_one.trans hb)]
  have hh := congrArg abs he
  rw [abs_mul, abs_of_nonneg (show 0 ≤ Real.sqrt a + Real.sqrt b by positivity)] at hh
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq hh)

variable {I : Type*} [Fintype I]

/-- Add a complementary cutoff to a family with at most one nonzero
entry at each site. The family has squared sum two and its squared
bond variation is at most (6D²). -/
public theorem complete_spatial_cutoffs {L : ℕ} [NeZero L]
    (ψ : I → TorusSite L → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hval : ∀ i x, ψ i x ∈ Set.Icc (0 : ℝ) 1)
    (hsupp : ∀ x, ∃ i, ∀ j ≠ i, ψ j x = 0)
    (hgrad : ∀ i x (k : Fin 4), |ψ i (x + unitSite k) - ψ i x| ≤ D) :
    ∃ χ : Option I → TorusSite L → ℝ,
      (∀ i, χ (some i) = ψ i) ∧ (∀ x, ∑ i, χ i x ^ 2 = 2) ∧
        ∀ x (k : Fin 4), ∑ i, (χ i (x + unitSite k) - χ i x) ^ 2 ≤ 6 * D ^ 2 := by
  classical
  let S (x : TorusSite L) := ∑ i, ψ i x ^ 2
  have hS (x) : S x ≤ 1 := by
    obtain ⟨i, hi⟩ := hsupp x
    have hh : S x = ψ i x ^ 2 := Finset.sum_eq_single i (fun j _ hj => by simp [hi j hj])
      (fun hi' => (hi' (Finset.mem_univ _)).elim)
    rw [hh]
    simpa only [one_pow] using pow_le_pow_left₀ (hval i x).1 (hval i x).2 2
  let f (x : TorusSite L) := Real.sqrt (2 - S x)
  let χ (i : Option I) := i.elim f ψ
  refine ⟨χ, fun _ => rfl, ?_, ?_⟩
  · intro x
    rw [Fintype.sum_option]
    change f x ^ 2 + S x = 2
    rw [Real.sq_sqrt (by linarith only [hS x])]
    ring
  · intro x k
    let y := x + unitSite k
    obtain ⟨ix, hix⟩ := hsupp x
    obtain ⟨iy, hiy⟩ := hsupp y
    have hbase : ∑ i, (ψ i y - ψ i x) ^ 2 ≤ 2 * D ^ 2 := by
      exact sum_bound_two _ ix iy _ (sq_nonneg _)
        (fun i => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hgrad i x k) 2)
        (fun i hi hi' => by rw [hix i hi, hiy i hi']; simp)
    have hchange (i) : |ψ i y ^ 2 - ψ i x ^ 2| ≤ 2 * D := by
      rw [show ψ i y ^ 2 - ψ i x ^ 2 = (ψ i y - ψ i x) * (ψ i y + ψ i x) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (hval i y).1 (hval i x).1), mul_comm 2]
      exact mul_le_mul (hgrad i x k) (by linarith only [(hval i y).2, (hval i x).2])
        (add_nonneg (hval i y).1 (hval i x).1) hD
    have hSdiff : |S y - S x| ≤ 4 * D := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((sum_bound_two _ ix iy _ (by positivity) hchange
          (fun i hi hi' => by rw [hix i hi, hiy i hi']; simp)).trans_eq (by ring))
    have hf : |f y - f x| ≤ 2 * D := by
      refine (abs_sqrt_sub_le_half (by linarith only [hS y]) (by linarith only [hS x])).trans ?_
      rw [show 2 - S y - (2 - S x) = -(S y - S x) by ring, abs_neg]
      linarith only [hSdiff]
    have hf' : (f y - f x) ^ 2 ≤ 4 * D ^ 2 := by
      simpa only [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) hf 2
    rw [Fintype.sum_option]
    change (f y - f x) ^ 2 + ∑ i, (ψ i y - ψ i x) ^ 2 ≤ _
    linarith only [hbase, hf']

end Phi44.Proofs.TwoGrad
