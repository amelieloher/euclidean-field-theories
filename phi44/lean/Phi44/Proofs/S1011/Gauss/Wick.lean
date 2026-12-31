module

public import Phi44.Defs.S1011.Chains
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform star bounds for the second and fourth Wick products in Proposition 11.4. -/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
public theorem gauss_wick_four (S : X → X → ℝ) (xs : Fin 4 → X) (φ : X → ℝ) :
    wickProduct S 4 xs φ =
      φ (xs 0) * φ (xs 1) * φ (xs 2) * φ (xs 3)
      - S (xs 0) (xs 1) * (φ (xs 2) * φ (xs 3))
      - S (xs 0) (xs 2) * (φ (xs 1) * φ (xs 3))
      - S (xs 0) (xs 3) * (φ (xs 1) * φ (xs 2))
      - S (xs 1) (xs 2) * (φ (xs 0) * φ (xs 3))
      - S (xs 1) (xs 3) * (φ (xs 0) * φ (xs 2))
      - S (xs 2) (xs 3) * (φ (xs 0) * φ (xs 1))
      + S (xs 0) (xs 1) * S (xs 2) (xs 3)
      + S (xs 0) (xs 2) * S (xs 1) (xs 3)
      + S (xs 0) (xs 3) * S (xs 1) (xs 2) := by
  simp [wickProduct, Fin.sum_univ_succ, Fin.tail, Fin.removeNth, Fin.succAbove]
  ring

private theorem gauss_star_const (c : ℝ) : IsStarBound (fun _ : X → ℝ => c) (fun _ _ => 0) := by
  refine ⟨contDiff_const, fun _ _ => le_rfl, fun _ _ => ?_⟩
  simp [sitePartial]

private theorem gauss_star_sub {F G : (X → ℝ) → ℝ} {f g : X → X → ℝ}
    (hF : IsStarBound F f) (hG : IsStarBound G g) :
    IsStarBound (fun φ => F φ - G φ) (fun x z => f x z + g x z) := by
  refine ⟨hF.1.sub hG.1, fun x z => add_nonneg (hF.2.1 x z) (hG.2.1 x z), fun x φ => ?_⟩
  have hf := (hF.1.differentiable (by norm_num)) φ
  have hg := (hG.1.differentiable (by norm_num)) φ
  simp only [sitePartial, fderiv_fun_sub hf hg, _root_.sub_apply] at *
  simp_rw [add_mul, sum_add_distrib]
  exact (abs_sub _ _).trans (add_le_add (hF.2.2 x φ) (hG.2.2 x φ))

private theorem gauss_star_add {F G : (X → ℝ) → ℝ} {f g : X → X → ℝ}
    (hF : IsStarBound F f) (hG : IsStarBound G g) :
    IsStarBound (fun φ => F φ + G φ) (fun x z => f x z + g x z) := by
  refine ⟨hF.1.add hG.1, fun x z => add_nonneg (hF.2.1 x z) (hG.2.1 x z), fun x φ => ?_⟩
  have hf := (hF.1.differentiable (by norm_num)) φ
  have hg := (hG.1.differentiable (by norm_num)) φ
  simp only [sitePartial, fderiv_fun_add hf hg, _root_.add_apply] at *
  simp_rw [add_mul, sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (hF.2.2 x φ) (hG.2.2 x φ))

private theorem gauss_star_mul_const {F : (X → ℝ) → ℝ} {f : X → X → ℝ}
    (hF : IsStarBound F f) (c : ℝ) :
    IsStarBound (fun φ => c * F φ) (fun x z => |c| * f x z) := by
  refine ⟨contDiff_const.mul hF.1, fun x z => mul_nonneg (abs_nonneg c) (hF.2.1 x z), fun x φ => ?_⟩
  have hf := (hF.1.differentiable (by norm_num)) φ
  simp only [sitePartial, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul, abs_mul] at *
  simp_rw [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (hF.2.2 x φ) (abs_nonneg c)

omit [DecidableEq X] in
private theorem gauss_starSum_add (f g : X → X → ℝ) :
    starSum (fun x z => f x z + g x z) = starSum f + starSum g := by
  simp only [starSum, sum_add_distrib]

omit [DecidableEq X] in
private theorem gauss_starSum_scale (f : X → X → ℝ) (c : ℝ) :
    starSum (fun x z => c * f x z) = c * starSum f := by
  simp only [starSum, mul_sum]

private theorem gauss_star_monomial {n : ℕ} (hn : n ≤ 4) (xs : Fin n → X) :
    ∃ f, IsStarBound (fun φ : X → ℝ => ∏ i, φ (xs i)) f ∧ starSum f ≤ (n : ℝ) ^ 2 := by
  let f := fun x z : X =>
    (∑ i : Fin n, if xs i = x then (1 : ℝ) else 0) *
    (∑ i : Fin n, if xs i = z then (1 : ℝ) else 0)
  have hc : ∀ i : Fin n, ContDiff ℝ 1 (fun φ : X → ℝ => φ (xs i)) := fun i =>
    by fun_prop
  have hnon (x : X) : 0 ≤ ∑ i : Fin n, if xs i = x then (1 : ℝ) else 0 :=
    sum_nonneg fun _ _ => by split <;> norm_num
  have htotal : (∑ x : X, ∑ i : Fin n, if xs i = x then (1 : ℝ) else 0) = n := by
    rw [sum_comm]
    simp
  refine ⟨f, ⟨by fun_prop, fun x z => mul_nonneg (hnon x) (hnon z), ?_⟩, ?_⟩
  · intro x φ
    have hder := HasFDerivAt.finsetProd (u := (univ : Finset (Fin n))) (x := φ)
      (g := fun i (ψ : X → ℝ) => ψ (xs i))
      (g' := fun i => (ContinuousLinearMap.proj (xs i) : (X → ℝ) →L[ℝ] ℝ))
      (fun i _ => ((ContinuousLinearMap.proj (xs i) : (X → ℝ) →L[ℝ] ℝ)).hasFDerivAt)
    have hder' := hder.fderiv
    change fderiv ℝ (fun φ => ∏ i : Fin n, φ (xs i)) φ = _ at hder'
    rw [sitePartial, hder']
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    dsimp only [f]
    simp_rw [mul_assoc, ← mul_sum]
    have hexp : (∑ z : X, (∑ i : Fin n, if xs i = z then (1 : ℝ) else 0) *
        Real.exp (4 * |φ z|)) = ∑ i : Fin n, Real.exp (4 * |φ (xs i)|) := by
      simp_rw [sum_mul]
      rw [sum_comm]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [hexp, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [Pi.single_apply, abs_mul]
    by_cases h : xs i = x
    · simp only [h, ite_true, abs_one, mul_one, one_mul]
      have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ _⟩
      obtain ⟨j, -, hj⟩ := exists_max_image _ (fun j => |φ (xs j)|) hne
      have hp : |∏ l ∈ univ.erase i, φ (xs l)| ≤ Real.exp (4 * |φ (xs j)|) := by
        rw [abs_prod]
        calc
          _ ≤ ∏ _l ∈ (univ : Finset (Fin n)).erase i, Real.exp |φ (xs j)| :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l _ =>
              (hj l (mem_univ _)).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
          _ ≤ _ := by
            rw [prod_const, ← Real.exp_nat_mul]
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_right (by
              exact_mod_cast ((card_le_card (erase_subset i univ)).trans (by simpa using hn))) (abs_nonneg _)
      exact hp.trans (single_le_sum (f := fun l : Fin n => Real.exp (4 * |φ (xs l)|))
        (fun _ _ => Real.exp_nonneg _) (mem_univ j))
    · simp [h]
  · dsimp only [starSum, f]
    simpa only [← mul_sum, htotal, ← sum_mul, pow_two] using (le_rfl : (n : ℝ) ^ 2 ≤ n ^ 2)

private theorem gauss_star_mono_const (c : ℝ) :
    ∃ f, IsStarBound (fun _ : X → ℝ => c) f ∧ starSum f ≤ 0 :=
  ⟨_, gauss_star_const c, by simp [starSum]⟩

private theorem gauss_star_mono_sub {F G : (X → ℝ) → ℝ} {a b : ℝ}
    (hF : ∃ f, IsStarBound F f ∧ starSum f ≤ a)
    (hG : ∃ g, IsStarBound G g ∧ starSum g ≤ b) :
    ∃ f, IsStarBound (fun φ => F φ - G φ) f ∧ starSum f ≤ a + b := by
  obtain ⟨f, hf, hfs⟩ := hF
  obtain ⟨g, hg, hgs⟩ := hG
  exact ⟨_, gauss_star_sub hf hg, (gauss_starSum_add f g).le.trans (add_le_add hfs hgs)⟩

private theorem gauss_star_mono_add {F G : (X → ℝ) → ℝ} {a b : ℝ}
    (hF : ∃ f, IsStarBound F f ∧ starSum f ≤ a)
    (hG : ∃ g, IsStarBound G g ∧ starSum g ≤ b) :
    ∃ f, IsStarBound (fun φ => F φ + G φ) f ∧ starSum f ≤ a + b := by
  obtain ⟨f, hf, hfs⟩ := hF
  obtain ⟨g, hg, hgs⟩ := hG
  exact ⟨_, gauss_star_add hf hg, (gauss_starSum_add f g).le.trans (add_le_add hfs hgs)⟩

private theorem gauss_star_pair (x y : X) (c B : ℝ) (hc : |c| ≤ B) :
    ∃ f, IsStarBound (fun φ : X → ℝ => c * (φ x * φ y)) f ∧ starSum f ≤ 4 * B := by
  obtain ⟨f, hf, hb⟩ := gauss_star_monomial (by decide : 2 ≤ 4) ![x, y]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hf
  refine ⟨_, gauss_star_mul_const hf c, (gauss_starSum_scale f |c|).le.trans ?_⟩
  have hh : starSum f ≤ 4 := by norm_num at hb ⊢; exact hb
  calc
    _ ≤ |c| * 4 := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ ≤ 4 * B := by linarith only [hc]

/-- A star envelope for the Wick products appearing in Proposition 11.4. -/
public theorem gauss_wick_star (S : X → X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ x y, |S x y| ≤ B) (d : ℕ) (hd : d = 2 ∨ d = 4) (xs : Fin d → X) :
    ∃ f, IsStarBound (wickProduct S d xs) f ∧ starSum f ≤ 16 + 24 * B := by
  rcases hd with rfl | rfl
  · have he := funext (wickProduct_two S xs)
    rw [he]
    have h := gauss_star_pair (xs 0) (xs 1) 1 1 (by norm_num)
    simp only [one_mul, mul_one] at h
    obtain ⟨f, hf, hs⟩ := gauss_star_mono_sub h (gauss_star_mono_const (S (xs 0) (xs 1)))
    exact ⟨f, hf, hs.trans (by linarith only [hB])⟩
  · have he := funext (gauss_wick_four S xs)
    rw [he]
    have hw := gauss_star_monomial (le_refl 4) xs
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at hw
    simp_rw [← mul_assoc] at hw
    have hp (i j k l : Fin 4) := gauss_star_pair (xs k) (xs l) (S (xs i) (xs j)) B (hS _ _)
    have h := gauss_star_mono_sub (gauss_star_mono_sub (gauss_star_mono_sub
      (gauss_star_mono_sub (gauss_star_mono_sub (gauss_star_mono_sub hw (hp 0 1 2 3))
        (hp 0 2 1 3)) (hp 0 3 1 2)) (hp 1 2 0 3)) (hp 1 3 0 2)) (hp 2 3 0 1)
    obtain ⟨f, hf, hsum⟩ := gauss_star_mono_add (gauss_star_mono_add (gauss_star_mono_add h
      (gauss_star_mono_const (S (xs 0) (xs 1) * S (xs 2) (xs 3))))
      (gauss_star_mono_const (S (xs 0) (xs 2) * S (xs 1) (xs 3))))
      (gauss_star_mono_const (S (xs 0) (xs 3) * S (xs 1) (xs 2)))
    exact ⟨f, hf, hsum.trans (by norm_num; linarith)⟩

end Phi44.Proofs
