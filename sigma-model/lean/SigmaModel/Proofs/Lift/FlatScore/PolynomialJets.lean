module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Lift.FlatScore.PolynomialSupport

/-!
# Jets of the explicit local polynomials

The tangent factors of L3892 and L1063 each contribute one chart scale. The
degree-two affine subtraction is estimated with its own weight from L1072.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private def tangentDiff (q ξ : E → Site 0 0 → Amb n) (o x : Site 0 0) (p : E) : Amb n :=
  Bg.spinProj (q p o) (ξ p x - ξ p o)

private def normalizedTerm (q ξ : E → Site 0 0 → Amb n)
    (sym : Finset (Bool × Bool × Bool)) {h : ℕ} (d : Fin h → Site 0 0 × Site 0 0)
    (o : Site 0 0) (p : E) : ℝ :=
  (∑ s ∈ sym, ∏ i, inner ℝ (tangentDiff q ξ o (o + sqMap s (d i).1) p)
    (tangentDiff q ξ o (o + sqMap s (d i).2) p)) / sym.card -
  if h = 1 then (∑ i, dispInner (d i).1 (d i).2) *
    ((∑ i, (‖tangentDiff q ξ o (o + step 0 0 i) p‖ ^ 2 +
      ‖tangentDiff q ξ o (o - step 0 0 i) p‖ ^ 2)) / 4) else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem term_eq_of_offset {h : ℕ} (d : Fin h → Site 0 0 × Site 0 0)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0)
    (q : E → Config (Site 0 0) n) (ξ : E → Site 0 0 → Amb n)
    (e : Amb n) (t : ℝ) (p : E) (hq : ∀ x, (q p x : Amb n) = e + t • ξ p x) :
    polyTermOn sym d o (q p) = t ^ (2 * h) *
      normalizedTerm (fun p x => (q p x : Amb n)) ξ sym d o p := by
  have ht (x : Site 0 0) : tangAt (q p) o x =
      t • tangentDiff (fun p x => (q p x : Amb n)) ξ o x p := by
    let v := (q p o : Amb n)
    have hv : ‖v‖ = 1 := by simp [v]
    have hx : (q p x : Amb n) = v + t • (ξ p x - ξ p o) := by
      rw [hq x, show v = e + t • ξ p o from hq o, smul_sub]
      abel
    change Bg.spinProj v (q p x) = t • Bg.spinProj v (ξ p x - ξ p o)
    rw [hx]
    simp only [Bg.spinProj, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hv, one_pow]
    module
  have hprod (s : Bool × Bool × Bool) :
      (∏ i, inner ℝ (tangAt (q p) o (o + sqMap s (d i).1))
        (tangAt (q p) o (o + sqMap s (d i).2))) =
        t ^ (2 * h) * ∏ i, inner ℝ
          (tangentDiff (fun p x => (q p x : Amb n)) ξ o (o + sqMap s (d i).1) p)
          (tangentDiff (fun p x => (q p x : Amb n)) ξ o (o + sqMap s (d i).2) p) := by
    simp only [ht, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  unfold polyTermOn normalizedTerm
  simp only [hprod, ← Finset.mul_sum, mul_div_assoc]
  split_ifs with hh
  · subst h
    norm_num [unitSquare, ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← mul_add, ← Finset.mul_sum]
    ring
  · ring

private theorem jet_product {ι : Type*} (s : Finset ι) (r : ℕ) {p : E} {A : ℝ}
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, JetAt r (f i) p A) :
    JetAt r (fun q => ∏ i ∈ s, f i q) p ((2 ^ r * A) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using JetAt.const r (1 : ℝ) p
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    exact ((hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono (by ring_nf; rfl)

private theorem normalizedTerm_jets {r : ℕ} {p : E} {A : ℝ} (hA : 1 ≤ A)
    {q ξ : E → Site 0 0 → Amb n}
    (hq : ∀ x, JetAt r (fun u => q u x) p A) (hξ : ∀ x, JetAt r (fun u => ξ u x) p A)
    (sym : Finset (Bool × Bool × Bool)) {h : ℕ} (hf : h ≤ 3)
    (d : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) :
    let M := (2 ^ r) ^ 2 * A * (2 * A) * A + 2 * A
    let N := 2 ^ r * M * M
    let C := (2 ^ r * N) ^ 3
    JetAt r (normalizedTerm q ξ sym d o) p
      (C * (1 + if h = 1 then ∑ i, |dispInner (d i).1 (d i).2| else 0)) := by
  intro M N C
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith [show 0 ≤ (2 ^ r : ℝ) ^ 2 * A * (2 * A) * A by positivity]
  have hN : 1 ≤ N := by
    dsimp [N]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM) hM
  have hC : 1 ≤ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN)
  have ht x : JetAt r (tangentDiff q ξ o x) p M := by
    have hδ := (hξ x).sub (hξ o)
    have h := hδ.sub (((hq o).inner hδ).smul_fun (hq o))
    exact h.mono (by dsimp [M]; ring_nf; rfl)
  have hpair x y := (ht x).inner (ht y)
  have hquad x : JetAt r (fun u => ‖tangentDiff q ξ o x u‖ ^ 2) p N := by
    simpa only [real_inner_self_eq_norm_sq] using hpair x x
  have hp s : JetAt r (fun u => ∏ i, inner ℝ (tangentDiff q ξ o (o + sqMap s (d i).1) u)
      (tangentDiff q ξ o (o + sqMap s (d i).2) u)) p C := by
    refine (jet_product Finset.univ r (fun i _ =>
      hpair (o + sqMap s (d i).1) (o + sqMap s (d i).2))).mono ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN) hf
  have havg : JetAt r (fun u => (∑ s ∈ sym, ∏ i, inner ℝ
      (tangentDiff q ξ o (o + sqMap s (d i).1) u)
      (tangentDiff q ξ o (o + sqMap s (d i).2) u)) / sym.card) p C := by
    simp_rw [div_eq_inv_mul]
    refine ((JetAt.sum sym fun s _ => hp s).smul ((sym.card : ℝ)⁻¹)).mono ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Real.norm_of_nonneg (by positivity :
      0 ≤ (sym.card : ℝ)⁻¹), ← mul_assoc]
    by_cases hs : (sym.card : ℝ) = 0
    · simp [hs, zero_le_one.trans hC]
    · rw [inv_mul_cancel₀ hs, one_mul]
  unfold normalizedTerm
  split_ifs with hh
  · have hs : JetAt r (fun u => (∑ i, (‖tangentDiff q ξ o (o + step 0 0 i) u‖ ^ 2 +
        ‖tangentDiff q ξ o (o - step 0 0 i) u‖ ^ 2)) / 4) p C := by
      simp_rw [div_eq_inv_mul]
      refine ((JetAt.sum (Finset.univ : Finset (Fin 2)) fun i _ =>
        (hquad (o + step 0 0 i)).add (hquad (o - step 0 0 i))).smul (4 : ℝ)⁻¹).mono ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      have hNC : N ≤ C := (le_mul_of_one_le_left (zero_le_one.trans hN)
        (one_le_pow₀ (by norm_num))).trans (le_self_pow₀
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN) (by decide))
      linarith
    refine (havg.sub (hs.smul (∑ i, dispInner (d i).1 (d i).2))).mono ?_
    rw [Real.norm_eq_abs, mul_add, mul_one, mul_comm C]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (zero_le_one.trans hC))
  · simpa using havg

theorem polynomial_anchor_jets (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {n : ℕ} {p : E} {q : E → Config (Site 0 0) n} {ξ : E → Site 0 0 → Amb n}
      {e : Amb n} {t b R B : ℝ} (sym : Finset (Bool × Bool × Bool))
      (a : PolyCoef) (σ : ℕ → ℕ → ℝ) (o : Site 0 0),
      0 ≤ t → 1 ≤ b →
      (∀ᶠ u in nhds p, ∀ x, (q u x : Amb n) = e + t • ξ u x) →
      (∀ x, JetAt 5 (fun u => (q u x : Amb n)) p A) →
      (∀ x, JetAt 5 (fun u => ξ u x) p A) →
      CoefBound a σ B →
      ∀ j ∈ polyOrders,
        JetAt 5 (fun u => b ^ ((j.2 : ℤ) - j.1) *
          ∑' d, if (∑ i, (euclNorm (toLattice (d i).1) + euclNorm (toLattice (d i).2))) ≤ R
            then a j.1 j.2 d * polyTermOn sym d o (q u) else 0) p
          ((b ^ ((j.2 : ℤ) - j.1) * t ^ (2 * j.2)) * C * B) := by
  let M : ℝ := (2 ^ (5 : ℕ)) ^ 2 * A * (2 * A) * A + 2 * A
  let C := (2 ^ (5 : ℕ) * (2 ^ (5 : ℕ) * M * M)) ^ 3
  have hC : 0 < C := by dsimp [C, M]; positivity
  refine ⟨C, hC, ?_⟩
  intro E _ _ n p q ξ e t b R B sym a σ o ht hb hlocal hq hξ ha j hj
  have hj' : j.2 ≤ 3 := by
    simp [polyOrders] at hj
    rcases hj with h | h | h | h | h <;> simp [h]
  let S := retained j.2 R
  let f := fun u => ∑ d ∈ S, a j.1 j.2 d *
    normalizedTerm (fun q' x => (q q' x : Amb n)) ξ sym d o u
  have hcoeff := poly_coef_sum_le ha hj S
  have hf : JetAt 5 f p (C * B) := by
    refine (JetAt.sum S fun d _ =>
      (normalizedTerm_jets hA hq hξ sym hj' d o).smul (a j.1 j.2 d)).mono ?_
    change (∑ d ∈ S, ‖a j.1 j.2 d‖ * (C * (1 + if j.2 = 1 then
      ∑ i, |dispInner (d i).1 (d i).2| else 0))) ≤ _
    simp only [Real.norm_eq_abs, mul_left_comm _ C, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hcoeff hC.le
  let c := b ^ ((j.2 : ℤ) - j.1) * t ^ (2 * j.2)
  have h := hf.smul c
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ c), ← mul_assoc] at h
  refine h.congr (hlocal.mono fun u hu => ?_)
  have hsum : (∑' d, if (∑ i, (euclNorm (toLattice (d i).1) + euclNorm (toLattice (d i).2))) ≤ R
    then a j.1 j.2 d * polyTermOn sym d o (q u) else 0) =
    ∑ d ∈ S, a j.1 j.2 d * polyTermOn sym d o (q u) := by
    rw [tsum_eq_sum (s := S) (fun d hd => ite_eq_right (fun hh => hd (mem_retained.mpr hh)))]
    exact Finset.sum_congr rfl fun d hd => ite_eq_left (mem_retained.mp hd)
  change b ^ ((j.2 : ℤ) - j.1) * (∑' d, if (∑ i,
    (euclNorm (toLattice (d i).1) + euclNorm (toLattice (d i).2))) ≤ R
    then a j.1 j.2 d * polyTermOn sym d o (q u) else 0) = c * f u
  rw [hsum]
  simp only [term_eq_of_offset _ _ _ _ _ e t u hu, mul_left_comm (a _ _ _) (t ^ _),
    ← Finset.mul_sum, c, f, mul_assoc]

end

end SigmaModel.LiftFlatScore
