module

import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Proofs.Sec05.Interval.Pairs
public import KPZ.Proofs.Sec05.Trial.Insertion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Integrated insertions

The pair integrals can be estimated before applying the triangle inequality
to the insertion in Steps 3 and 4 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

/-- A bound for the individual ordered pairs gives a bound for the whole insertion. -/
public theorem insertion_integral_bound {n : ℕ} (A : Measure Plane) [IsProbabilityMeasure A]
    {W : Plane → ℝ} (hW : Measurable W) {L : ℝ} (hL : ∀ x, |W x| ≤ L)
    {F : ℕ → (Fin n → Plane) → ℝ} (hF : ∀ b, Measurable (F b))
    {B : ℝ} (hB : ∀ b X, |F b X| ≤ B) (c : ℕ) {K : ℝ≥0∞}
    (hpair : ∀ (σ : Equiv.Perm (Fin (n+2))) (a b : Fin (n+2)), a ≠ b → ∀ r,
      ‖∫ X, F r (firstPositions (X ∘ σ)) * W (X a-X b)
        ∂Measure.pi (fun _ => A)‖ₑ ≤ K) :
    ‖∫ X, insertion W F c X ∂Measure.pi (fun _ => A)‖ₑ ≤
      ENNReal.ofReal (Trial.insertionConstant n) * K := by
  classical
  let V := Fin (n+2) → Plane
  let μ : Measure V := Measure.pi fun _ => A
  let G (r : ℕ) (X : Fin n → Plane) := (if r ≤ c then F (c-r) else 0) X
  have B₀ : 0 ≤ B := (abs_nonneg _).trans (hB c 0)
  have L₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hG (r : ℕ) : Measurable (G r) := by
    by_cases hr : r ≤ c
    · simpa only [G, ite_eq_left hr] using hF (c-r)
    · simpa only [G, ite_eq_right hr, Pi.zero_apply] using (measurable_const (a := (0 : ℝ)))
  have hb (r : ℕ) (X : Fin n → Plane) : |G r X| ≤ B := by
    by_cases hr : r ≤ c
    · simpa only [G, ite_eq_left hr] using hB (c-r) X
    · simpa only [G, ite_eq_right hr, Pi.zero_apply, abs_zero] using B₀
  let term (σ : Equiv.Perm (Fin (n+2))) (a b : Fin (n+2)) (r : ℕ) (X : V) :=
    G r (firstPositions (X ∘ σ)) * W (X a-X b)
  have ht (σ : Equiv.Perm (Fin (n+2))) (a b : Fin (n+2)) (r : ℕ) :
      Integrable (term σ a b r) μ := by
    have hm : Measurable (fun X : V => firstPositions (X ∘ σ)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (σ (Fin.castAdd 2 i))
    refine Trial.integrable_bounded ((hG r).comp hm |>.mul
      (hW.comp ((measurable_pi_apply a).sub (measurable_pi_apply b)))) (B := B*L) ?_
    intro X
    rw [show term σ a b r X = _ from rfl, abs_mul]
    exact mul_le_mul (hb _ _) (hL _) (abs_nonneg _) B₀
  have hterm (σ : Equiv.Perm (Fin (n+2))) (a b : Fin (n+2)) (hab : a ≠ b) (r : ℕ) :
      ‖∫ X, term σ a b r X ∂μ‖ₑ ≤ K := by
    by_cases hr : r ≤ c
    · simpa only [term, G, ite_eq_left hr] using hpair σ a b hab (c-r)
    · simp [term, G, ite_eq_right hr]
  let i₀ (σ : Equiv.Perm (Fin (n+2))) (i : Fin n) := σ (Fin.castAdd 2 i)
  let a₀ (σ : Equiv.Perm (Fin (n+2))) := σ (Fin.natAdd n 0)
  let b₀ (σ : Equiv.Perm (Fin (n+2))) := σ (Fin.natAdd n 1)
  have hi₀ (σ) (i j : Fin n) (hij : i ≠ j) : i₀ σ i ≠ i₀ σ j :=
    fun h => hij (Fin.castAdd_injective n 2 (σ.injective h))
  have ha₀ (σ) (i : Fin n) : i₀ σ i ≠ a₀ σ := by
    intro he
    have h := congrArg Fin.val (σ.injective he)
    exact (Nat.ne_of_lt i.isLt) (by simpa using h)
  have hb₀ (σ) : a₀ σ ≠ b₀ σ :=
    fun he => (by omega : n ≠ n+1) (congrArg Fin.val (σ.injective he))
  let U (σ : Equiv.Perm (Fin (n+2))) (X : V) :=
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, term σ (i₀ σ i) (i₀ σ j) 0 X
  let V₁ (σ : Equiv.Perm (Fin (n+2))) (X : V) :=
    ∑ i : Fin n, (term σ (i₀ σ i) (a₀ σ) 1 X - n * term σ (i₀ σ i) (a₀ σ) 0 X)
  let V₂ (σ : Equiv.Perm (Fin (n+2))) (X : V) :=
    (term σ (a₀ σ) (b₀ σ) 2 X - (2*n+1) * term σ (a₀ σ) (b₀ σ) 1 X +
      n*(n+1)*term σ (a₀ σ) (b₀ σ) 0 X) / 2
  have hu (σ) : Integrable (U σ) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ht σ _ _ _
  have hv₁ (σ) : Integrable (V₁ σ) μ :=
    integrable_finsetSum _ fun i _ => (ht σ _ _ _).sub ((ht σ _ _ _).const_mul _)
  have hv₂ (σ) : Integrable (V₂ σ) μ :=
    (((ht σ _ _ _).sub ((ht σ _ _ _).const_mul _)).add ((ht σ _ _ _).const_mul _)).div_const _
  have he (X : V) : insertion W F c X =
      ((Nat.factorial (n+2) : ℝ))⁻¹ * ∑ σ, (U σ X + V₁ σ X + V₂ σ X) := by
    unfold insertion insertionJet
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    simp only [U, V₁, V₂, term, G, i₀, a₀, b₀, Nat.zero_le, ite_true, Nat.sub_zero,
      Finset.sum_sub_distrib, Finset.mul_sum, sub_mul, add_mul, div_eq_mul_inv, mul_assoc]
    ring
  have hU (σ) : ‖∫ X, U σ X ∂μ‖ₑ ≤ (n : ℝ≥0∞)^2 * K := by
    unfold U
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ht σ _ _ _)]
    have hh (i : Fin n) : (∫ X, ∑ j ∈ Finset.Ioi i, term σ (i₀ σ i) (i₀ σ j) 0 X ∂μ) =
        ∑ j ∈ Finset.Ioi i, ∫ X, term σ (i₀ σ i) (i₀ σ j) 0 X ∂μ :=
      integral_finsetSum _ (fun j _ => ht σ _ _ _)
    simp_rw [hh]
    refine (enorm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, K := by
        apply Finset.sum_le_sum
        intro i _
        exact ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
          hterm σ _ _ (hi₀ σ i j (ne_of_lt (Finset.mem_Ioi.mp hj))) 0)).trans
            (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      _ = _ := by simp [pow_two, mul_assoc]
  have hV₁ (σ) : ‖∫ X, V₁ σ X ∂μ‖ₑ ≤ n * (1+n) * K := by
    unfold V₁
    rw [integral_finsetSum (f := fun i X =>
      term σ (i₀ σ i) (a₀ σ) 1 X - n * term σ (i₀ σ i) (a₀ σ) 0 X)
      _ (fun i _ => (ht σ _ _ _).sub ((ht σ _ _ _).const_mul _))]
    have hh (i : Fin n) :
        (∫ X, term σ (i₀ σ i) (a₀ σ) 1 X - n * term σ (i₀ σ i) (a₀ σ) 0 X ∂μ) =
          (∫ X, term σ (i₀ σ i) (a₀ σ) 1 X ∂μ) -
            n * ∫ X, term σ (i₀ σ i) (a₀ σ) 0 X ∂μ := by
      exact (integral_sub (ht σ _ _ _) ((ht σ _ _ _).const_mul _)).trans
        (congrArg (_ - ·) (integral_const_mul _ _))
    simp_rw [hh]
    refine (enorm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, (1+n) * K := by
        apply Finset.sum_le_sum
        intro i _
        rw [add_mul, one_mul]
        exact (enorm_sub_le).trans (add_le_add (hterm σ _ _ (ha₀ σ i) 1) (by
          rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg n),
            ENNReal.ofReal_natCast]
          exact mul_le_mul_right (hterm σ _ _ (ha₀ σ i) 0) _))
      _ = _ := by simp [mul_assoc]
  have hV₂ (σ) : ‖∫ X, V₂ σ X ∂μ‖ₑ ≤ (1+(2*n+1)+n*(n+1)) * (2:ℝ≥0∞)⁻¹ * K := by
    unfold V₂
    let L (b : ℕ) := ∫ X, term σ (a₀ σ) (b₀ σ) b X ∂μ
    have hh : (∫ X, term σ (a₀ σ) (b₀ σ) 2 X -
        (2*n+1) * term σ (a₀ σ) (b₀ σ) 1 X +
        n*(n+1)*term σ (a₀ σ) (b₀ σ) 0 X ∂μ) =
        L 2 - (2*n+1)*L 1 + n*(n+1)*L 0 := by
      refine (integral_add ((ht σ _ _ _).sub ((ht σ _ _ _).const_mul _))
        ((ht σ _ _ _).const_mul _)).trans ?_
      congr 1
      · exact (integral_sub (ht σ _ _ _) ((ht σ _ _ _).const_mul _)).trans
          (congrArg (_ - ·) (integral_const_mul _ _))
      · exact integral_const_mul _ _
    rw [integral_div, hh, div_eq_mul_inv, enorm_mul]
    have hn (r : ℕ) := hterm σ _ _ (hb₀ σ) r
    have hm (r : ℝ) (hr : 0 ≤ r) (b : ℕ) :
        ‖r * (∫ X, term σ (a₀ σ) (b₀ σ) b X ∂μ)‖ₑ ≤ ENNReal.ofReal r * K := by
      rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hr]
      exact mul_le_mul_right (hn b) _
    have htri := (enorm_add_le _ _).trans (add_le_add
      ((enorm_sub_le).trans (add_le_add (hn 2) (hm (2*n+1) (by positivity) 1)))
      (hm (n*(n+1)) (by positivity) 0))
    have h2 : ‖(2 : ℝ)⁻¹‖ₑ = (2 : ℝ≥0∞)⁻¹ := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h2]
    refine (mul_le_mul_left htri _).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ (2 : ℝ) * n) zero_le_one,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)),
      ENNReal.ofReal_mul (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      ENNReal.ofReal_add (Nat.cast_nonneg n : (0 : ℝ) ≤ n) zero_le_one]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    ring
  change ‖∫ X, insertion W F c X ∂μ‖ₑ ≤ _
  simp_rw [he]
  have hi : (∫ X, ∑ σ, (U σ X + V₁ σ X + V₂ σ X) ∂μ) =
      ∑ σ, ((∫ X, U σ X ∂μ) + (∫ X, V₁ σ X ∂μ) + (∫ X, V₂ σ X ∂μ)) := by
    refine (integral_finsetSum _ (fun σ _ => ((hu σ).add (hv₁ σ)).add (hv₂ σ))).trans ?_
    apply Finset.sum_congr rfl
    intro σ _
    exact (integral_add ((hu σ).add (hv₁ σ)) (hv₂ σ)).trans
      (congrArg (· + _) (integral_add (hu σ) (hv₁ σ)))
  rw [integral_const_mul, hi, enorm_mul]
  refine (mul_le_mul_right ((enorm_sum_le _ _).trans (Finset.sum_le_sum (fun σ _ =>
    (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add (hU σ) (hV₁ σ)))
      (hV₂ σ))))) _).trans_eq ?_
  unfold Trial.insertionConstant
  simp only [Finset.sum_const, nsmul_eq_mul, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((Nat.factorial (n+2) : ℝ))⁻¹), Finset.card_univ]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((Nat.factorial (n+2) : ℝ))⁻¹ *
        Fintype.card (Equiv.Perm (Fin (n+2)))),
    ENNReal.ofReal_mul (by positivity : 0 ≤ ((Nat.factorial (n+2) : ℝ))⁻¹)]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
    div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num)]
  simp only [ENNReal.ofReal_add (by positivity : 0 ≤ (1 : ℝ) + (2 * n + 1)) (by positivity : 0 ≤ (n : ℝ)*(n+1)),
    ENNReal.ofReal_add (zero_le_one : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (2 : ℝ)*n+1),
    ENNReal.ofReal_add (by positivity : 0 ≤ (2 : ℝ) * n) zero_le_one,
    ENNReal.ofReal_add (Nat.cast_nonneg n : (0 : ℝ) ≤ n) zero_le_one,
    ENNReal.ofReal_add (zero_le_one : (0 : ℝ) ≤ 1) (Nat.cast_nonneg n),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)),
    ENNReal.ofReal_mul (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  ring

end KPZ.Interval
