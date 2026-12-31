module

public import Phi44.Proofs.Foundations.GPPS.Limit.FreeComparison
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential

/-! # Finite differences of bond exponentials retain the multiplicities -/

open scoped Classical

namespace Phi44.Proofs.GPPSLimit

/-- The positive-direction difference quotient of the exponential. -/
@[expose] public noncomputable def expDifference (h x : ℝ) : ℝ :=
  (Real.exp (h * x) - 1) / h

/-- The error bound holds for all spin products, including products larger
than the reciprocal difference step. -/
public theorem expDifference_error {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (x : ℝ) :
    |expDifference h x - x| ≤ 3 * h * |x| ^ 2 * Real.exp |x| := by
  have heq : expDifference h x - x = (Real.exp (h * x) - 1 - h * x) / h := by
    unfold expDifference
    field_simp
  rw [heq, abs_div, abs_of_nonneg hh.le, div_le_iff₀ hh]
  have hnon := abs_nonneg x
  have hle : |h * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg hh.le]
    exact mul_le_of_le_one_left hnon hh₁
  have hex : 1 ≤ Real.exp |x| := Real.one_le_exp hnon
  by_cases hs : |h * x| ≤ 1
  · have hb := Real.abs_exp_sub_one_sub_id_le hs
    have hc : (h * x) ^ 2 ≤ 3 * h * |x| ^ 2 * Real.exp |x| * h := by
      calc
        _ = h ^ 2 * |x| ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ (h ^ 2 * |x| ^ 2) * Real.exp |x| :=
          le_mul_of_one_le_right (by positivity) hex
        _ ≤ _ := by
          have hd : 0 ≤ h ^ 2 * |x| ^ 2 * Real.exp |x| := by positivity
          nlinarith only [hd]
    exact hb.trans hc
  · have ha : Real.exp (h * x) ≤ Real.exp |x| :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans hle)
    have hx : |h * x| ≤ Real.exp |x| :=
      hle.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have hsum : |Real.exp (h * x) - 1 - h * x| ≤ 3 * Real.exp |x| := by
      calc
        _ ≤ |Real.exp (h * x) - 1| + |h * x| := abs_sub _ _
        _ ≤ (|Real.exp (h * x)| + |(1 : ℝ)|) + |h * x| :=
          add_le_add (abs_sub _ _) le_rfl
        _ ≤ _ := by rw [abs_of_nonneg (Real.exp_nonneg _), abs_one]; linarith only [ha, hex, hx]
    have hlarge : 1 ≤ h * |x| := by
      simpa only [abs_mul, abs_of_nonneg hh.le] using (le_of_not_ge hs)
    have hsq := one_le_pow₀ (a := h * |x|) hlarge (n := 2)
    have hb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 3 * Real.exp |x| by positivity)
    exact hsum.trans (by nlinarith only [hb])

/-- Every factor can be bounded uniformly in a small step, with an error
that carries a factor of the step. -/
public theorem expDifference_envelope {h S : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hS : 0 ≤ S)
    {x : ℝ} (hx : |x| ≤ S) :
    |x| ≤ 4 * Real.exp (3 * S) ∧ |expDifference h x| ≤ 4 * Real.exp (3 * S) ∧
      |expDifference h x - x| ≤ h * (4 * Real.exp (3 * S)) := by
  have hxe : |x| ≤ Real.exp S := hx.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have he : Real.exp S ≤ Real.exp (3 * S) := Real.exp_le_exp.mpr (by linarith only [hS])
  have hs : |x| ^ 2 ≤ (Real.exp S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxe _
  have hx3 : |x| ^ 2 * Real.exp |x| ≤ Real.exp (3 * S) := by
    calc
      _ ≤ (Real.exp S) ^ 2 * Real.exp S :=
        mul_le_mul hs (Real.exp_le_exp.mpr hx) (Real.exp_nonneg _) (sq_nonneg _)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num; ring_nf
  have herr := (expDifference_error hh hh₁ x).trans (show _ ≤ 3 * h * Real.exp (3 * S) by
    rw [mul_assoc (3 * h)]
    exact mul_le_mul_of_nonneg_left hx3 (by positivity))
  refine ⟨(hxe.trans he).trans ?_, ?_, herr.trans ?_⟩
  · linarith only [Real.exp_nonneg (3 * S)]
  · have htri := abs_add_le (expDifference h x - x) x
    rw [sub_add_cancel] at htri
    have hh3 : 3 * h * Real.exp (3 * S) ≤ 3 * Real.exp (3 * S) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh₁ (by norm_num))
        (Real.exp_nonneg _)).trans_eq (by ring)
    linarith only [htri, herr, hxe.trans he, hh3]
  · nlinarith only [show 0 ≤ h * Real.exp (3 * S) by positivity]

private theorem product_difference_bound {ι : Type*}
    (I : Finset ι) (f g : ι → ℝ) {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (hf : ∀ i ∈ I, |f i| ≤ B) (hg : ∀ i ∈ I, |g i| ≤ B)
    (he : ∀ i ∈ I, |f i - g i| ≤ h * B) :
    |(∏ i ∈ I, f i) - ∏ i ∈ I, g i| ≤ h * I.card * B ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have h' := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj)) (fun j hj => he j (Finset.mem_insert_of_mem hj))
    have hg' : |∏ j ∈ I, g j| ≤ B ^ I.card := by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, pow_succ]
    have hsub :
        f i * (∏ j ∈ I, f j) - g i * (∏ j ∈ I, g j) =
          f i * ((∏ j ∈ I, f j) - ∏ j ∈ I, g j) + (f i - g i) * (∏ j ∈ I, g j) := by ring
    rw [hsub]
    calc
      _ ≤ |f i * ((∏ j ∈ I, f j) - ∏ j ∈ I, g j)| + |(f i - g i) * (∏ j ∈ I, g j)| :=
        abs_add_le _ _
      _ ≤ B * (h * I.card * B ^ I.card) + (h * B) * B ^ I.card := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (hf i (Finset.mem_insert_self _ _)) h' (abs_nonneg _) hB)
          (mul_le_mul (he i (Finset.mem_insert_self _ _)) hg' (abs_nonneg _) (mul_nonneg hh hB))
      _ = _ := by ring

/-- The product approximation is uniform after weighting by an exponential
envelope in the common upper bound on the absolute spin products. -/
public theorem product_expDifference_error {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    {h S : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hS : 0 ≤ S)
    (hf : ∀ i ∈ I, |f i| ≤ S) :
    |(∏ i ∈ I, expDifference h (f i)) - ∏ i ∈ I, f i| ≤
      h * I.card * (4 * Real.exp (3 * S)) ^ I.card :=
  product_difference_bound I _ _ hh.le (by positivity)
    (fun i hi => (expDifference_envelope hh hh₁ hS (hf i hi)).2.1)
    (fun i hi => (expDifference_envelope hh hh₁ hS (hf i hi)).1)
    (fun i hi => (expDifference_envelope hh hh₁ hS (hf i hi)).2.2)

@[expose] public noncomputable def bondValue (e : Site × Fin 4) (φ : Field) : ℝ :=
  φ e.1 * φ (e.1 + unitVec e.2)

@[expose] public noncomputable def differenceWeakening {ι : Type*} (u : ι → Site × Fin 4)
    (A : Finset ι) (h : ℝ) (e : Site × Fin 4) : ℝ :=
  1 - h * ((A.filter fun i => u i = e).card : ℝ)

/-- The finite difference approximation is a finite linear combination
of the bond exponentials used in the free-state comparison. Each
exponential has weakening coefficients in the allowed interval. -/
public theorem product_expDifference_expansion {ι : Type*} (I : Finset ι)
    (E : Finset (Site × Fin 4)) (u : ι → Site × Fin 4)
    (hu : ∀ i ∈ I, u i ∈ E) (h : ℝ) (φ : Field) :
    (∏ i ∈ I, expDifference h (bondValue (u i) φ)) * Real.exp (weakeningLog E (fun _ => 1) φ) =
      ∑ A ∈ I.powerset, (h⁻¹ ^ I.card * (-1) ^ A.card) *
        Real.exp (weakeningLog E (differenceWeakening u (I \ A) h) φ) := by
  classical
  have hlog (A : Finset ι) :
      weakeningLog E (differenceWeakening u (I \ A) h) φ =
        weakeningLog E (fun _ => 1) φ + ∑ i ∈ I \ A, h * bondValue (u i) φ := by
    have h := Finset.sum_fiberwise_of_maps_to'
      (s := I \ A) (t := E) (g := u) (fun i hi => hu i (Finset.mem_sdiff.mp hi).1)
      (fun e => h * bondValue e φ)
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    rw [← h]
    unfold weakeningLog differenceWeakening bondValue
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  simp only [expDifference, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_sub, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.prod_const_one, mul_one, ← Real.exp_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [hlog, Real.exp_add]
  ring

public theorem differenceWeakening_mem_Icc {ι : Type*} (I A : Finset ι) (u : ι → Site × Fin 4)
    {h : ℝ} (hh : 0 ≤ h) (hI : h * I.card ≤ 1) (e : Site × Fin 4) :
    differenceWeakening u (I \ A) h e ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hc : ((I \ A).filter fun i => u i = e).card ≤ I.card :=
    Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  unfold differenceWeakening
  exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hh).trans hI),
    sub_le_self _ (mul_nonneg hh (Nat.cast_nonneg _))⟩

end Phi44.Proofs.GPPSLimit
