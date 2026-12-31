module

public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Split
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cumulants of two groups of sites with small covariances

Paper `paper/phi44eps.tex`, line 1020: "The cumulant is a sum of products of moments. If we replace every moment by the product of the moments of its two parts in the groups, we get the cumulant of a field
in which the groups are independent, and this is zero. By (e.ferro.cov) and (e.ferro.moments) each replacement changes the sum by at most" a constant times the largest covariance between points of
different groups. The constant depends only on the number of points and on a bound of the second moments. All is stated for a law with the inequalities of Lemma 5.1, on any set of sites.

* `abs_signedCumulant_le`: the bound.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace Phi44Eps.Proofs.FiniteSet

/-- A bound of all moments of order at most `m`, if the second moments are at most `M`. -/
noncomputable def momentBound (m : ℕ) (M : ℝ) : ℝ := ∑ q ∈ range (m + 1), (1 + q * (1 + (2 * q - 1).doubleFactorial * M ^ q))

/-- The constant of `abs_signedCumulant_le`. -/
noncomputable def cumulantConst (m : ℕ) (M : ℝ) : ℝ :=
  ∑ _π : Finpartition (univ : Finset (Fin m)), (m.factorial : ℝ) * (m * momentBound m M ^ m * (m * (m * momentBound m M)))

private theorem momentBound_term_nonneg {M : ℝ} (hM : 0 ≤ M) (q : ℕ) : 0 ≤ 1 + q * (1 + (2 * q - 1).doubleFactorial * M ^ q) := by positivity

private theorem le_momentBound {m q : ℕ} (hq : q ≤ m) {M : ℝ} (hM : 0 ≤ M) : 1 + q * (1 + (2 * q - 1).doubleFactorial * M ^ q) ≤ momentBound m M :=
  single_le_sum (f := fun q : ℕ => 1 + q * (1 + (2 * q - 1).doubleFactorial * M ^ q)) (fun q _ => momentBound_term_nonneg hM q)
    (mem_range.2 (Nat.lt_succ_of_le hq))

private theorem one_le_momentBound (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : 1 ≤ momentBound m M := by
  simpa using le_momentBound (Nat.zero_le m) hM

theorem cumulantConst_nonneg (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ cumulantConst m M := by
  have h := zero_le_one.trans (one_le_momentBound m hM)
  exact sum_nonneg fun _ _ => by positivity

section Law

variable {X : Type*} {μ : Measure (X → ℝ)} {M : ℝ}

private theorem integral_pow_le (hG : GaussianMomentBounds μ) (hM : ∀ x, pairMoment μ x x ≤ M) (h0 : ∀ x, 0 ≤ pairMoment μ x x) (x : X) {q : ℕ} (hq : 1 ≤ q) :
    ∫ φ, φ x ^ (2 * q) ∂μ ≤ (2 * q - 1).doubleFactorial * M ^ q := by
  have h := (hG {x} fun _ => 1).1 q hq
  simp only [linearSum, absQuadratic, sum_singleton, one_mul, abs_one, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 x) (hM x) q) (Nat.cast_nonneg _))

private theorem abs_prod_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a : ι → ℝ) : ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 + a i ^ (2 * #s)) := by
  obtain ⟨k, hk, hmax⟩ := exists_max_image s (fun i => |a i|) hs
  calc ∏ i ∈ s, a i ≤ |∏ i ∈ s, a i| := le_abs_self _
    _ = ∏ i ∈ s, |a i| := abs_prod s a
    _ ≤ |a k| ^ #s := (prod_le_prod₀ (fun i _ => abs_nonneg _) hmax).trans_eq (prod_const _)
    _ ≤ 1 + a k ^ (2 * #s) := by
        rw [mul_comm, pow_mul, ← sq_abs, abs_pow]
        nlinarith [sq_nonneg (|a k| ^ #s - 1), pow_nonneg (abs_nonneg (a k)) #s]
    _ ≤ ∑ i ∈ s, (1 + a i ^ (2 * #s)) := single_le_sum (f := fun i => 1 + a i ^ (2 * #s))
        (fun i _ => add_nonneg zero_le_one ((even_two_mul _).pow_nonneg _)) hk

private theorem spinMoment_nonneg (hGr : GriffithsInequalities μ) {ι : Type*} (s : Finset ι) (x : ι → X) : 0 ≤ spinMoment μ s x := by
  rw [FreeInequalities.spinMoment_eq_fin]
  exact (hGr _ 0 _ ![]).1

/-- All moments of order at most `m` are bounded. -/
private theorem spinMoment_le (hμ : HasExpMoments μ) (hG : GaussianMomentBounds μ) (hM0 : 0 ≤ M) (hM : ∀ x, pairMoment μ x x ≤ M)
    (h0 : ∀ x, 0 ≤ pairMoment μ x x) {ι : Type*} (s : Finset ι) (x : ι → X) {m : ℕ} (hs : #s ≤ m) : spinMoment μ s x ≤ momentBound m M := by
  have hP := hμ.1
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa [spinMoment] using one_le_momentBound m hM0
  have hq : 1 ≤ #s := hne.card_pos
  have hi (i : ι) : Integrable (fun φ : X → ℝ => φ (x i) ^ (2 * #s)) μ := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using FreeInequalities.integrable_prod hμ (univ : Finset (Fin (2 * #s))) fun _ => x i
  calc spinMoment μ s x ≤ ∫ φ, ∑ i ∈ s, (1 + φ (x i) ^ (2 * #s)) ∂μ :=
        integral_mono (FreeInequalities.integrable_prod hμ s x) (integrable_finsetSum _ fun i _ => (integrable_const 1).add (hi i)) fun φ => abs_prod_le hne _
    _ = ∑ i ∈ s, (1 + ∫ φ, φ (x i) ^ (2 * #s) ∂μ) := by
        rw [integral_finsetSum s (f := fun i (φ : X → ℝ) => 1 + φ (x i) ^ (2 * #s)) fun i _ => (integrable_const 1).add (hi i)]
        refine sum_congr rfl fun i _ => ?_
        rw [integral_add (integrable_const 1) (hi i)]
        simp
    _ ≤ ∑ _i ∈ s, (1 + (2 * #s - 1).doubleFactorial * M ^ #s) := sum_le_sum fun i _ => by
        gcongr
        exact integral_pow_le hG hM h0 _ hq
    _ = #s * (1 + (2 * #s - 1).doubleFactorial * M ^ #s) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := le_trans (by linarith) (le_momentBound hs hM0)

/-- The change of one moment, if it is replaced by the product of the moments of its two parts. -/
private theorem spinMoment_split (hμ : HasExpMoments μ) (hGr : GriffithsInequalities μ) (hC : CovarianceBound μ) (hG : GaussianMomentBounds μ) (hM0 : 0 ≤ M)
    (hM : ∀ x, pairMoment μ x x ≤ M) (h0 : ∀ x, 0 ≤ pairMoment μ x x) {ι : Type*} (s t : Finset ι) (x : ι → X) {m : ℕ} (hs : #s ≤ m) (ht : #t ≤ m)
    (hst : #s + #t ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i ∈ s, ∀ j ∈ t, pairMoment μ (x i) (x j) ≤ δ) :
    0 ≤ ∫ φ, (∏ i ∈ s, φ (x i)) * ∏ j ∈ t, φ (x j) ∂μ - spinMoment μ s x * spinMoment μ t x ∧
    ∫ φ, (∏ i ∈ s, φ (x i)) * ∏ j ∈ t, φ (x j) ∂μ - spinMoment μ s x * spinMoment μ t x ≤ m * (m * momentBound m M) * δ := by
  have hB := zero_le_one.trans (one_le_momentBound m hM0)
  let y : Fin #s → X := fun j => x (s.equivFin.symm j)
  let z : Fin #t → X := fun j => x (t.equivFin.symm j)
  have ey (φ : X → ℝ) : ∏ i ∈ s, φ (x i) = ∏ i, φ (y i) := by
    rw [← prod_coe_sort s, ← s.equivFin.symm.prod_comp]
  have ez (φ : X → ℝ) : ∏ i ∈ t, φ (x i) = ∏ i, φ (z i) := by
    rw [← prod_coe_sort t, ← t.equivFin.symm.prod_comp]
  have hcov := FreeInequalities.covariance_prod hμ univ univ y z
  rw [← FreeInequalities.integral_prod_mul_prod] at hcov
  have e : ∫ φ, (∏ i ∈ s, φ (x i)) * ∏ j ∈ t, φ (x j) ∂μ - spinMoment μ s x * spinMoment μ t x =
      cov[fun φ => ∏ i, φ (y i), fun φ => ∏ j, φ (z j); μ] := by
    rw [hcov]
    simp only [spinMoment, ey, ez]
  rw [e]
  refine ⟨(hGr _ _ y z).2, (hC _ _ y z).trans ?_⟩
  have hterm (i : Fin #s) (j : Fin #t) : pairMoment μ (y i) (z j) * ∫ φ, (∏ i' ∈ univ.erase i, φ (y i')) * ∏ j' ∈ univ.erase j, φ (z j') ∂μ ≤
      δ * momentBound m M := by
    rw [FreeInequalities.integral_prod_mul_prod]
    refine mul_le_mul (hδ _ (s.equivFin.symm i).2 _ (t.equivFin.symm j).2) (spinMoment_le hμ hG hM0 hM h0 _ _ ?_) (spinMoment_nonneg hGr _ _) hδ0
    rw [card_disjSum]
    refine le_trans (add_le_add (card_le_univ _) (card_le_univ _)) ?_
    simpa using hst
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (#s : ℝ) ≤ m := by exact_mod_cast hs
  have h2 : (#t : ℝ) ≤ m := by exact_mod_cast ht
  calc (#s : ℝ) * (#t * (δ * momentBound m M)) ≤ m * (m * (δ * momentBound m M)) := by gcongr
    _ = _ := by ring

end Law

/-- The change of a product of numbers in `[0,B]`, if each of them decreases by at most `η`. -/
private theorem prod_sub_prod_le {κ : Type*} (P : Finset κ) {a a' : κ → ℝ} {B η : ℝ} (hB : 1 ≤ B) (h0 : ∀ q, 0 ≤ a' q) (h1 : ∀ q, a' q ≤ a q)
    (h2 : ∀ q, a q ≤ B) (h3 : ∀ q, a q - a' q ≤ η) :
    0 ≤ ∏ q ∈ P, a q - ∏ q ∈ P, a' q ∧ ∏ q ∈ P, a q - ∏ q ∈ P, a' q ≤ #P * B ^ #P * η := by
  classical
  have hB0 := zero_le_one.trans hB
  refine ⟨sub_nonneg.2 (prod_le_prod₀ (fun q _ => h0 q) fun q _ => h1 q), ?_⟩
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hq ih =>
    have hη : 0 ≤ η := (sub_nonneg.2 (h1 q)).trans (h3 q)
    have h4 : ∏ q ∈ P, a' q ≤ B ^ #P := (prod_le_prod₀ (fun q _ => h0 q) fun q _ => (h1 q).trans (h2 q)).trans_eq (prod_const _)
    have h5 : 0 ≤ ∏ q ∈ P, a' q := prod_nonneg fun q _ => h0 q
    have h6 : 0 ≤ ∏ q ∈ P, a q - ∏ q ∈ P, a' q := sub_nonneg.2 (prod_le_prod₀ (fun q _ => h0 q) fun q _ => h1 q)
    rw [prod_insert hq, prod_insert hq, card_insert_of_notMem hq]
    push_cast
    calc a q * ∏ q ∈ P, a q - a' q * ∏ q ∈ P, a' q = a q * (∏ q ∈ P, a q - ∏ q ∈ P, a' q) + (a q - a' q) * ∏ q ∈ P, a' q := by ring
      _ ≤ B * (#P * B ^ #P * η) + η * B ^ #P :=
          add_le_add (mul_le_mul (h2 q) ih h6 hB0) (mul_le_mul (h3 q) h4 h5 hη)
      _ ≤ B * (#P * B ^ #P * η) + η * B ^ (#P + 1) := by
        gcongr
        exact Nat.le_succ _
      _ = _ := by ring

/-- **Two groups of points** (line 1020): if all covariances between the points in `S` and the others are at most `δ`, then the cumulant is at most a constant times `δ`. -/
theorem abs_signedCumulant_le {X : Type*} {μ : Measure (X → ℝ)} {M : ℝ} (hμ : HasExpMoments μ) (hGr : GriffithsInequalities μ) (hC : CovarianceBound μ)
    (hG : GaussianMomentBounds μ) (hM0 : 0 ≤ M) (hM : ∀ x, pairMoment μ x x ≤ M) {m : ℕ} (x : Fin m → X) {S : Finset (Fin m)} (hS : S.Nonempty) (hS' : S ≠ univ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i ∈ S, ∀ j ∉ S, pairMoment μ (x i) (x j) ≤ δ) : |signedCumulant μ x| ≤ cumulantConst m M * δ := by
  have hP := hμ.1
  have hB := one_le_momentBound m hM0
  have h0 (y : X) : 0 ≤ pairMoment μ y y := by
    rw [FreeInequalities.pairMoment_eq]
    exact spinMoment_nonneg hGr _ _
  set B := momentBound m M with hBdef
  let a : Finset (Fin m) → ℝ := fun Q => spinMoment μ Q x
  let a' : Finset (Fin m) → ℝ := fun Q => a (Q ∩ S) * a (Q \ S)
  have hcard (Q : Finset (Fin m)) : #Q ≤ m := by simpa using card_le_univ Q
  have ha0 (Q : Finset (Fin m)) : 0 ≤ a Q := spinMoment_nonneg hGr Q x
  have hsplit (Q : Finset (Fin m)) : 0 ≤ a Q - a' Q ∧ a Q - a' Q ≤ m * (m * B) * δ := by
    have h := spinMoment_split hμ hGr hC hG hM0 hM h0 (Q ∩ S) (Q \ S) x (hcard _) (hcard _) (by rw [card_inter_add_card_sdiff]; exact hcard Q) hδ0
      fun i hi j hj => hδ i (mem_inter.1 hi).2 j (mem_sdiff.1 hj).2
    simp only [prod_inter_mul_prod_sdiff] at h
    exact h
  have hzero : partitionCumulant a' = 0 := by
    refine partitionCumulantSplit (Fin m) a' S hS hS' ?_ fun Q => ?_
    · simp [a', a, spinMoment]
    · have e1 : a ∅ = 1 := by simp [a, spinMoment]
      have e2 : (Q ∩ S) ∩ S = Q ∩ S := by rw [inter_assoc, inter_self]
      have e3 : (Q ∩ S) \ S = ∅ := sdiff_eq_empty_iff_subset.2 inter_subset_right
      have e4 : (Q \ S) ∩ S = ∅ := sdiff_inter_self S Q
      have e5 : (Q \ S) \ S = Q \ S := sdiff_idem Q S
      simp only [a', e2, e3, e4, e5, e1, one_mul, mul_one]
  have hcum : jointCumulant μ (fun i φ => φ (x i)) = partitionCumulant a - partitionCumulant a' := by
    rw [hzero, sub_zero]
    rfl
  rw [signedCumulant, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hcum, partitionCumulant, partitionCumulant, ← sum_sub_distrib, cumulantConst, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  have hπ : #π.parts ≤ m := by simpa using π.card_parts_le_card
  obtain ⟨h1, h2⟩ := prod_sub_prod_le π.parts (a := a) (a' := a') hB (fun Q => mul_nonneg (ha0 _) (ha0 _)) (fun Q => sub_nonneg.1 (hsplit Q).1)
    (fun Q => spinMoment_le hμ hG hM0 hM h0 Q x (hcard Q)) fun Q => (hsplit Q).2
  rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_of_nonneg h1, mul_assoc]
  have h3 : ((#π.parts - 1).factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le ((Nat.sub_le _ _).trans hπ)
  have h4 : (#π.parts : ℝ) ≤ m := by exact_mod_cast hπ
  have hB0 := zero_le_one.trans hB
  refine mul_le_mul h3 (h2.trans ?_) h1 (Nat.cast_nonneg _)
  rw [mul_assoc (m * B ^ m : ℝ)]
  gcongr

end Phi44Eps.Proofs.FiniteSet
