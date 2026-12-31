module

public import SigmaModel.Proofs.Step.FormalBounds.WickHeat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Cancellation of disconnected Wick products (L2050–L2055)

When the covariance vanishes between two noise supports, the heat exponential
factorizes on the product of the two polynomials.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open MvPolynomial

variable {X X' : Type}

private theorem legCov_symm (C : X → X → ℝ) (a b : Leg X X') :
    legCov C a b = legCov C b a := by
  cases a <;> cases b <;> simp [legCov, add_comm]

private theorem letterPoly_symm (a b : Leg X X') : letterPoly a b = letterPoly b a := by
  cases a <;> cases b <;> simp [letterPoly, Sym2.eq_swap]

private theorem letterJoin_symm (C : X → X → ℝ) (s t : Sym2 (Leg X X')) :
    letterJoin C s t = letterJoin C t s := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      simp only [letterJoin, Sym2.lift₂_mk]
      rw [legCov_symm C c a, legCov_symm C c b, legCov_symm C d a, legCov_symm C d b,
        letterPoly_symm d b, letterPoly_symm d a, letterPoly_symm c b, letterPoly_symm c a]
      ring

/-- The heat product rule has no cross term when all the joined letters vanish. -/
theorem heat_mul_of_join_zero (n : ℕ) (C : X → X → ℝ) (p q : WickPolynomial X X')
    (h : ∀ s ∈ p.vars, ∀ t ∈ q.vars, letterJoin C s t = 0) :
    gramHeat n C (p * q) = gramHeat n C p * q + p * gramHeat n C q := by
  classical
  let S := p.vars ∪ q.vars
  have hcross (s t : Sym2 (Leg X X')) :
      letterJoin C s t * (pderiv s p * pderiv t q) = 0 := by
    by_cases hs : s ∈ p.vars
    · by_cases ht : t ∈ q.vars
      · rw [h s hs t ht, zero_mul]
      · rw [pderiv_eq_zero_of_notMem_vars ht, mul_zero, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hs, zero_mul, mul_zero]
  have hcross' (s t : Sym2 (Leg X X')) :
      letterJoin C s t * (pderiv t p * pderiv s q) = 0 := by
    rw [letterJoin_symm]
    exact hcross t s
  have hterm (s t : Sym2 (Leg X X')) :
      letterJoin C s t * pderiv s (pderiv t (p * q)) =
        (letterJoin C s t * pderiv s (pderiv t p)) * q +
          p * (letterJoin C s t * pderiv s (pderiv t q)) := by
    simp only [pderiv_mul, map_add]
    calc
      _ = (letterJoin C s t * pderiv s (pderiv t p)) * q +
          p * (letterJoin C s t * pderiv s (pderiv t q)) +
          letterJoin C s t * (pderiv s p * pderiv t q) +
          letterJoin C s t * (pderiv t p * pderiv s q) := by ring
      _ = _ := by rw [hcross, hcross', add_zero, add_zero]
  rw [heat_eq_superset n C (p * q) S (vars_mul p q),
    heat_eq_superset n C p S Finset.subset_union_left,
    heat_eq_superset n C q S Finset.subset_union_right]
  simp only [hterm]
  simp only [pderiv_mul, smul_add, smul_mul_assoc, mul_smul_comm,
    Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  abel

/-- The noise coordinates appearing in a polynomial belong to the indicated set. -/
@[expose] def NoiseIn (A : Set X) (p : WickPolynomial X X') : Prop :=
  ∀ s ∈ p.vars, ∀ x : X, Leg.noise x ∈ s → x ∈ A

namespace NoiseIn

variable {A : Set X} {p q : WickPolynomial X X'}

theorem zero : NoiseIn A (0 : WickPolynomial X X') := by simp [NoiseIn]

theorem add (hp : NoiseIn A p) (hq : NoiseIn A q) : NoiseIn A (p + q) := by
  classical
  intro s hs x hx
  rcases Finset.mem_union.mp (vars_add_subset p q hs) with hs | hs
  · exact hp s hs x hx
  · exact hq s hs x hx

theorem mul (hp : NoiseIn A p) (hq : NoiseIn A q) : NoiseIn A (p * q) := by
  classical
  intro s hs x hx
  rcases Finset.mem_union.mp (vars_mul p q hs) with hs | hs
  · exact hp s hs x hx
  · exact hq s hs x hx

theorem smul (hp : NoiseIn A p) (a : ℝ) : NoiseIn A (a • p) := by
  by_cases ha : a = 0
  · simp [ha, zero]
  · intro s hs
    rw [Algebra.smul_def, algebraMap_eq, vars_C_mul a ha] at hs
    exact hp s hs

theorem sum {ι : Type*} (S : Finset ι) (F : ι → WickPolynomial X X')
    (hF : ∀ i ∈ S, NoiseIn A (F i)) : NoiseIn A (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A := A) (X' := X'))
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hF i (Finset.mem_insert_self _ _)) (ih fun j hj =>
      hF j (Finset.mem_insert_of_mem hj))

private theorem deriv_vars (s : Sym2 (Leg X X')) (p : WickPolynomial X X') :
    (pderiv s p).vars ⊆ p.vars := by
  classical
  intro t ht
  obtain ⟨m, hm, htm⟩ := (mem_vars_iff_mem_support t).mp ht
  apply (mem_vars_iff_mem_support t).mpr
  refine ⟨m + Finsupp.single s 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (mul_ne_zero_iff.mp hm).1
  · rw [Finsupp.mem_support_iff] at htm ⊢
    simp only [Finsupp.add_apply]
    omega

theorem deriv (hp : NoiseIn A p) (s : Sym2 (Leg X X')) : NoiseIn A (pderiv s p) :=
  fun t ht => hp t (deriv_vars s p ht)

private theorem letter (a b : Leg X X') (ha : ∀ x : X, Leg.noise x = a → x ∈ A)
    (hb : ∀ x : X, Leg.noise x = b → x ∈ A) : NoiseIn A (letterPoly a b) := by
  classical
  have hX : NoiseIn A (MvPolynomial.X s(a, b)) := by
    intro s hs x hx
    rw [vars_X, Finset.mem_singleton] at hs
    subst s
    rcases Sym2.mem_iff.mp hx with hx | hx
    · exact ha x hx
    · exact hb x hx
  cases a <;> cases b <;> first
    | exact hX
    | simp [letterPoly, NoiseIn]

theorem join (C : X → X → ℝ) (s t : Sym2 (Leg X X'))
    (hs : ∀ x : X, Leg.noise x ∈ s → x ∈ A) (ht : ∀ x : X, Leg.noise x ∈ t → x ∈ A) :
    NoiseIn A (letterJoin C s t) := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      have ha (x : X) (hx : Leg.noise x = a) : x ∈ A := hs x (Sym2.mem_iff.mpr (Or.inl hx))
      have hb (x : X) (hx : Leg.noise x = b) : x ∈ A := hs x (Sym2.mem_iff.mpr (Or.inr hx))
      have hc (x : X) (hx : Leg.noise x = c) : x ∈ A := ht x (Sym2.mem_iff.mpr (Or.inl hx))
      have hd (x : X) (hx : Leg.noise x = d) : x ∈ A := ht x (Sym2.mem_iff.mpr (Or.inr hx))
      exact (((letter b d hb hd).smul _).add ((letter b c hb hc).smul _)).add
        ((letter a d ha hd).smul _) |>.add ((letter a c ha hc).smul _)

theorem heat (hp : NoiseIn A p) (n : ℕ) (C : X → X → ℝ) : NoiseIn A (gramHeat n C p) := by
  unfold gramHeat
  apply add
  · exact sum _ _ fun s _ => (hp.deriv s).smul _
  · apply smul
    exact sum _ _ fun s hs => sum _ _ fun t ht =>
      (join C s t (hp s hs) (hp t ht)).mul ((hp.deriv t).deriv s)

theorem iterate (hp : NoiseIn A p) (n : ℕ) (C : X → X → ℝ) (k : ℕ) :
    NoiseIn A ((gramHeat n C)^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.heat n C

end NoiseIn

private theorem cross_join_zero {A B : Set X} (C : X → X → ℝ)
    (hC : ∀ x ∈ A, ∀ y ∈ B, C x y = 0 ∧ C y x = 0) (s t : Sym2 (Leg X X'))
    (hs : ∀ x : X, Leg.noise x ∈ s → x ∈ A) (ht : ∀ x : X, Leg.noise x ∈ t → x ∈ B) :
    letterJoin C s t = 0 := by
  have hz (a b : Leg X X') (ha : ∀ x : X, Leg.noise x = a → x ∈ A)
      (hb : ∀ x : X, Leg.noise x = b → x ∈ B) : legCov C a b = 0 := by
    cases a <;> cases b <;> simp [legCov, hC, ha, hb]
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      have ha (x : X) (hx : Leg.noise x = a) : x ∈ A := hs x (Sym2.mem_iff.mpr (Or.inl hx))
      have hb (x : X) (hx : Leg.noise x = b) : x ∈ A := hs x (Sym2.mem_iff.mpr (Or.inr hx))
      have hc (x : X) (hx : Leg.noise x = c) : x ∈ B := ht x (Sym2.mem_iff.mpr (Or.inl hx))
      have hd (x : X) (hx : Leg.noise x = d) : x ∈ B := ht x (Sym2.mem_iff.mpr (Or.inr hx))
      simp only [letterJoin, Sym2.lift₂_mk, hz a c ha hc, hz a d ha hd, hz b c hb hc,
        hz b d hb hd, zero_smul, add_zero]

theorem heat_independent {A B : Set X} (C : X → X → ℝ)
    (hC : ∀ x ∈ A, ∀ y ∈ B, C x y = 0 ∧ C y x = 0) (n : ℕ)
    {p q : WickPolynomial X X'} (hp : NoiseIn A p) (hq : NoiseIn B q) :
    gramHeat n C (p * q) = gramHeat n C p * q + p * gramHeat n C q :=
  heat_mul_of_join_zero n C p q (fun s hs t ht => cross_join_zero C hC s t (hp s hs) (hq t ht))

private theorem heat_sum {ι : Type*} (n : ℕ) (C : X → X → ℝ) (S : Finset ι)
    (F : ι → WickPolynomial X X') :
    gramHeat n C (∑ i ∈ S, F i) = ∑ i ∈ S, gramHeat n C (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [heat_zero]
  | insert i S hi ih => simp only [Finset.sum_insert hi, heat_add, ih]

private theorem heat_nsmul (n : ℕ) (C : X → X → ℝ) (k : ℕ) (p : WickPolynomial X X') :
    gramHeat n C (k • p) = k • gramHeat n C p := by
  rw [← Nat.cast_smul_eq_nsmul (R := ℝ), heat_smul, Nat.cast_smul_eq_nsmul]

theorem heat_iterate_independent {A B : Set X} (C : X → X → ℝ)
    (hC : ∀ x ∈ A, ∀ y ∈ B, C x y = 0 ∧ C y x = 0) (n : ℕ)
    {p q : WickPolynomial X X'} (hp : NoiseIn A p) (hq : NoiseIn B q) (k : ℕ) :
    (gramHeat n C)^[k] (p * q) =
      ∑ ij ∈ Finset.antidiagonal k, k.choose ij.1 •
        ((gramHeat n C)^[ij.1] p * (gramHeat n C)^[ij.2] q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, heat_sum,
      Finset.sum_antidiagonal_choose_succ_nsmul
        (fun i j => (gramHeat n C)^[i] p * (gramHeat n C)^[j] q) k]
    have hterm (ij : ℕ × ℕ) :
        gramHeat n C ((gramHeat n C)^[ij.1] p * (gramHeat n C)^[ij.2] q) =
          (gramHeat n C)^[ij.1 + 1] p * (gramHeat n C)^[ij.2] q +
          (gramHeat n C)^[ij.1] p * (gramHeat n C)^[ij.2 + 1] q := by
      rw [heat_independent C hC n (hp.iterate n C ij.1) (hq.iterate n C ij.2)]
      simp only [Function.iterate_succ_apply']
    simp only [heat_nsmul, hterm, nsmul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro ij hij
    have hs : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    rw [← show k - ij.1 = ij.2 by omega, Nat.choose_symm (by omega : ij.1 ≤ k)]

private theorem factorial_weight (k i j : ℕ) (h : i + j = k)
    (p q : WickPolynomial X X') :
    ((k.factorial : ℝ)⁻¹) • (k.choose i • (p * q)) =
      ((i.factorial : ℝ)⁻¹ • p) * ((j.factorial : ℝ)⁻¹ • q) := by
  rw [← Nat.cast_smul_eq_nsmul (R := ℝ), smul_smul, smul_mul_smul_comm]
  congr 1
  have h' := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [h] at h'
  have hf : (k.choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = k.factorial := by
    have he : k.choose i = k.choose j := by
      rw [← show k - i = j by omega, Nat.choose_symm (by omega : i ≤ k)]
    rw [he]
    exact_mod_cast h'
  have hi : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp
  linarith

private theorem exponential_product_sum (n : ℕ) (C : X → X → ℝ)
    (p q : WickPolynomial X X') :
    (∑ k ∈ Finset.range (p.totalDegree + q.totalDegree + 1),
      ∑ ij ∈ Finset.antidiagonal k,
        (((ij.1.factorial : ℝ)⁻¹) • (gramHeat n C)^[ij.1] p) *
          (((ij.2.factorial : ℝ)⁻¹) • (gramHeat n C)^[ij.2] q)) =
      (∑ i ∈ Finset.range (p.totalDegree + 1), (i.factorial : ℝ)⁻¹ • (gramHeat n C)^[i] p) *
        (∑ j ∈ Finset.range (q.totalDegree + 1), (j.factorial : ℝ)⁻¹ • (gramHeat n C)^[j] q) := by
  classical
  let S := Finset.range (p.totalDegree + q.totalDegree + 1)
  let T := S.biUnion (fun k => Finset.antidiagonal k)
  let U := Finset.range (p.totalDegree + 1) ×ˢ Finset.range (q.totalDegree + 1)
  let f := fun ij : ℕ × ℕ => (((ij.1.factorial : ℝ)⁻¹) • (gramHeat n C)^[ij.1] p) *
    (((ij.2.factorial : ℝ)⁻¹) • (gramHeat n C)^[ij.2] q)
  have hd : (↑S : Set ℕ).PairwiseDisjoint (fun k => Finset.antidiagonal k) := by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr (fun ij hi hj =>
      h ((Finset.mem_antidiagonal.mp hi).symm.trans (Finset.mem_antidiagonal.mp hj)))
  have hUT : U ⊆ T := by
    intro ij hij
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hij
    have h1' := Finset.mem_range.mp h1
    have h2' := Finset.mem_range.mp h2
    exact Finset.mem_biUnion.mpr ⟨ij.1 + ij.2, Finset.mem_range.mpr (by omega),
      Finset.mem_antidiagonal.mpr rfl⟩
  have hz (ij : ℕ × ℕ) (hn : ij ∉ U) : f ij = 0 := by
    simp only [U, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hn
    rcases hn with h1 | h2
    · simp [f, heat_iterate_zero n C ij.1 p (by omega)]
    · simp [f, heat_iterate_zero n C ij.2 q (by omega)]
  change (∑ k ∈ S, ∑ ij ∈ Finset.antidiagonal k, f ij) = _
  rw [← Finset.sum_biUnion hd, ← Finset.sum_subset hUT (fun ij _ hn => hz ij hn)]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_product _ _ _

theorem polyMean_independent {A B : Set X} (C : X → X → ℝ)
    (hC : ∀ x ∈ A, ∀ y ∈ B, C x y = 0 ∧ C y x = 0) (n : ℕ)
    {p q : WickPolynomial X X'} (hp : NoiseIn A p) (hq : NoiseIn B q) :
    polyMean n C (p * q) = polyMean n C p * polyMean n C q := by
  classical
  rw [polyMean_fixed n C (p * q) (p.totalDegree + q.totalDegree) (totalDegree_mul _ _)]
  unfold polyMean
  rw [← map_mul]
  congr 1
  calc
    _ = ∑ k ∈ Finset.range (p.totalDegree + q.totalDegree + 1),
        ∑ ij ∈ Finset.antidiagonal k,
          (((ij.1.factorial : ℝ)⁻¹) • (gramHeat n C)^[ij.1] p) *
            (((ij.2.factorial : ℝ)⁻¹) • (gramHeat n C)^[ij.2] q) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [heat_iterate_independent C hC n hp hq k, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ij hij =>
        factorial_weight k ij.1 ij.2 (Finset.mem_antidiagonal.mp hij) _ _
    _ = _ := exponential_product_sum n C p q

private theorem legCov_agree {A : Set X} {C C' : X → X → ℝ}
    (hC : ∀ x ∈ A, ∀ y ∈ A, C x y = C' x y)
    (a b : Leg X X') (ha : ∀ x : X, Leg.noise x = a → x ∈ A)
    (hb : ∀ x : X, Leg.noise x = b → x ∈ A) :
    legCov C a b = legCov C' a b := by
  cases a <;> cases b <;> simp [legCov, hC, ha, hb]

private theorem trace_agree {A : Set X} {C C' : X → X → ℝ}
    (hC : ∀ x ∈ A, ∀ y ∈ A, C x y = C' x y) (n : ℕ) (s : Sym2 (Leg X X'))
    (hs : ∀ x : X, Leg.noise x ∈ s → x ∈ A) :
    letterTrace n C s = letterTrace n C' s := by
  induction s using Sym2.ind with
  | _ a b =>
    change (n : ℝ) * legCov C a b = (n : ℝ) * legCov C' a b
    rw [legCov_agree hC a b (fun x hx => hs x (Sym2.mem_iff.mpr (Or.inl hx)))
      (fun x hx => hs x (Sym2.mem_iff.mpr (Or.inr hx)))]

private theorem join_agree {A : Set X} {C C' : X → X → ℝ}
    (hC : ∀ x ∈ A, ∀ y ∈ A, C x y = C' x y) (s t : Sym2 (Leg X X'))
    (hs : ∀ x : X, Leg.noise x ∈ s → x ∈ A) (ht : ∀ x : X, Leg.noise x ∈ t → x ∈ A) :
    letterJoin C s t = letterJoin C' s t := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      have ha (x : X) (hx : Leg.noise x = a) : x ∈ A := hs x (Sym2.mem_iff.mpr (Or.inl hx))
      have hb (x : X) (hx : Leg.noise x = b) : x ∈ A := hs x (Sym2.mem_iff.mpr (Or.inr hx))
      have hc (x : X) (hx : Leg.noise x = c) : x ∈ A := ht x (Sym2.mem_iff.mpr (Or.inl hx))
      have hd (x : X) (hx : Leg.noise x = d) : x ∈ A := ht x (Sym2.mem_iff.mpr (Or.inr hx))
      simp only [letterJoin, Sym2.lift₂_mk, legCov_agree hC a c ha hc, legCov_agree hC a d ha hd,
        legCov_agree hC b c hb hc, legCov_agree hC b d hb hd]

theorem heat_noise_agree {A : Set X} {C C' : X → X → ℝ}
    (hC : ∀ x ∈ A, ∀ y ∈ A, C x y = C' x y) (n : ℕ) (p : WickPolynomial X X')
    (hp : NoiseIn A p) : gramHeat n C p = gramHeat n C' p := by
  unfold gramHeat
  congr 1
  · exact Finset.sum_congr rfl fun s hs => by rw [trace_agree hC n s (hp s hs)]
  · congr 1
    exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => by
      rw [join_agree hC s t (hp s hs) (hp t ht)]

theorem polyMean_noise_agree {A : Set X} {C C' : X → X → ℝ}
    (hC : ∀ x ∈ A, ∀ y ∈ A, C x y = C' x y) (n : ℕ) (p : WickPolynomial X X')
    (hp : NoiseIn A p) : polyMean n C p = polyMean n C' p := by
  have he (k : ℕ) : (gramHeat n C)^[k] p = (gramHeat n C')^[k] p := by
    induction k with
    | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        heat_noise_agree hC n _ (hp.iterate n C k), ih]
  simp only [polyMean, he]

end SigmaModel.FormalBoundsEstimates
