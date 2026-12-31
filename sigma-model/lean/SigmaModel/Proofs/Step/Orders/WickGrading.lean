module

public import SigmaModel.Proofs.Step.Orders.Grading

/-! Wick contraction preserves parity and the reduced alphabet (L1958–L1960). -/

public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction MvPolynomial

variable {X X' : Type}

abbrev P := MvPolynomial (Sym2 (Leg X X')) ℝ

private noncomputable def weight (s : Sym2 (Leg X X')) : ℕ := legDegree (Finsupp.single s 1)

private theorem weight_mk (a b : Leg X X') :
    weight s(a,b) = legCount a + legCount b := legDegree_single _ _

private theorem poly_sum {ι : Type*} {d : ℕ} (S : Finset ι) (f : ι → P (X := X) (X' := X'))
    (h : ∀ i ∈ S, GramGrade d (f i : Gram X X')) :
    GramGrade d ((∑ i ∈ S, f i : P) : Gram X X') := by
  intro m hm
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum] at hm
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  exact h i hi m (by simpa using hn)

private theorem poly_smul {d : ℕ} {F : P (X := X) (X' := X')}
    (h : GramGrade d (F : Gram X X')) (z : ℝ) :
    GramGrade d ((z • F : P) : Gram X X') := by
  rw [MvPolynomial.coe_smul]
  exact gramGrade_smul h z

private theorem pderiv_grade {d : ℕ} {F : P (X := X) (X' := X')}
    (h : GramGrade d (F : Gram X X')) (s : Sym2 (Leg X X')) :
    GramGrade (d + weight s) (pderiv s F : Gram X X') := by
  intro m hm
  rw [MvPolynomial.coeff_coe, coeff_pderiv] at hm
  obtain ⟨he, hs⟩ := h (m + Finsupp.single s 1) (by
    rw [MvPolynomial.coeff_coe]
    exact left_ne_zero_of_mul hm)
  rw [legDegree_add] at he
  rw [Finsupp.support_add_eq_union] at hs
  refine ⟨?_, fun t ht => hs t (Finset.mem_union_left _ ht)⟩
  change (legDegree m + weight s) % 2 = d % 2 at he
  omega

private theorem cov_legCount (C : X → X → ℝ) (a b : Leg X X')
    (h : legCov C a b ≠ 0) : legCount a + legCount b = 2 := by
  cases a <;> cases b <;> simp_all [legCov, legCount]

private theorem joined_grade (C : X → X → ℝ) (a b c d : Leg X X') :
    GramGrade ((legCount a + legCount b) + (legCount c + legCount d))
      ((legCov C a c • letterPoly b d : P) : Gram X X') := by
  by_cases h : legCov C a c = 0
  · simp [h, gramGrade_zero]
  · rw [MvPolynomial.coe_smul]
    apply gramGrade_congr (gramGrade_smul (gramGrade_letter b d) _)
    have he := cov_legCount C a c h
    omega

private theorem join_grade (C : X → X → ℝ) (s t : Sym2 (Leg X X')) :
    GramGrade (weight s + weight t) (letterJoin C s t : Gram X X') := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      simp only [letterJoin, Sym2.lift₂_mk, MvPolynomial.coe_add, weight_mk]
      have h1 := joined_grade C a b c d
      have h2 := joined_grade C a b d c
      have h3 := joined_grade C b a c d
      have h4 := joined_grade C b a d c
      rw [add_comm (legCount d) (legCount c)] at h2 h4
      rw [add_comm (legCount b) (legCount a)] at h3 h4
      exact gramGrade_add (gramGrade_add (gramGrade_add h1 h2) h3) h4

private theorem trace_grade (n : ℕ) (C : X → X → ℝ) {d : ℕ}
    {F : P (X := X) (X' := X')} (h : GramGrade d (F : Gram X X'))
    (s : Sym2 (Leg X X')) :
    GramGrade d ((letterTrace n C s • pderiv s F : P) : Gram X X') := by
  by_cases ht : letterTrace n C s = 0
  · simp [ht, gramGrade_zero]
  · have hw : weight s = 2 := by
      induction s using Sym2.ind with
      | _ a b =>
        rw [weight_mk]
        apply cov_legCount C a b
        intro hz
        exact ht (by simp [letterTrace, hz])
    exact gramGrade_congr (poly_smul (pderiv_grade h s) _) (by omega)

private theorem heat_grade (n : ℕ) (C : X → X → ℝ) {d : ℕ}
    {F : P (X := X) (X' := X')} (h : GramGrade d (F : Gram X X')) :
    GramGrade d (gramHeat n C F : Gram X X') := by
  unfold gramHeat
  rw [MvPolynomial.coe_add]
  apply gramGrade_add
  · exact poly_sum _ _ fun s _ => trace_grade n C h s
  · apply poly_smul
    apply poly_sum
    intro s _
    apply poly_sum
    intro t _
    rw [MvPolynomial.coe_mul]
    exact gramGrade_congr (gramGrade_mul (join_grade C s t)
      (pderiv_grade (pderiv_grade h t) s)) (by omega)

private theorem aeval_monomial_outer (m : Monomial X X') (c : ℝ) :
    MvPolynomial.aeval (fun s => if IsOuter s then MvPolynomial.X s else 0)
      (MvPolynomial.monomial m c : P) =
      if ∀ s ∈ m.support, IsOuter s then MvPolynomial.monomial m c else 0 := by
  rw [MvPolynomial.aeval_monomial]
  split_ifs with h
  · rw [MvPolynomial.monomial_eq]
    congr 1
    apply Finsupp.prod_congr
    intro s hs
    rw [ite_eq_left (h s hs)]
  · push Not at h
    obtain ⟨s, hs, hso⟩ := h
    have hz : (m.prod fun i k =>
        (if IsOuter i then MvPolynomial.X i else (0 : P)) ^ k) = 0 := by
      apply Finset.prod_eq_zero hs
      simp [hso, Finsupp.mem_support_iff.mp hs]
    rw [hz, mul_zero]

private theorem aeval_support {d : ℕ} {F : P (X := X) (X' := X')}
    (h : GramGrade d (F : Gram X X')) :
    let H : P := MvPolynomial.aeval (fun s => if IsOuter s then MvPolynomial.X s else 0) F
    GramGrade d (H : Gram X X') ∧
      ∀ m, H.coeff m ≠ 0 → ∀ s ∈ m.support, IsOuter s := by
  dsimp only
  rw [F.as_sum, map_sum]
  have hm (m : Monomial X X') (hm : m ∈ F.support) :
      GramGrade d ((MvPolynomial.monomial m (F.coeff m) : P) : Gram X X') := by
    intro l hl
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial] at hl
    split_ifs at hl with he
    · subst l
      exact h m (by simpa using hl)
    · contradiction
  constructor
  · apply poly_sum
    intro m hmem
    rw [aeval_monomial_outer]
    split_ifs
    · exact hm m hmem
    · simpa using gramGrade_zero (X := X) (X' := X') d
  · intro m hm s hs
    rw [MvPolynomial.coeff_sum] at hm
    obtain ⟨l, hl, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [aeval_monomial_outer] at hn
    split_ifs at hn with h
    · rw [MvPolynomial.coeff_monomial] at hn
      split_ifs at hn with he
      · subst l
        exact h s hs
      · contradiction
    · simp at hn

/-- Output of the polynomial Wick operation has the input parity
and only output-output letters. -/
theorem polyMean_grade (n : ℕ) (C : X → X → ℝ) {d : ℕ}
    {F : P (X := X) (X' := X')} (hF : GramGrade d (F : Gram X X')) :
    GramGrade d (polyMean n C F : Gram X X') ∧
      ∀ m, (polyMean n C F).coeff m ≠ 0 → ∀ s ∈ m.support, IsOuter s := by
  have hi (k : ℕ) : GramGrade d (((gramHeat n C)^[k] F : P) : Gram X X') := by
    induction k with
    | zero => exact hF
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact heat_grade n C ih
  unfold polyMean
  apply aeval_support
  exact poly_sum _ _ fun k _ => poly_smul (hi k) _

/-- The reduced outer alphabet consists of output-output letters. -/
theorem allowed_outer {s : Sym2 (Leg X X')} (ha : Allowed s) (ho : IsOuter s) :
    ∃ Y Z, s = s(Leg.out Y, Leg.out Z) := by
  induction s using Sym2.ind with
  | _ a b =>
    have h₁ := ho a (Sym2.mem_mk_left a b)
    have h₂ := ho b (Sym2.mem_mk_right a b)
    cases a <;> cases b <;> first | exact ⟨_, _, rfl⟩ | simp_all [Allowed]

theorem mean_grade (n : ℕ) (C : X → X → ℝ) {d : ℕ} {F : Gram X X'}
    (hF : GramGrade d F) :
    GramGrade d (gramMean n C F) ∧
      ∀ m, MvPowerSeries.coeff m (gramMean n C F) ≠ 0 →
        ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z) := by
  have h (m : Monomial X X') (hm : MvPowerSeries.coeff m F ≠ 0) :
      GramGrade d ((MvPolynomial.monomial m 1 : P) : Gram X X') := by
    intro l hl
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial] at hl
    split_ifs at hl with he
    · subst l
      exact hF m hm
    · contradiction
  constructor
  · unfold gramMean
    apply gramGrade_tsum
    intro m
    by_cases hm : MvPowerSeries.coeff m F = 0
    · rw [hm, zero_smul]
      exact gramGrade_zero _
    · exact gramGrade_smul (polyMean_grade n C (h m hm)).1 _
  · intro m hm s hs
    have he : ∃ l, MvPowerSeries.coeff l F *
        (polyMean n C (MvPolynomial.monomial l 1)).coeff m ≠ 0 := by
      by_contra! he
      exact hm (by simp [gramMean, coeff_gramSum, MvPolynomial.coeff_coe, he])
    obtain ⟨l, hl⟩ := he
    have ht := polyMean_grade n C (h l (left_ne_zero_of_mul hl))
    have hz := right_ne_zero_of_mul hl
    exact allowed_outer ((ht.1 m (by simpa using hz)).2 s hs) (ht.2 m hz s hs)

end SigmaModel.FormalOrders
