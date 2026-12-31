module

public import SigmaModel.Proofs.Step.Orders.Grading

/-! Coefficientwise bilinearity of the scalar product (L1949–L1957).
The finite-support argument is adapted from SigmaModel/Proofs/Step/PolynomialSums/Dot.lean.
-/

@[expose] public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction

variable {X X' : Type}

private theorem letter_coeff_support (m : Monomial X X') (a b : Leg X X')
    (h : MvPowerSeries.coeff m (letter a b) ≠ 0) :
    (a = .pole ∧ b = .pole) ∨ m = Finsupp.single s(a, b) 1 := by
  classical
  cases a <;> cases b <;>
    simp only [letter, letterPoly, MvPolynomial.coe_X, MvPolynomial.coe_one,
      MvPolynomial.coe_zero, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one, map_zero] at h <;>
    simp_all

noncomputable def relevantLegs (m : Monomial X X') : Finset (Leg X X') := by
  classical
  exact insert .pole (m.support.biUnion fun s => {s.out.1, s.out.2})

private theorem mem_relevantLegs {m : Monomial X X'} {a : Leg X X'} {s : Sym2 (Leg X X')}
    (hs : s ∈ m.support) (ha : a ∈ s) : a ∈ relevantLegs m := by
  classical
  unfold relevantLegs
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨s, hs, ?_⟩
  have he : s(s.out.1, s.out.2) = s := Quot.out_eq s
  rw [← he] at ha
  simpa only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff] using ha

private theorem letter_coeff_vanish {m : Monomial X X'} {k : Monomial X X'}
    {a b : Leg X X'} (hk : k ≤ m)
    (hab : (a, b) ∉ relevantLegs m ×ˢ relevantLegs m) :
    MvPowerSeries.coeff k (letter a b) = 0 := by
  classical
  by_contra hn
  apply hab
  apply Finset.mem_product.mpr
  rcases letter_coeff_support k a b hn with ⟨rfl, rfl⟩ | rfl
  · simp [relevantLegs]
  · have hs : s(a, b) ∈ m.support := by
      rw [Finsupp.mem_support_iff]
      have h := hk s(a, b)
      rw [Finsupp.single_eq_same] at h
      omega
    exact ⟨mem_relevantLegs hs (Sym2.mem_mk_left _ _),
      mem_relevantLegs hs (Sym2.mem_mk_right _ _)⟩

private theorem coeff_dot_term_vanish {U V : FormalVec X X'} {j : ℕ}
    {m : Monomial X X'} {p : Leg X X' × Leg X X'}
    (hp : p ∉ relevantLegs m ×ˢ relevantLegs m) :
    MvPowerSeries.coeff m (PowerSeries.coeff j
      (U p.1 * V p.2 * PowerSeries.C (letter p.1 p.2))) = 0 := by
  classical
  rw [PowerSeries.coeff_mul_C, MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have h : q.2 ≤ m := by
    rw [← Finset.mem_antidiagonal.mp hq]
    exact le_add_of_nonneg_left (by exact zero_le)
  rw [letter_coeff_vanish h hp, mul_zero]

/-- Each coefficient of a formal scalar product has finite support in its two basis legs. -/
theorem dot_coeff_summable (U V : FormalVec X X') (j : ℕ) (m : Monomial X X') :
    Summable (fun p : Leg X X' × Leg X X' => MvPowerSeries.coeff m
      (PowerSeries.coeff j (U p.1 * V p.2 * PowerSeries.C (letter p.1 p.2)))) :=
  summable_of_ne_finset_zero (s := relevantLegs m ×ˢ relevantLegs m)
    fun _ hp => coeff_dot_term_vanish hp

theorem formalDot_add_left (U V W : FormalVec X X') :
    formalDot (U + V) W = formalDot U W + formalDot V W := by
  ext j m
  simp only [formalDot, coeff_formalSum, coeff_gramSum, Pi.add_apply,
    add_mul, map_add]
  exact (dot_coeff_summable U W j m).tsum_add (dot_coeff_summable V W j m)

theorem formalDot_comm (U V : FormalVec X X') : formalDot U V = formalDot V U := by
  have h (a b : Leg X X') : letter a b = letter b a := by
    cases a <;> cases b <;> simp only [letter, letterPoly, Sym2.eq_swap]
  ext j m
  simp only [formalDot, coeff_formalSum, coeff_gramSum]
  rw [← (Equiv.prodComm (Leg X X') (Leg X X')).tsum_eq]
  apply tsum_congr
  rintro ⟨a,b⟩
  change MvPowerSeries.coeff m (PowerSeries.coeff j
    (U b * V a * PowerSeries.C (letter b a))) = MvPowerSeries.coeff m
      (PowerSeries.coeff j (V a * U b * PowerSeries.C (letter a b)))
  rw [h b a, mul_comm (U b) (V a)]

theorem formalDot_sub_left (U V W : FormalVec X X') :
    formalDot (U - V) W = formalDot U W - formalDot V W := by
  ext j m
  simp only [formalDot, coeff_formalSum, coeff_gramSum, Pi.sub_apply,
    sub_mul, map_sub]
  exact (dot_coeff_summable U W j m).tsum_sub (dot_coeff_summable V W j m)

theorem formalDot_sub_right (U V W : FormalVec X X') :
    formalDot U (V - W) = formalDot U V - formalDot U W := by
  rw [formalDot_comm U, formalDot_sub_left, formalDot_comm V, formalDot_comm W]

/-- Dotting the difference with the sum gives the difference of the squares. -/
theorem formalDot_square_sub (U V : FormalVec X X') :
    formalDot U U - formalDot V V = formalDot (U + V) (U - V) := by
  rw [formalDot_sub_right, formalDot_add_left, formalDot_add_left, formalDot_comm V U]
  ring

/-- The pole contraction of a coefficient only reads the basis legs of its monomial. -/
theorem pole_coeff_vanish (F : Leg X X' → Gram X X') {m k : Monomial X X'}
    (hk : k ≤ m) {a : Leg X X'} (ha : a ∉ relevantLegs m) :
    MvPowerSeries.coeff k (F a * letter a .pole) = 0 := by
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hm : p.2 ≤ m := (by
    rw [← Finset.mem_antidiagonal.mp hp]
    exact le_add_of_nonneg_left (by exact zero_le) : p.2 ≤ k).trans hk
  have hn : (a, Leg.pole) ∉ relevantLegs m ×ˢ relevantLegs m :=
    fun h => ha (Finset.mem_product.mp h).1
  rw [letter_coeff_vanish hm hn, mul_zero]

/-- The scalar product of a Gram vector with the pole. -/
noncomputable def poleContract (F : Leg X X' → Gram X X') : Gram X X' :=
  gramSum fun a => F a * letter a .pole

theorem poleContract_coeff (F : Leg X X' → Gram X X') (m : Monomial X X') :
    MvPowerSeries.coeff m (poleContract F) =
      ∑ a ∈ relevantLegs m, MvPowerSeries.coeff m (F a * letter a .pole) := by
  exact tsum_eq_sum (fun a ha => pole_coeff_vanish F le_rfl ha)

theorem poleContract_add (F H : Leg X X' → Gram X X') :
    poleContract (F + H) = poleContract F + poleContract H := by
  ext m
  simp only [poleContract_coeff, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]

theorem poleContract_outer {A : Type} (K : A → X' → ℝ) (x : A) :
    poleContract (fun a => MvPowerSeries.C (outerCoeff K x a) : Leg X X' → Gram X X') = 0 := by
  ext m
  rw [poleContract_coeff]
  simp only [map_zero]
  apply Finset.sum_eq_zero
  intro a _
  cases a <;> simp [outerCoeff, letter_out_pole]

theorem poleContract_projected (x : X) : poleContract (projectedNoise (X' := X') x) = 0 := by
  unfold poleContract
  have h (a : Leg X X') :
      projectedNoise (X' := X') x a * letter a .pole =
        if a = .pole then -letter .pole (.noise x) else
        if a = .noise x then letter (.noise x) .pole else 0 := by
    cases a <;> simp [projectedNoise, letter_pole_pole, letter_out_pole]
    split_ifs <;> simp_all
  rw [show (fun a => projectedNoise (X' := X') x a * letter a .pole) = _ from funext h,
    gramSum_finset _ ({.pole, .noise x} : Finset (Leg X X'))]
  · simp [letter_noise_pole]
  · intro a ha
    simp_all

end SigmaModel.FormalOrders
