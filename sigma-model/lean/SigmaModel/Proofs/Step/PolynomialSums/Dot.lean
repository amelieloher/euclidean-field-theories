module

public import SigmaModel.Proofs.Step.PolynomialSums.Basic

/-! Scalar products in `FormalPolynomialSums` (L1917, L1943, L1962). -/

public section

namespace SigmaModel.PolynomialSums

variable {X X' : Type}

private theorem letter_coeff_le (m : Monomial X X') (a b : Leg X X') :
    |MvPowerSeries.coeff m (letter a b)| ≤ 1 := by
  classical
  cases a <;> cases b <;>
    simp only [letter, letterPoly, MvPolynomial.coe_X, MvPolynomial.coe_one,
      MvPolynomial.coe_zero, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one, map_zero] <;>
    (try split_ifs) <;> simp

theorem uniform_letter {ι : Type*} (a b : ι → Leg X X') :
    Uniform (fun i => PowerSeries.C (letter (a i) (b i))) := by
  intro j m
  refine ⟨1, zero_le_one, fun i => ?_⟩
  change |MvPowerSeries.coeff m
    (PowerSeries.coeff j (PowerSeries.C (letter (a i) (b i))))| ≤ 1
  rw [PowerSeries.coeff_C]
  split
  · exact letter_coeff_le m _ _
  · simp

private theorem letter_coeff_support (m : Monomial X X') (a b : Leg X X')
    (h : MvPowerSeries.coeff m (letter a b) ≠ 0) :
    (a = .pole ∧ b = .pole) ∨ m = Finsupp.single s(a, b) 1 := by
  classical
  cases a <;> cases b <;>
    simp only [letter, letterPoly, MvPolynomial.coe_X, MvPolynomial.coe_one,
      MvPolynomial.coe_zero, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one, map_zero] at h <;>
    simp_all

private noncomputable def relevantLegs (m : Monomial X X') : Finset (Leg X X') := by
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

@[expose] def UniformVec {ι : Type*} (U : ι → FormalVec X X') : Prop :=
  Uniform (fun p : ι × Leg X X' => U p.1 p.2)

theorem uniform_dot {ι : Type*} {U V : ι → FormalVec X X'}
    (hU : UniformVec U) (hV : UniformVec V) : Uniform (fun i => formalDot (U i) (V i)) := by
  classical
  intro j m
  let S := relevantLegs m ×ˢ relevantLegs m
  have ht (p : Leg X X' × Leg X X') :
      Uniform (fun i => U i p.1 * V i p.2 * PowerSeries.C (letter p.1 p.2)) :=
    uniform_mul (uniform_mul (uniform_reindex hU (fun i => (i, p.1)))
      (uniform_reindex hV (fun i => (i, p.2)))) (uniform_const _)
  have he (i : ι) : MvPowerSeries.coeff m (PowerSeries.coeff j
      (formalDot (U i) (V i))) =
      ∑ p ∈ S, MvPowerSeries.coeff m (PowerSeries.coeff j
        (U i p.1 * V i p.2 * PowerSeries.C (letter p.1 p.2))) := by
    rw [formalDot, formalSum, PowerSeries.coeff_mk]
    change (∑' p, _) = _
    exact tsum_eq_sum fun p hp => coeff_dot_term_vanish hp
  simp only [he]
  exact bounded_sum S _ fun p _ => ht p j m

end SigmaModel.PolynomialSums
