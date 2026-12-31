module

public import SigmaModel.Proofs.Step.FormalBounds.CoefficientNorm

/-!
Weighted coefficient bounds for Gram series (L1943, L1962). Use these to
combine series and absolutely sum families, including strictly positive leg weights below one.
The auxiliary finite-sum, monomial and constant bounds are in `FormalBoundsEstimates`
(CoefficientNorm.lean).
-/

public section

namespace SigmaModel.Tools

open FormalBoundsEstimates

variable {X X' : Type} {ω : Leg X X' → ℝ}

/-- Addition adds the two coefficient budgets. -/
theorem normLe_add {F H : Gram X X'} {N M : ℝ}
    (hF : F.NormLe ω N) (hH : H.NormLe ω M) : (F + H).NormLe ω (N + M) :=
  FormalBoundsEstimates.normLe_add hF hH

/-- Multiplication multiplies the two coefficient budgets. -/
theorem normLe_mul {F H : Gram X X'} {N M : ℝ}
    (hF : F.NormLe ω N) (hH : H.NormLe ω M) : (F * H).NormLe ω (N * M) :=
  FormalBoundsEstimates.normLe_mul hF hH

/-- Multiplication by a real scalar costs its absolute value. -/
theorem normLe_smul {F : Gram X X'} {N : ℝ} (hF : F.NormLe ω N) (c : ℝ) :
    (c • F).NormLe ω (|c| * N) :=
  FormalBoundsEstimates.normLe_smul hF c

/-- Every letter costs its two leg weights, provided the pole has weight at least one. -/
theorem normLe_letter (hω : ∀ a, 0 ≤ ω a) (hp : 1 ≤ ω .pole) (a b : Leg X X') :
    (letter a b).NormLe ω (ω a * ω b) := by
  cases a <;> cases b <;>
    simp only [letter, letterPoly, MvPolynomial.coe_X, MvPolynomial.coe_one]
  · exact normLe_mono (normLe_one hω) (one_le_mul_of_one_le_of_one_le hp hp)
  · exact normLe_mono (normLe_zero hω) (mul_nonneg (hω _) (hω _))
  · exact normLe_variable hω _ _
  · exact normLe_mono (normLe_zero hω) (mul_nonneg (hω _) (hω _))
  · exact normLe_variable hω _ _
  · exact normLe_variable hω _ _
  · exact normLe_variable hω _ _
  · exact normLe_variable hω _ _
  · exact normLe_variable hω _ _

private theorem weight_nonneg (hω : ∀ a, 0 ≤ ω a) (m : Monomial X X') :
    0 ≤ m.prod (fun s k => letterWeight ω s ^ k) := by
  unfold Finsupp.prod
  apply Finset.prod_nonneg
  intro s _
  apply pow_nonneg
  induction s using Sym2.inductionOn with
  | _ a b => exact mul_nonneg (hω a) (hω b)

/-- Strictly positive leg weights give strictly positive monomial weights. -/
theorem monomialWeight_pos (hω : ∀ a, 0 < ω a) (m : Monomial X X') :
    0 < m.prod (fun s k => letterWeight ω s ^ k) := by
  unfold Finsupp.prod
  apply Finset.prod_pos
  intro s _
  apply pow_pos
  induction s using Sym2.inductionOn with
  | _ a b => exact mul_pos (hω a) (hω b)

/-- The weighted coefficient family is absolutely summable with its given budget. -/
theorem normLe_weightedSum {F : Gram X X'} {N : ℝ} (hF : F.NormLe ω N) :
    (Summable fun m => |MvPowerSeries.coeff m F| *
      m.prod (fun s k => letterWeight ω s ^ k)) ∧
    (∑' m, |MvPowerSeries.coeff m F| * m.prod (fun s k => letterWeight ω s ^ k)) ≤ N := by
  have hn (m : Monomial X X') :
      0 ≤ |MvPowerSeries.coeff m F| * m.prod (fun s k => letterWeight ω s ^ k) :=
    mul_nonneg (abs_nonneg _) (weight_nonneg hF.1 m)
  exact ⟨summable_of_sum_le hn hF.2, Real.tsum_le_of_sum_le hn hF.2⟩

/-- Positive weights and a summable family of budgets give absolute coefficient sums. -/
theorem normLe_summableFamily {ι : Type*} {F : ι → Gram X X'} {b : ι → ℝ}
    (hω : ∀ a, 0 < ω a) (hF : ∀ i, (F i).NormLe ω (b i)) (hb : Summable b) :
    Gram.SummableFamily F := by
  intro m
  let w := m.prod (fun s k => letterWeight ω s ^ k)
  have hw : 0 < w := monomialWeight_pos hω m
  apply (hb.div_const w).of_nonneg_of_le (fun _ => abs_nonneg _)
  intro i
  apply (le_div_iff₀ hw).mpr
  simpa [w] using (hF i).2 {m}

/-- A coefficientwise absolutely summable family preserves the sum of nonnegative budgets. -/
theorem normLe_gramSum_of_summableFamily {ι : Type*} {F : ι → Gram X X'} {b : ι → ℝ}
    (hω : ∀ a, 0 ≤ ω a) (hF : ∀ i, (F i).NormLe ω (b i)) (hb : Summable b)
    (hs : Gram.SummableFamily F) : (gramSum F).NormLe ω (∑' i, b i) := by
  refine ⟨hω, fun S => ?_⟩
  let f := fun i (m : Monomial X X') =>
    |MvPowerSeries.coeff m (F i)| * m.prod (fun s k => letterWeight ω s ^ k)
  have hf (m : Monomial X X') : Summable (fun i => f i m) := (hs m).mul_right _
  calc
    _ ≤ ∑ m ∈ S, ∑' i, f i m := by
      apply Finset.sum_le_sum
      intro m _
      change |∑' i, MvPowerSeries.coeff m (F i)| *
        m.prod (fun s k => letterWeight ω s ^ k) ≤ _
      rw [tsum_mul_right]
      apply mul_le_mul_of_nonneg_right _ (weight_nonneg hω m)
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun i => MvPowerSeries.coeff m (F i))
          (by simpa only [Real.norm_eq_abs] using hs m)
    _ = ∑' i, ∑ m ∈ S, f i m := (Summable.tsum_finsetSum fun m _ => hf m).symm
    _ ≤ _ :=
      (summable_sum (s := S) (fun m _ => hf m)).tsum_le_tsum (fun i => (hF i).2 S) hb

/-- Positive weights yield both absolute coefficient sums and a bound on the resulting series. -/
theorem normLe_gramSum {ι : Type*} {F : ι → Gram X X'} {b : ι → ℝ}
    (hω : ∀ a, 0 < ω a) (hF : ∀ i, (F i).NormLe ω (b i)) (hb : Summable b) :
    Gram.SummableFamily F ∧ (gramSum F).NormLe ω (∑' i, b i) := by
  have hs := normLe_summableFamily hω hF hb
  exact ⟨hs, normLe_gramSum_of_summableFamily (fun a => (hω a).le) hF hb hs⟩

/-- A smaller nonnegative leg weight preserves the budget. -/
theorem normLe_weight_mono {F : Gram X X'} {N : ℝ} {η : Leg X X' → ℝ}
    (hF : F.NormLe ω N) (hη : ∀ a, 0 ≤ η a) (hle : ∀ a, η a ≤ ω a) :
    F.NormLe η N := by
  refine ⟨hη, fun S => (Finset.sum_le_sum fun m _ => ?_).trans (hF.2 S)⟩
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold Finsupp.prod
  apply Finset.prod_le_prod₀
  · intro s _
    apply pow_nonneg
    induction s using Sym2.inductionOn with
    | _ a b => exact mul_nonneg (hη a) (hη b)
  · intro s _
    induction s using Sym2.inductionOn with
    | _ a b =>
      apply pow_le_pow_left₀ (mul_nonneg (hη a) (hη b))
      exact mul_le_mul (hle a) (hle b) (hη b) (hF.1 a)

end SigmaModel.Tools
