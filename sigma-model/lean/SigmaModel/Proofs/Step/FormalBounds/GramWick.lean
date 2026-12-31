module

public import SigmaModel.Proofs.Step.FormalBounds.WickDifference
public import SigmaModel.Proofs.Step.Evaluation.DegreeBounds

/-!
# Absolute Wick sums and coefficientwise regrouping (L1930–L1932, L1943, L2050)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open MvPolynomial
open StepEvaluation

variable {X X' : Type}

/-- The absolute coefficient family underlying the weighted Gram norm. -/
@[expose] noncomputable def coefficientMajorant (ω : Leg X X' → ℝ) (F : Gram X X')
    (m : Monomial X X') : ℝ :=
  |MvPowerSeries.coeff m F| * monomialWeight ω m

theorem coefficientMajorant_nonneg {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (F : Gram X X') (m : Monomial X X') : 0 ≤ coefficientMajorant ω F m :=
  mul_nonneg (abs_nonneg _) (zero_le_one.trans (monomialWeight_one_le hω m))

theorem coefficientMajorant_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {F : Gram X X'} {N : ℝ} (hF : F.NormLe ω N) :
    Summable (coefficientMajorant ω F) ∧ (∑' m, coefficientMajorant ω F m) ≤ N := by
  have hs := summable_of_sum_le (fun m => coefficientMajorant_nonneg hω F m) hF.2
  exact ⟨hs, hs.tsum_le_of_sum_le hF.2⟩

theorem wickConstant_nonneg (n D : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ wickConstant n D B := by
  unfold wickConstant
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Absolute norm of the Wick image of one supported monomial. -/
theorem mean_monomial_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D : ℕ) {m : Monomial X X'} (hm : m.sum (fun _ k => k) ≤ D) :
    Gram.NormLe (polyMean n C (MvPolynomial.monomial m 1) : Gram X X') ω
      (wickConstant n D B * monomialWeight ω m) := by
  have hd := (MvPolynomial.totalDegree_monomial_le m (1 : ℝ)).trans hm
  have h := polyMean_norm hω hB hC n (MvPolynomial.monomial m 1) hd
  simpa only [polynomialMass_monomial, abs_one, one_mul] using h

private theorem mean_summand_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D : ℕ) (F : Gram X X') (hF : LetterDegree D F) (m : Monomial X X') :
    Gram.NormLe (MvPowerSeries.coeff m F • (polyMean n C (MvPolynomial.monomial m 1) :
      Gram X X')) ω (wickConstant n D B * coefficientMajorant ω F m) := by
  by_cases hm : m.sum (fun _ k => k) ≤ D
  · have h := normLe_smul (mean_monomial_bound hω hB hC n D hm) (MvPowerSeries.coeff m F)
    convert h using 1
    unfold coefficientMajorant
    ring
  · rw [hF m (lt_of_not_ge hm), zero_smul]
    simpa [coefficientMajorant, hF m (lt_of_not_ge hm)] using
      normLe_zero (fun a => zero_le_one.trans (hω a))

theorem gramMean_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D : ℕ) {F : Gram X X'} {N : ℝ} (hF : F.NormLe ω N) (hd : LetterDegree D F) :
    F.HasMean n C ∧ (gramMean n C F).NormLe ω (wickConstant n D B * N) := by
  obtain ⟨hs, hb⟩ := coefficientMajorant_bound hω hF
  have ht := mean_summand_bound hω hB hC n D F hd
  refine ⟨summable_family hω ht (hs.mul_left _), ?_⟩
  apply normLe_mono (normLe_gramSum hω ht (hs.mul_left _))
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (wickConstant_nonneg n D hB)

theorem gramSum_sub_of_summable {ι : Type*} {F H : ι → Gram X X'}
    (hF : Gram.SummableFamily F) (hH : Gram.SummableFamily H) :
    gramSum F - gramSum H = gramSum (fun i => F i - H i) := by
  apply MvPowerSeries.ext
  intro m
  rw [map_sub]
  change (∑' i, MvPowerSeries.coeff m (F i)) - (∑' i, MvPowerSeries.coeff m (H i)) =
    ∑' i, MvPowerSeries.coeff m (F i - H i)
  simp only [map_sub]
  have hf : Summable fun i => MvPowerSeries.coeff m (F i) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hF m)
  have hh : Summable fun i => MvPowerSeries.coeff m (H i) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hH m)
  exact (hf.tsum_sub hh).symm

theorem gramSum_mul {ι κ : Type*} {F : ι → Gram X X'} {H : κ → Gram X X'}
    (hF : Gram.SummableFamily F) (hH : Gram.SummableFamily H) :
    gramSum F * gramSum H = gramSum (fun p : ι × κ => F p.1 * H p.2) := by
  classical
  apply MvPowerSeries.ext
  intro m
  rw [MvPowerSeries.coeff_mul]
  change (∑ s ∈ Finset.antidiagonal m,
      (∑' i, MvPowerSeries.coeff s.1 (F i)) * (∑' j, MvPowerSeries.coeff s.2 (H j))) =
    ∑' p : ι × κ, MvPowerSeries.coeff m (F p.1 * H p.2)
  simp only [MvPowerSeries.coeff_mul]
  have hs (s : Monomial X X' × Monomial X X') :
      Summable (fun p : ι × κ => MvPowerSeries.coeff s.1 (F p.1) *
        MvPowerSeries.coeff s.2 (H p.2)) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, abs_mul] using
      (hF s.1).mul_of_nonneg (hH s.2) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  rw [Summable.tsum_finsetSum (fun s _ => hs s)]
  apply Finset.sum_congr rfl
  intro s _
  rw [(hs s).tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]

theorem monomial_expansion (F : Gram X X') :
    F = gramSum (fun m : Monomial X X' => MvPowerSeries.monomial m (MvPowerSeries.coeff m F)) := by
  classical
  apply MvPowerSeries.ext
  intro m
  change _ = ∑' i, MvPowerSeries.coeff m (MvPowerSeries.monomial i (MvPowerSeries.coeff i F))
  rw [tsum_eq_single m]
  · simp
  · intro i hi
    simp [MvPowerSeries.coeff_monomial, Ne.symm hi]

theorem gramMean_monomial (n : ℕ) (C : X → X → ℝ) (m : Monomial X X') (a : ℝ) :
    gramMean n C (MvPowerSeries.monomial m a) =
      a • (polyMean n C (MvPolynomial.monomial m 1) : Gram X X') := by
  classical
  apply MvPowerSeries.ext
  intro k
  change (∑' i : Monomial X X', MvPowerSeries.coeff k
    (MvPowerSeries.coeff i (MvPowerSeries.monomial m a) •
      (polyMean n C (MvPolynomial.monomial i 1) : Gram X X'))) = _
  rw [tsum_eq_single m]
  · simp
  · intro i hi
    simp [MvPowerSeries.coeff_monomial, hi]

private theorem mean_row {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D : ℕ) {F : Gram X X'} {N : ℝ} (hF : F.NormLe ω N) (hd : LetterDegree D F)
    (k : Monomial X X') :
    Summable (fun m : Monomial X X' => |MvPowerSeries.coeff m F *
      MvPowerSeries.coeff k (polyMean n C (MvPolynomial.monomial m 1) : Gram X X')|) ∧
    (∑' m : Monomial X X', |MvPowerSeries.coeff m F *
      MvPowerSeries.coeff k (polyMean n C (MvPolynomial.monomial m 1) : Gram X X')|) ≤
      wickConstant n D B * N := by
  let f := fun m : Monomial X X' => MvPowerSeries.coeff m F *
    MvPowerSeries.coeff k (polyMean n C (MvPolynomial.monomial m 1) : Gram X X')
  have h := mean_summand_bound hω hB hC n D F hd
  obtain ⟨hs, hs'⟩ := coefficientMajorant_bound hω hF
  have hmajor := hs.mul_left (wickConstant n D B)
  have hle (m : Monomial X X') : |f m| ≤ wickConstant n D B * coefficientMajorant ω F m := by
    have hm := normLe_coefficient (h m) k
    exact (le_mul_of_one_le_right (abs_nonneg (f m)) (monomialWeight_one_le hω k)).trans
      (by simpa only [f, MvPowerSeries.coeff_smul] using hm)
  have hs'' := hmajor.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  refine ⟨hs'', (hs''.tsum_le_tsum hle hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hs' (wickConstant_nonneg n D hB)

theorem mean_joint {ι : Type*} {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D : ℕ) {F : ι → Gram X X'} {b : ι → ℝ}
    (hF : ∀ i, (F i).NormLe ω (b i)) (hb : Summable b) (hd : ∀ i, LetterDegree D (F i))
    (k : Monomial X X') :
    Summable (fun p : ι × Monomial X X' => MvPowerSeries.coeff p.2 (F p.1) *
      MvPowerSeries.coeff k (polyMean n C (MvPolynomial.monomial p.2 1) : Gram X X')) := by
  let f := fun (i : ι) (m : Monomial X X') => MvPowerSeries.coeff m (F i) *
    MvPowerSeries.coeff k (polyMean n C (MvPolynomial.monomial m 1) : Gram X X')
  have hrow (i : ι) : Summable (fun m => |f i m|) ∧
      (∑' m, |f i m|) ≤ wickConstant n D B * b i :=
    mean_row hω hB hC n D (hF i) (hd i) k
  apply Summable.of_norm
  simp only [Real.norm_eq_abs]
  apply (summable_prod_of_nonneg (fun p => abs_nonneg (f p.1 p.2))).mpr
  exact ⟨fun i => (hrow i).1, (hb.mul_left _).of_nonneg_of_le
    (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun i => (hrow i).2)⟩

theorem coeff_gramMean_formula (n : ℕ) (C : X → X → ℝ) (F : Gram X X')
    (k : Monomial X X') :
    MvPowerSeries.coeff k (gramMean n C F) = ∑' m : Monomial X X',
      MvPowerSeries.coeff m F *
        MvPowerSeries.coeff k (polyMean n C (MvPolynomial.monomial m 1) : Gram X X') := by
  change (∑' m : Monomial X X', MvPowerSeries.coeff k (MvPowerSeries.coeff m F •
    (polyMean n C (MvPolynomial.monomial m 1) : Gram X X'))) = _
  simp only [MvPowerSeries.coeff_smul]

theorem coeff_gramSum_formula {ι : Type*} (F : ι → Gram X X') (k : Monomial X X') :
    MvPowerSeries.coeff k (gramSum F) = ∑' i, MvPowerSeries.coeff k (F i) := rfl

end SigmaModel.FormalBoundsEstimates
