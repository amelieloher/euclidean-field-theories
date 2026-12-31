module

public import SigmaModel.Proofs.Step.FormalBounds.GramWickInterchange

/-!
# Absolute monomial-pair representation of the covariance (L1931–L1932, L2050)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open StepEvaluation

variable {X X' : Type}

/-- Wick covariance of two monomials with coefficient one. -/
@[expose] noncomputable def monomialCov (n : ℕ) (C : X → X → ℝ)
    (m k : Monomial X X') : Gram X X' :=
  (polyMean n C (MvPolynomial.monomial (m + k) 1) : Gram X X') -
    (polyMean n C (MvPolynomial.monomial m 1) : Gram X X') *
    (polyMean n C (MvPolynomial.monomial k 1) : Gram X X')

private theorem monomial_degree {m : Monomial X X'} {a : ℝ} {D : ℕ}
    (h : a ≠ 0 → m.sum (fun _ k => k) ≤ D) :
    LetterDegree D (MvPowerSeries.monomial m a) := by
  classical
  intro k hk
  rw [MvPowerSeries.coeff_monomial]
  split_ifs with he
  · subst k
    by_contra hn
    exact (not_lt_of_ge (h hn)) hk
  · rfl

private theorem monomial_pair_degree {F H : Gram X X'} {D E : ℕ}
    (hF : LetterDegree D F) (hH : LetterDegree E H) (m k : Monomial X X') :
    LetterDegree (D + E)
      (MvPowerSeries.monomial (m + k) (MvPowerSeries.coeff m F * MvPowerSeries.coeff k H)) := by
  apply monomial_degree
  intro h
  have hm : m.sum (fun _ k => k) ≤ D := by
    by_contra! hm
    exact (left_ne_zero_of_mul h) (hF m hm)
  have hk : k.sum (fun _ k => k) ≤ E := by
    by_contra! hk
    exact (right_ne_zero_of_mul h) (hH k hk)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact add_le_add hm hk

private theorem monomial_pair_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (F H : Gram X X') (m k : Monomial X X') :
    Gram.NormLe
      (MvPowerSeries.monomial (m + k) (MvPowerSeries.coeff m F * MvPowerSeries.coeff k H))
      ω (coefficientMajorant ω F m * coefficientMajorant ω H k) := by
  have h := normLe_monomial (fun a => zero_le_one.trans (hω a)) (m + k)
    (MvPowerSeries.coeff m F * MvPowerSeries.coeff k H)
  convert h using 1
  rw [monomialWeight_add, abs_mul]
  unfold coefficientMajorant
  ring

private theorem monomial_product_expansion (F H : Gram X X') :
    F * H = gramSum (fun p : Monomial X X' × Monomial X X' =>
      MvPowerSeries.monomial (p.1 + p.2)
        (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H)) := by
  conv_lhs => rw [monomial_expansion F, monomial_expansion H]
  have h (F : Gram X X') : Gram.SummableFamily (fun m : Monomial X X' =>
      MvPowerSeries.monomial m (MvPowerSeries.coeff m F)) := by
    classical
    intro m
    apply summable_of_ne_finset_zero (s := {m})
    intro k hk
    simp [MvPowerSeries.coeff_monomial, Ne.symm (Finset.notMem_singleton.mp hk)]
  rw [gramSum_mul (h F) (h H)]
  congr 1
  funext p
  exact MvPowerSeries.monomial_mul_monomial _ _ _ _

private theorem mean_monomial_product {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D E : ℕ) {F H : Gram X X'} {N M : ℝ} (hF : F.NormLe ω N) (hH : H.NormLe ω M)
    (hD : LetterDegree D F) (hE : LetterDegree E H) :
    gramMean n C (F * H) = gramSum (fun p : Monomial X X' × Monomial X X' =>
      (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H) •
        (polyMean n C (MvPolynomial.monomial (p.1 + p.2) 1) : Gram X X')) := by
  let A : Monomial X X' × Monomial X X' → Gram X X' := fun p =>
    MvPowerSeries.monomial (p.1 + p.2) (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H)
  let b : Monomial X X' × Monomial X X' → ℝ := fun p =>
    coefficientMajorant ω F p.1 * coefficientMajorant ω H p.2
  obtain ⟨hs, _⟩ := coefficientMajorant_bound hω hF
  obtain ⟨hs', _⟩ := coefficientMajorant_bound hω hH
  have hb : Summable b := hs.mul_of_nonneg hs' (coefficientMajorant_nonneg hω F)
    (coefficientMajorant_nonneg hω H)
  have hnorm : ∀ p, (A p).NormLe ω (b p) :=
    fun p => monomial_pair_norm hω F H p.1 p.2
  have hd : ∀ p, LetterDegree (D + E) (A p) :=
    fun p => monomial_pair_degree hD hE p.1 p.2
  calc
    _ = gramMean n C (gramSum A) :=
      congrArg (gramMean n C) (monomial_product_expansion F H)
    _ = gramSum (fun p => gramMean n C (A p)) :=
      gramMean_gramSum hω hB hC n (D + E) hnorm hb hd
    _ = _ := congrArg gramSum (funext fun p => gramMean_monomial n C _ _)

private theorem mean_pair_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D E : ℕ) {F H : Gram X X'} (hD : LetterDegree D F) (hE : LetterDegree E H)
    (m k : Monomial X X') :
    Gram.NormLe ((MvPowerSeries.coeff m F * MvPowerSeries.coeff k H) •
      (polyMean n C (MvPolynomial.monomial (m + k) 1) : Gram X X')) ω
      (wickConstant n (D + E) B * coefficientMajorant ω F m * coefficientMajorant ω H k) := by
  let a := MvPowerSeries.coeff m F * MvPowerSeries.coeff k H
  by_cases ha : a = 0
  · have he : MvPowerSeries.coeff m F = 0 ∨ MvPowerSeries.coeff k H = 0 :=
      mul_eq_zero.mp ha
    change Gram.NormLe (a • _) ω _
    rw [ha, zero_smul]
    rcases he with he | he <;> simpa [coefficientMajorant, he] using
      normLe_zero (fun a => zero_le_one.trans (hω a))
  · have hd := monomial_pair_degree hD hE m k
    have hm : (m + k).sum (fun _ k => k) ≤ D + E := by
      by_contra! h
      have hz := hd (m + k) h
      rw [MvPowerSeries.coeff_monomial_same] at hz
      exact ha hz
    change Gram.NormLe (a • _) ω _
    have h := normLe_smul (mean_monomial_bound hω hB hC n (D + E) hm) a
    convert h using 1
    dsimp [a, coefficientMajorant]
    rw [abs_mul, monomialWeight_add]
    ring

private theorem mean_product_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D E : ℕ) {F H : Gram X X'} (hD : LetterDegree D F) (hE : LetterDegree E H)
    (m k : Monomial X X') :
    Gram.NormLe
      ((MvPowerSeries.coeff m F • (polyMean n C (MvPolynomial.monomial m 1) : Gram X X')) *
       (MvPowerSeries.coeff k H • (polyMean n C (MvPolynomial.monomial k 1) : Gram X X'))) ω
      (wickConstant n D B * wickConstant n E B * coefficientMajorant ω F m *
        coefficientMajorant ω H k) := by
  by_cases hm : m.sum (fun _ k => k) ≤ D
  · by_cases hk : k.sum (fun _ k => k) ≤ E
    · have h1 := normLe_smul (mean_monomial_bound hω hB hC n D hm) (MvPowerSeries.coeff m F)
      have h2 := normLe_smul (mean_monomial_bound hω hB hC n E hk) (MvPowerSeries.coeff k H)
      convert normLe_mul h1 h2 using 1
      unfold coefficientMajorant
      ring
    · have he := hE k (lt_of_not_ge hk)
      simp only [he, zero_smul, mul_zero, coefficientMajorant, abs_zero, zero_mul]
      simpa using normLe_zero (fun a => zero_le_one.trans (hω a))
  · have he := hD m (lt_of_not_ge hm)
    simp only [he, zero_smul, zero_mul, coefficientMajorant, abs_zero, mul_zero]
    exact normLe_zero (fun a => zero_le_one.trans (hω a))

theorem gramCov_monomial_sum {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D E : ℕ) {F H : Gram X X'} {N M : ℝ} (hF : F.NormLe ω N) (hH : H.NormLe ω M)
    (hD : LetterDegree D F) (hE : LetterDegree E H) :
    gramCov n C F H = gramSum (fun p : Monomial X X' × Monomial X X' =>
      (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H) • monomialCov n C p.1 p.2) := by
  obtain ⟨hs, _⟩ := coefficientMajorant_bound hω hF
  obtain ⟨hs', _⟩ := coefficientMajorant_bound hω hH
  have hb := hs.mul_of_nonneg hs' (coefficientMajorant_nonneg hω F)
    (coefficientMajorant_nonneg hω H)
  let f : Monomial X X' × Monomial X X' → Gram X X' := fun p =>
    (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H) •
      (polyMean n C (MvPolynomial.monomial (p.1 + p.2) 1) : Gram X X')
  let g : Monomial X X' × Monomial X X' → Gram X X' := fun p =>
    (MvPowerSeries.coeff p.1 F • (polyMean n C (MvPolynomial.monomial p.1 1) : Gram X X')) *
    (MvPowerSeries.coeff p.2 H • (polyMean n C (MvPolynomial.monomial p.2 1) : Gram X X'))
  let b₁ : Monomial X X' × Monomial X X' → ℝ := fun p =>
    wickConstant n (D + E) B * coefficientMajorant ω F p.1 * coefficientMajorant ω H p.2
  let b₂ : Monomial X X' × Monomial X X' → ℝ := fun p =>
    wickConstant n D B * wickConstant n E B * coefficientMajorant ω F p.1 *
      coefficientMajorant ω H p.2
  have h₁ : Summable b₁ := by
    simpa only [b₁, mul_assoc] using hb.mul_left (wickConstant n (D + E) B)
  have h₂ : Summable b₂ := by
    simpa only [b₂, mul_assoc] using hb.mul_left (wickConstant n D B * wickConstant n E B)
  have hn₁ : ∀ p, (f p).NormLe ω (b₁ p) :=
    fun p => mean_pair_norm hω hB hC n D E hD hE p.1 p.2
  have hn₂ : ∀ p, (g p).NormLe ω (b₂ p) :=
    fun p => mean_product_norm hω hB hC n D E hD hE p.1 p.2
  have hfs : Gram.SummableFamily f := summable_family hω hn₁ h₁
  have hgs : Gram.SummableFamily g := summable_family hω hn₂ h₂
  have hp : gramMean n C F * gramMean n C H = gramSum g :=
    gramSum_mul (gramMean_bound hω hB hC n D hF hD).1
      (gramMean_bound hω hB hC n E hH hE).1
  unfold gramCov
  rw [mean_monomial_product hω hB hC n D E hF hH hD hE, hp]
  change gramSum f - gramSum g = _
  rw [gramSum_sub_of_summable hfs hgs]
  congr 1
  funext ij
  dsimp [f, g, monomialCov]
  simp only [Algebra.smul_def]
  rw [map_mul]
  ring

end SigmaModel.FormalBoundsEstimates
