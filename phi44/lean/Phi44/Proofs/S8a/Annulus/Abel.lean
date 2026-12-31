module

public import Phi44.Proofs.S8a.Annulus.Count
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The sum of `|y|⁻⁴` over a lattice annulus

Background for `Phi44.Proofs.coefficientAnnulus` (paper line 2176, `k = 2`). For `1 ≤ R₁ ≤ R₂`,
`∑_{R₁ ≤ |y| < R₂} |y|⁻⁴ = 2π² log(R₂/R₁) + O(1)` with an absolute `O(1)`.

The proof is a summation by parts against the lattice-point count `N(r) = #{|y| < r}` of
`Phi44.Proofs.Annulus.card_ballSites_bounds`, `N(r) = (π²/2) r⁴ + O(r³)`: with `|y|⁻⁴ = R₂⁻⁴ + ∫_{|y|}^{R₂} 4r⁻⁵ dr`,
the sum is `#annulus · R₂⁻⁴ + ∫_{R₁}^{R₂} 4r⁻⁵ (N(r) - N(R₁)) dr`, and `4r⁻⁵ (N(r) - N(R₁)) = 2π²/r + O(R₁/r²)`.
This replaces the paper's cell-by-cell comparison with the polar integral; it uses only the volume `π²/2` of the unit ball.
-/

open MeasureTheory

namespace Phi44.Proofs.Annulus

/-- The sites of `box n` in the annulus `R₁ ≤ |y| < R₂`. -/
public noncomputable def annulusSites (n : ℕ) (R₁ R₂ : ℝ) : Finset Site :=
  (box n).filter fun y => siteNorm y ∈ Set.Ico R₁ R₂

public lemma annulusSites_eq (n : ℕ) (R₁ R₂ : ℝ) :
    annulusSites n R₁ R₂ = (box n).filter fun y => siteNorm y ∈ Set.Ico R₁ R₂ := by
  rw [annulusSites]

public lemma mem_annulusSites {n : ℕ} {R₁ R₂ : ℝ} {y : Site} :
    y ∈ annulusSites n R₁ R₂ ↔ y ∈ box n ∧ siteNorm y ∈ Set.Ico R₁ R₂ :=
  Finset.mem_filter

/-- The density `4 r⁻⁵`, the derivative of `-r⁻⁴`. -/
private noncomputable def g (r : ℝ) : ℝ := 4 * (r ^ 5)⁻¹

private lemma hasDerivAt_g {r : ℝ} (hr : r ≠ 0) : HasDerivAt (fun r : ℝ => -(r ^ 4)⁻¹) (g r) r := by
  have := ((hasDerivAt_pow 4 r).inv (pow_ne_zero 4 hr)).neg
  convert this using 1
  simp only [g]
  field_simp
  ring

private lemma intervalIntegrable_g {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine continuousOn_const.mul ((continuousOn_pow 5).inv₀ fun x hx => ?_)
  rw [Set.uIcc_of_le hab] at hx
  exact pow_ne_zero 5 (ha.trans_le hx.1).ne'

private lemma integral_g {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in a..b, g r = (a ^ 4)⁻¹ - (b ^ 4)⁻¹ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => -(r ^ 4)⁻¹)
    (fun x hx => hasDerivAt_g (ha.trans_le (Set.uIcc_of_le hab ▸ hx).1).ne') (intervalIntegrable_g ha hab)]
  ring

private lemma integral_indicator_g {R₁ R₂ a : ℝ} (h1 : 0 < R₁) (ha1 : R₁ ≤ a) (ha2 : a ≤ R₂) :
    ∫ r in R₁..R₂, (Set.Ioi a).indicator g r = (a ^ 4)⁻¹ - (R₂ ^ 4)⁻¹ := by
  rw [intervalIntegral.integral_of_le (ha1.trans ha2), setIntegral_indicator measurableSet_Ioi, Set.Ioc_inter_Ioi,
    sup_of_le_right ha1, ← intervalIntegral.integral_of_le ha2, integral_g (h1.trans_le ha1) ha2]

private lemma intervalIntegrable_indicator_g {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ ≤ R₂) (a : ℝ) :
    IntervalIntegrable ((Set.Ioi a).indicator g) volume R₁ R₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mp (intervalIntegrable_g h1 h12)).indicator
    measurableSet_Ioi

/-- The integrand of the summation by parts: `∑_{y ∈ annulus} 1_{|y| < r} 4r⁻⁵ = 4r⁻⁵ (N(r) - N(R₁))`. -/
private lemma sum_indicator_g {n : ℕ} {R₁ R₂ r : ℝ} (h1r : R₁ ≤ r) (hr2 : r ≤ R₂) :
    ∑ y ∈ annulusSites n R₁ R₂, (Set.Ioi (siteNorm y)).indicator g r =
      g r * (((ballSites n r).card : ℝ) - (ballSites n R₁).card) := by
  simp only [Set.indicator_apply, Set.mem_Ioi]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have key : ((annulusSites n R₁ R₂).filter fun y => siteNorm y < r) =
      (ballSites n r).filter fun y => R₁ ≤ siteNorm y := by
    ext y
    simp only [mem_annulusSites, mem_ballSites, Finset.mem_filter, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hb, h1, _⟩, h⟩
      exact ⟨⟨hb, h⟩, h1⟩
    · rintro ⟨⟨hb, h⟩, h1⟩
      exact ⟨⟨hb, h1, h.trans_le hr2⟩, h⟩
  have key2 : ((ballSites n r).filter fun y => ¬R₁ ≤ siteNorm y) = ballSites n R₁ := by
    ext y
    simp only [mem_ballSites, Finset.mem_filter, not_le]
    constructor
    · rintro ⟨⟨hb, _⟩, h⟩
      exact ⟨hb, h⟩
    · rintro ⟨hb, h⟩
      exact ⟨⟨hb, h.trans_le h1r⟩, h⟩
  have := Finset.card_filter_add_card_filter_not (s := ballSites n r) (fun y => R₁ ≤ siteNorm y)
  rw [key, ← this, key2]
  push_cast
  ring

/-- The pointwise comparison of the integrand with `2π²/r`, from the lattice-point count. -/
private lemma integrand_bound {P c c₁ r R₁ : ℝ} (hP : 0 < P) (h1 : 1 ≤ R₁) (hr : R₁ ≤ r)
    (hlo : P * (r - 1) ^ 4 ≤ c) (hhi : c ≤ P * (r + 1) ^ 4) (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ P * (R₁ + 1) ^ 4) :
    |g r * (c - c₁) - 4 * P * r⁻¹| ≤ (60 * P + 64 * P * R₁) * (r ^ 2)⁻¹ := by
  have r0 : 0 < r := by linarith
  have e1 : g r * (c - c₁) - 4 * P * r⁻¹ = (4 * (c - c₁) - 4 * P * r ^ 4) / r ^ 5 := by
    simp only [g]; field_simp
  have e2 : (60 * P + 64 * P * R₁) * (r ^ 2)⁻¹ = (60 * P + 64 * P * R₁) * r ^ 3 / r ^ 5 := by
    field_simp
  rw [e1, e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 5)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have p1 : (r + 1) ^ 4 - r ^ 4 ≤ 15 * r ^ 3 := by nlinarith [sq_nonneg r, mul_pos r0 r0]
  have p2 : r ^ 4 - (r - 1) ^ 4 ≤ 4 * r ^ 3 := by nlinarith [sq_nonneg (r - 1 / 3), sq_nonneg r]
  have p3 : (R₁ + 1) ^ 4 ≤ 16 * R₁ ^ 4 := by
    have : R₁ + 1 ≤ 2 * R₁ := by linarith
    calc (R₁ + 1) ^ 4 ≤ (2 * R₁) ^ 4 := by gcongr
      _ = 16 * R₁ ^ 4 := by ring
  have p4 : R₁ ^ 4 ≤ R₁ * r ^ 3 := by
    have : R₁ ^ 3 ≤ r ^ 3 := by gcongr
    nlinarith
  have q1 := mul_le_mul_of_nonneg_left p1 hP.le
  have q2 := mul_le_mul_of_nonneg_left p2 hP.le
  have q3 := mul_le_mul_of_nonneg_left p3 hP.le
  have q4 := mul_le_mul_of_nonneg_left p4 hP.le
  have q5 : 0 ≤ P * R₁ * r ^ 3 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- **The annulus sum for `k = 2`.** For `1 ≤ R₁ ≤ R₂ ≤ n`, `|∑_{R₁ ≤ |y| < R₂} |y|⁻⁴ - 2π² log(R₂/R₁)| ≤ 70π²`. -/
public theorem sum_annulusSites_bound {n : ℕ} {R₁ R₂ : ℝ} (h1 : 1 ≤ R₁) (h12 : R₁ ≤ R₂) (h2n : R₂ ≤ n) :
    |∑ y ∈ annulusSites n R₁ R₂, (siteNorm y ^ 4)⁻¹ - 2 * Real.pi ^ 2 * Real.log (R₂ / R₁)| ≤
      70 * Real.pi ^ 2 := by
  set A := annulusSites n R₁ R₂
  have R0 : 0 < R₁ := by linarith
  set P : ℝ := Real.pi ^ 2 / 2 with hP_def
  have hP : 0 < P := by positivity
  set h : ℝ → ℝ := fun r => ∑ y ∈ A, (Set.Ioi (siteNorm y)).indicator g r
  have hS : ∑ y ∈ A, (siteNorm y ^ 4)⁻¹ = A.card * (R₂ ^ 4)⁻¹ + ∫ r in R₁..R₂, h r := by
    rw [intervalIntegral.integral_finsetSum fun y _ => intervalIntegrable_indicator_g R0 h12 _,
      ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy' := (Finset.mem_filter.mp hy).2
    rw [integral_indicator_g R0 hy'.1 hy'.2.le]
    ring
  -- the boundary term
  have hA1 : 0 ≤ (A.card : ℝ) * (R₂ ^ 4)⁻¹ := by positivity
  have hA2 : (A.card : ℝ) * (R₂ ^ 4)⁻¹ ≤ 16 * P := by
    have hsub : A ⊆ ballSites n R₂ := fun y hy => by
      have := mem_annulusSites.mp hy
      exact mem_ballSites.mpr ⟨this.1, this.2.2⟩
    have hc : (A.card : ℝ) ≤ P * (R₂ + 1) ^ 4 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_ballSites_bounds (h1.trans h12) h2n).2
    have R20 : 0 < R₂ := by linarith
    have p3 : (R₂ + 1) ^ 4 ≤ (2 * R₂) ^ 4 := by gcongr; linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  -- the main term
  have hlog : ∫ r in R₁..R₂, 4 * P * r⁻¹ = 2 * Real.pi ^ 2 * Real.log (R₂ / R₁) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos R0 (by linarith), hP_def]
    ring
  -- the error of the integrand
  set M : ℝ := 60 * P + 64 * P * R₁ with hM_def
  have hM0 : 0 ≤ M := by rw [hM_def]; positivity
  have hinv2 : ∫ r in R₁..R₂, M * (r ^ 2)⁻¹ = M * (R₁⁻¹ - R₂⁻¹) := by
    have hd : ∀ x ∈ Set.uIcc R₁ R₂, HasDerivAt (fun r : ℝ => -(M * r⁻¹)) (M * (x ^ 2)⁻¹) x := by
      intro x hx
      have hx0 : x ≠ 0 := (R0.trans_le (Set.uIcc_of_le h12 ▸ hx).1).ne'
      convert ((hasDerivAt_inv hx0).const_mul M).neg using 1
      ring
    have hi : IntervalIntegrable (fun r : ℝ => M * (r ^ 2)⁻¹) volume R₁ R₂ := by
      apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun x hx => ?_)
      exact pow_ne_zero 2 (R0.trans_le (Set.uIcc_of_le h12 ▸ hx).1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    ring
  have hhi : IntervalIntegrable h volume R₁ R₂ := by
    have := IntervalIntegrable.sum A fun y _ => intervalIntegrable_indicator_g R0 h12 (siteNorm y)
    convert this using 1
    funext r
    simp [h]
  have hmi : IntervalIntegrable (fun r : ℝ => 4 * P * r⁻¹) volume R₁ R₂ := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => ?_)
    exact (R0.trans_le (Set.uIcc_of_le h12 ▸ hx).1).ne'
  have herr : |(∫ r in R₁..R₂, h r) - ∫ r in R₁..R₂, 4 * P * r⁻¹| ≤ M * (R₁⁻¹ - R₂⁻¹) := by
    rw [← intervalIntegral.integral_sub hhi hmi, ← hinv2, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le h12 (Filter.Eventually.of_forall fun r hr => ?_) ?_
    · have hr1 : R₁ ≤ r := hr.1.le
      have hrn : r ≤ n := hr.2.trans h2n
      have hc := card_ballSites_bounds (h1.trans hr1) hrn
      have hc₁ := card_ballSites_bounds h1 (h12.trans h2n)
      rw [Real.norm_eq_abs]
      simp only [h]
      rw [sum_indicator_g hr1 hr.2]
      exact integrand_bound hP h1 hr1 hc.1 hc.2 (by positivity) hc₁.2
    · apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun x hx => ?_)
      exact pow_ne_zero 2 (R0.trans_le (Set.uIcc_of_le h12 ▸ hx).1).ne'
  have hM : M * (R₁⁻¹ - R₂⁻¹) ≤ 124 * P := by
    have hinv : R₂⁻¹ ≥ 0 := inv_nonneg.mpr (by linarith)
    have hR : R₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have : M * (R₁⁻¹ - R₂⁻¹) ≤ M * R₁⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hM0
    have e : M * R₁⁻¹ = 60 * P * R₁⁻¹ + 64 * P := by
      simp only [M]; field_simp
    nlinarith
  rw [hS, ← hlog]
  rw [abs_le] at herr ⊢
  constructor <;> nlinarith
