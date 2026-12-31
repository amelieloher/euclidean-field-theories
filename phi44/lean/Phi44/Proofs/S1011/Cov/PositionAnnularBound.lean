module

public import Phi44.Proofs.S1011.Cov.PositionPieceBound
public import Phi44.Proofs.S1011.Cov.PositionCutoff

/-! A finite partition of the fixed reference annulus suffices at every
dilation, as in paper lines 3225–3227. -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Set Finset Metric
open scoped ContDiff

/-- The localized Fourier integrals at all dilations have one uniform
constant after partitioning the compact reference support into balls. -/
public theorem covariance_position_annular_bound {b : ℝ} (hb : 8 ≤ b) (high : Bool)
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K)
    (hmin : ∀ c ∈ K, b⁻¹ ≤ euclidNorm c)
    (hmax : high = true → ∀ c ∈ K, euclidNorm c ≤ b)
    (hbox : high = false → ∀ c ∈ K, ∀ i, |c i| ≤ Real.pi + 1 / 8)
    {χ : (Fin 4 → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ K) :
    ∃ B > (0 : ℝ), ∀ {l : ℝ}, 0 < l → l ≤ 1 → (high = true → l ≤ b⁻¹) →
      (high = false → l = 1) →
      ∀ {G : (Fin 4 → ℝ) → ℝ}, Measurable G →
      (∀ j : Fin 4, ∀ᵐ q : Fin 3 → ℝ,
        IsPoissonSlice (fun t => G (covariance_directionCoordinates j (q, t))) (j = 0)) →
      ∀ {ν a E : ℝ}, (3 / 4 : ℝ) ≤ ν → ν ≤ 5 / 4 → 0 ≤ E →
      (∀ᵐ p : Fin 4 → ℝ, b⁻¹ ^ 6 < l⁻¹ ^ 2 * latticeSymbol p →
        (high = true → l⁻¹ ^ 2 * latticeSymbol p < b ^ 4 / 4) →
        |latticeSymbol p * G p - ν⁻¹| ≤ E) →
      ∀ x : Site, (∀ i, 0 ≤ x i) → siteNorm x ≤ 2 * (x 0 : ℝ) → 0 < siteNorm x →
      Integrable (fun p : Fin 4 → ℝ => exp (I * (momentumDot p x : ℂ)) *
        ((χ (l⁻¹ • p) * (G p - a * (latticeSymbol p)⁻¹) : ℝ) : ℂ)) ∧
      ‖∫ p : Fin 4 → ℝ, exp (I * (momentumDot p x : ℂ)) *
        ((χ (l⁻¹ • p) * (G p - a * (latticeSymbol p)⁻¹) : ℝ) : ℂ)‖ ≤
        B * (E + |ν⁻¹ - a|) * l ^ 2 * min 1 ((l * siteNorm x)⁻¹ ^ 3) := by
  let r := 1 / (100 * b)
  have hb₀ : 0 < b := by linarith only [hb]
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨S, ψ, hψ, _, hψs, hψsum⟩ := covariance_momentum_partition hK hr
  let f (c : S) (p : Fin 4 → ℝ) := χ p * ψ c p
  have hf (c : S) : ContDiff ℝ ∞ (f c) := hχ.mul (hψ c)
  have hfs (c : S) : tsupport (f c) ⊆ closedBall (c : K) r := by
    apply closure_minimal _ isClosed_closedBall
    intro p hp
    apply hψs c (subset_tsupport _ ?_)
    exact fun h => hp (by change χ p * ψ c p = 0; rw [h, mul_zero])
  have hsum (p : Fin 4 → ℝ) : ∑ c : S, f c p = χ p := by
    by_cases hp : p ∈ K
    · change ∑ c : S, χ p * ψ c p = _
      rw [← mul_sum]
      change χ p * (∑ c ∈ S.attach, ψ c p) = χ p
      rw [Finset.sum_attach S (fun c => ψ c p)]
      exact (congrArg (fun q : ℝ => χ p * q) (hψsum p hp)).trans (mul_one _)
    · have hzero : χ p = 0 := by
        by_contra hn
        exact hp (hs (subset_tsupport _ hn))
      simp only [f, hzero, zero_mul, sum_const_zero]
  have hpieces (c : S) := covariance_position_piece hb high (c : K) (hmin c c.val.property)
    (fun h => hmax h c c.val.property) (fun h => hbox h c c.val.property) (hf c) (hfs c)
  choose C hC hp using hpieces
  let B := (∑ c : S, C c) + 1
  have hsum₀ : 0 ≤ ∑ c : S, C c := sum_nonneg fun c _ => (hC c).le
  have hB : 0 < B := by dsimp only [B]; linarith only [hsum₀]
  refine ⟨B, hB, ?_⟩
  intro l hl hl₁ hlh hll G hG hP ν a E hν hν₁ hE htest x hx hx₀ hxp
  let W := (E + |ν⁻¹ - a|) * l ^ 2 * min 1 ((l * siteNorm x)⁻¹ ^ 3)
  have hW : 0 ≤ W := by
    exact mul_nonneg (mul_nonneg (add_nonneg hE (abs_nonneg _)) (sq_nonneg _))
      (le_min zero_le_one (by positivity))
  let M (c : S) (p : Fin 4 → ℝ) :=
    exp (I * (momentumDot p x : ℂ)) * ((f c (l⁻¹ • p) * (G p - a * (latticeSymbol p)⁻¹) : ℝ) : ℂ)
  have H (c : S) := hp c hl hl₁ hlh hll hG hP (a := a) hν hν₁ hE htest x hx hx₀ hxp
  have hMi (c : S) : Integrable (M c) := by
    apply (H c).1.bdd_mul (c := 1)
    · apply Continuous.aestronglyMeasurable
      unfold momentumDot
      fun_prop
    · refine Eventually.of_forall fun p => ?_
      rw [mul_comm I, norm_exp_ofReal_mul_I]
  have he (p : Fin 4 → ℝ) :
      exp (I * (momentumDot p x : ℂ)) *
        ((χ (l⁻¹ • p) * (G p - a * (latticeSymbol p)⁻¹) : ℝ) : ℂ) = ∑ c : S, M c p := by
    simp only [M, ofReal_mul, ← mul_sum, ← sum_mul, ← ofReal_sum, hsum]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun c _ => hMi c), ?_⟩
  rw [integral_finsetSum _ (fun c _ => hMi c)]
  calc
    _ ≤ ∑ c : S, ‖∫ p, M c p‖ := norm_sum_le _ _
    _ ≤ ∑ c : S, C c * W := sum_le_sum fun c _ => by
      simpa only [M, W, mul_assoc] using (H c).2
    _ ≤ B * W := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hW
    _ = _ := by dsimp only [W]; ring

end Phi44.Proofs
