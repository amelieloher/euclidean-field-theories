module

public import KPZ.Defs.Sec09a.Level
import KPZ.Proofs.Sec09a.Room.Average

/-!
# Averaging the losses in the comparison with the sampled exterior

Use the sum of the four deviations and the two free costs before
averaging, as in Steps 2 and 3 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

/-- Averaging integrable cut scores commutes with addition. -/
public theorem average_integral_add {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) {F G : ℕ → Ω → ℝ}
    (hF : ∀ k ∈ levelRun N, Integrable (F k) μ)
    (hG : ∀ k ∈ levelRun N, Integrable (G k) μ) :
    levelRunAverage N (fun k => ∫ ω, F k ω + G k ω ∂μ) =
      levelRunAverage N (fun k => ∫ ω, F k ω ∂μ) + levelRunAverage N (fun k => ∫ ω, G k ω ∂μ) := by
  let f (k : ℕ) := ∫ ω, F k ω ∂μ
  let g (k : ℕ) := ∫ ω, G k ω ∂μ
  rw [← levelAverage_add N f g]
  unfold levelRunAverage
  congr 1
  exact Finset.sum_congr rfl fun k hk => integral_add (hF k hk) (hG k hk)

private theorem average_integral_mul {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (F : ℕ → Ω → ℝ) (a : ℝ) :
    levelRunAverage N (fun k => ∫ ω, a * F k ω ∂μ) =
      a * levelRunAverage N (fun k => ∫ ω, F k ω ∂μ) := by
  simp_rw [integral_const_mul]
  exact levelAverage_mul _ _ _

/-- Average the integrable upper bound for the positive shortfall. -/
public theorem averaged_room_loss {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : (levelRun N).Nonempty)
    {t s b ℓ ε R C D : ℝ} (ht : 0 < t) (hℓ : 1 ≤ ℓ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hεℓ : 1 / ε ≤ ℓ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hR : R ^ 2 ≤ t * b) (hst : s * ℓ ^ 2 ≤ 2 * t)
    {L A B FL FM FR : ℕ → Ω → ℝ}
    (hL : ∀ k ∈ levelRun N, AEStronglyMeasurable (L k) μ) (hL₀ : ∀ k ω, 0 ≤ L k ω)
    (hA : ∀ k ∈ levelRun N, Integrable (A k) μ)
    (hB : ∀ k ∈ levelRun N, Integrable (B k) μ)
    (hFL : ∀ k ∈ levelRun N, Integrable (FL k) μ)
    (hFM : ∀ k ∈ levelRun N, Integrable (FM k) μ)
    (hFR : ∀ k ∈ levelRun N, Integrable (FR k) μ)
    (hAb : levelRunAverage N (fun k => ∫ ω, A k ω ∂μ) ≤ D * b * Real.sqrt ε)
    (hBb : levelRunAverage N (fun k => ∫ ω, B k ω ∂μ) ≤ D * b * Real.sqrt ε)
    (hFLb : levelRunAverage N (fun k => ∫ ω, FL k ω ∂μ) ≤ C * t * b)
    (hFMb : levelRunAverage N (fun k => ∫ ω, FM k ω ∂μ) ≤ C * s * b)
    (hFRb : levelRunAverage N (fun k => ∫ ω, FR k ω ∂μ) ≤ C * t * b)
    (hbound : ∀ k ∈ levelRun N, ∀ᵐ ω ∂μ, L k ω ≤ A k ω + B k ω +
      (4 * ℓ / t * FM k ω + (1 / (ℓ * t)) * (FL k ω + FR k ω)) + 68 * R ^ 2 / (ℓ * t)) :
    (∀ k ∈ levelRun N, Integrable (L k) μ) ∧
      levelRunAverage N (fun k => ∫ ω, L k ω ∂μ) ≤ (2 * D + 10 * C + 68) * b * Real.sqrt ε := by
  let x := 4 * ℓ / t
  let y := 1 / (ℓ * t)
  let z := 68 * R ^ 2 / (ℓ * t)
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  let V (k : ℕ) (ω : Ω) :=
    A k ω + B k ω + (x * FM k ω + y * (FL k ω + FR k ω)) + z
  have hVi k hk : Integrable (V k) μ :=
    (((hA k hk).add (hB k hk)).add
      (((hFM k hk).const_mul x).add (((hFL k hk).add (hFR k hk)).const_mul y))).add
      (integrable_const z)
  have hLi k hk : Integrable (L k) μ := (hVi k hk).mono' (hL k hk) (by
    filter_upwards [hbound k hk] with ω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hL₀ k ω)]
    exact hw)
  refine ⟨hLi, (levelAverage_le fun k hk => integral_mono_ae (hLi k hk) (hVi k hk) (hbound k hk)).trans ?_⟩
  have hRW : levelRunAverage N (fun k => ∫ ω, V k ω ∂μ) =
      (levelRunAverage N (fun k => ∫ ω, A k ω ∂μ) + levelRunAverage N (fun k => ∫ ω, B k ω ∂μ)) +
      (x * levelRunAverage N (fun k => ∫ ω, FM k ω ∂μ) +
        y * (levelRunAverage N (fun k => ∫ ω, FL k ω ∂μ) +
          levelRunAverage N (fun k => ∫ ω, FR k ω ∂μ))) + z := by
    unfold V
    rw [average_integral_add μ N (F := fun k ω =>
        A k ω + B k ω + (x * FM k ω + y * (FL k ω + FR k ω)))
      (G := fun _ _ => z) (fun k hk =>
        ((hA k hk).add (hB k hk)).add (((hFM k hk).const_mul x).add
          (((hFL k hk).add (hFR k hk)).const_mul y))) (fun _ _ => integrable_const z)]
    simp_rw [integral_const, probReal_univ, one_smul]
    rw [levelAverage_const hN, average_integral_add μ N (F := fun k ω => A k ω + B k ω)
      (G := fun k ω => x * FM k ω + y * (FL k ω + FR k ω))
      (fun k hk => (hA k hk).add (hB k hk)) (fun k hk =>
        ((hFM k hk).const_mul x).add (((hFL k hk).add (hFR k hk)).const_mul y)),
      average_integral_add μ N hA hB,
      average_integral_add μ N (F := fun k ω => x * FM k ω)
        (G := fun k ω => y * (FL k ω + FR k ω))
        (fun k hk => (hFM k hk).const_mul x) (fun k hk => ((hFL k hk).add (hFR k hk)).const_mul y),
      average_integral_mul, average_integral_mul, average_integral_add μ N hFL hFR]
  rw [hRW]
  have hMx : x * (C * s * b) ≤ 8 * C * b / ℓ := by
    dsimp only [x]
    have h := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ C * b)
    field_simp [ht.ne', hℓ₀.ne']
    nlinarith only [h]
  have hRx : z ≤ 68 * b / ℓ := by
    dsimp only [z]
    field_simp [ht.ne', hℓ₀.ne']
    linarith only [hR]
  have hy' : y * (C * t * b + C * t * b) = 2 * C * b / ℓ := by
    dsimp only [y]
    field_simp
    ring
  have h_inv : 1 / ℓ ≤ Real.sqrt ε := by
    have hh := (div_le_iff₀ hε).mp hεℓ
    have hr := Real.sqrt_le_sqrt hε₁
    rw [Real.sqrt_one] at hr
    have hh' : 1 / ℓ ≤ ε := (div_le_iff₀ hℓ₀).mpr (by linarith)
    exact hh'.trans (by nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε])
  have htotal := mul_le_mul_of_nonneg_left h_inv (by positivity : 0 ≤ (10 * C + 68) * b)
  have hx' := (mul_le_mul_of_nonneg_left hFMb hx).trans hMx
  have hy'' := (mul_le_mul_of_nonneg_left (add_le_add hFLb hFRb) hy).trans_eq hy'
  have he : 8 * C * b / ℓ + 2 * C * b / ℓ + 68 * b / ℓ = (10 * C + 68) * b * (1 / ℓ) := by ring
  calc
    _ ≤ (D * b * Real.sqrt ε + D * b * Real.sqrt ε) +
        (8 * C * b / ℓ + 2 * C * b / ℓ) + 68 * b / ℓ :=
      add_le_add (add_le_add (add_le_add hAb hBb) (add_le_add hx' hy'')) hRx
    _ = 2 * D * b * Real.sqrt ε + (10 * C + 68) * b * (1 / ℓ) := by rw [← he]; ring
    _ ≤ _ := by linarith only [htotal]

end KPZ.Room
