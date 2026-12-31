module

public import SigmaModel.Proofs.Step.Tail.Calm
public import SigmaModel.Proofs.Step.Tail.GaussianMoment
public import SigmaModel.Proofs.Step.Tail.TailBudget

/-! The integrated Gaussian envelope for MovedTail (L1820–L1823). -/

public section

namespace SigmaModel.StepTail

open MeasureTheory
open scoped Matrix

/-- The tail integral retains the requested exponential rate after absorbing
the polynomial window and strength factors. -/
theorem polynomial_tail_integral (q a b l : ℕ) :
    ∃ Cm : ℝ, 0 < Cm ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
      (X : StepOn 𝕜 n G G') (P : Finset G') (K V J Cb Cd H N : ℝ) (s : ℕ),
      0 < n → 1 ≤ K → 0 < V → 8 * (n : ℝ) * V ≤ K →
      8 * (n : ℝ) * V * K ≤ J →
      0 ≤ Cb → 1 ≤ Cd → 1 ≤ H → 0 ≤ N →
      Cb * Cm * Cd ^ (q + 1) * (1 + Real.sqrt V) ^ q ≤ J →
      a + 4 * (q + 1) ≤ s → b ≤ s → X.toStepData.IsLarge s J →
      let I := X.free P ∅ × Fin n
      let cov : Matrix I I ℝ := Matrix.kronecker (X.matC P ∅) 1
      cov.PosSemidef → (∀ i, cov i i ≤ V) →
      1 + (Fintype.card I : ℝ) ≤ Cd * X.big ^ 4 * H ^ 2 →
      ∀ f : (I → ℝ) → ℝ, IntegrableOn f (X.calm P K)ᶜ (X.noise n P ∅) →
        (∀ z, f z ≤ Cb * X.big ^ a * X.b ^ b * H ^ l * (1 + ‖z‖) ^ q * N) →
        (∫ z in (X.calm P K)ᶜ, f z ∂X.noise n P ∅) ≤
          H ^ (l + 2 * (q + 1)) * Real.exp (-X.p ^ 2 / K ^ 2) * N := by
  classical
  obtain ⟨Cm, hCm, hm⟩ := coordinate_event_moment q
  refine ⟨Cm, hCm, ?_⟩
  intro 𝕜 G G' _ _ _ n X P K V J Cb Cd H N s hn hK hV hKV hJ hCb hCd hH hN
    hconstant ha hb hlarge I cov hcov hdiag hsize f hf hbound
  let c := (8 * (n : ℝ) * V * K)⁻¹
  let t := X.p / Real.sqrt ((n : ℝ) * K)
  let A := Cb * Cm * Cd ^ (q + 1) * (1 + Real.sqrt V) ^ q
  let g := fun z : I → ℝ => (1 + ‖z‖) ^ q
  let B := Cb * X.big ^ a * X.b ^ b * H ^ l * N
  let S := (X.calm P K)ᶜ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hp : 0 ≤ X.p := zero_le_one.trans hlarge.one_le_p
  have hbig : 1 ≤ X.big := hlarge.normal.big
  have hb₀ : 1 ≤ X.b := hlarge.normal.strength
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hS : MeasurableSet S := (calm_measurable X P K).compl
  have hsup : ∀ z ∈ S, t < ‖z‖ := calm_compl_subset X P K hK₀ hn hp
  have hmoment := hm cov V t hcov hV ht hdiag S hS hsup
  have hgi : Integrable g (X.noise n P ∅) :=
    Bg.Homotopy.gaussian_power_integrable (0 : I → ℝ) cov q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have henv' (z : I → ℝ) (_ : z ∈ S) : f z ≤ B * g z := by
    exact (hbound z).trans_eq (by dsimp [B, g]; ring)
  have hInt := integrate_envelope (X.noise n P ∅) S hS f g B _ hf hgi.integrableOn hB
    henv' hmoment
  have hc₀ : 0 < 8 * (n : ℝ) * V * K := by positivity
  have hcJ : J⁻¹ ≤ c := inv_anti₀ hc₀ hJ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsmall := absorb_half_gaussian (X := X.toStepData) (c := c) (d := c)
    hlarge hA hconstant ha hb hcJ
  have hexp : -t ^ 2 / (4 * V) = -(c + c) * X.p ^ 2 := by
    dsimp [t, c]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * K)]
    field_simp [hn'.ne', hV.ne', hK₀.ne']
    ring
  have hrate : Real.exp (-c * X.p ^ 2) ≤ Real.exp (-X.p ^ 2 / K ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hpow : 8 * (n : ℝ) * V * K ≤ K ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hKV hK₀.le]
    have hc' : (K ^ 2)⁻¹ ≤ c := inv_anti₀ hc₀ hpow
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg X.p)]
  refine hInt.trans ?_
  calc
    _ ≤ B * (Cm * (Cd * X.big ^ 4 * H ^ 2) ^ (q + 1) *
      (1 + Real.sqrt V) ^ q * Real.exp (-t ^ 2 / (4 * V))) := by gcongr
    _ = (A * X.big ^ (a + 4 * (q + 1)) * X.b ^ b *
        Real.exp (-(c + c) * X.p ^ 2)) * (H ^ (l + 2 * (q + 1)) * N) := by
      rw [hexp]
      dsimp only [B, A]
      simp only [mul_pow, ← pow_mul, pow_add]
      ring
    _ ≤ Real.exp (-c * X.p ^ 2) * (H ^ (l + 2 * (q + 1)) * N) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ Real.exp (-X.p ^ 2 / K ^ 2) * (H ^ (l + 2 * (q + 1)) * N) :=
      mul_le_mul_of_nonneg_right hrate (by positivity)
    _ = _ := by ring

end SigmaModel.StepTail
