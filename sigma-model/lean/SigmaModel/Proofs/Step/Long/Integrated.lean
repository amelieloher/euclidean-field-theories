module

public import SigmaModel.Proofs.Step.Long.TailIntegral

/-! Absorbing the exceptional envelope into a load-polynomial integrated bound
for MovedLong (L1822, L1877–L1881). -/

public section

namespace SigmaModel.MovedLongAux

open MeasureTheory
open scoped Matrix

/-- The large-step threshold absorbs all scale factors in the exceptional integral.
The final polynomial exponent is independent of the block side. -/
theorem integrated_envelopes (n : ℕ) (Cb Cd : ℝ) (hCb : 0 ≤ Cb) (hCd : 1 ≤ Cd) :
    ∃ F : ℝ → ℝ, (∀ K, 1 ≤ F K) ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (cov : Matrix I I ℝ) (K : ℝ)
      (X : StepData) (H N Cg J : ℝ) (s : ℕ),
      1 ≤ K → F K ≤ J → 14212 ≤ s → X.IsLarge s J →
      1 ≤ H → 0 ≤ N → 0 ≤ Cg → cov.PosSemidef → (∀ i, cov i i ≤ K) →
      1 + (Fintype.card I : ℝ) ≤ Cd * X.big ^ 4 * H ^ 2 →
      ∀ (f : (I → ℝ) → ℝ), Integrable f (Bg.gaussianCoords 0 cov) →
        (∀ z, f z ≤ Cb * X.big ^ 96 * X.b ^ 192 * H ^ 2032176 *
          (1 + ‖z‖) ^ 3528 * N) →
        (∀ z, ‖z‖ ≤ X.p / (K * (n + 1 : ℕ)) → f z ≤ Cg * H ^ 41472 * N) →
        (∫ z, f z ∂Bg.gaussianCoords 0 cov) ≤ (Cg + 1) * H ^ 2039234 * N := by
  obtain ⟨C, hC, htail⟩ := gaussian_sup_tail 3528
  let A := fun K : ℝ => Cb * C * Cd ^ 3529 * (1 + √K) ^ 3528
  let F := fun K : ℝ => max 1 (max (A K) (4 * K ^ 3 * ((n : ℝ) + 1) ^ 2))
  refine ⟨F, fun K => le_max_left _ _, ?_⟩
  intro I _ _ cov K X H N Cg J s hK hF hs hlarge hH hN hCg hCovPos hdiag hsize f hf hbad hgood
  let τ := X.p / (K * ((n : ℝ) + 1))
  let E := {z : I → ℝ | τ < ‖z‖}
  let g := fun z : I → ℝ => (1 + ‖z‖) ^ 3528
  let b := Cb * X.big ^ 96 * X.b ^ 192 * H ^ 2032176 * N
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hτ : 0 ≤ τ := by
    dsimp [τ]
    positivity [show 0 ≤ X.p from zero_le_one.trans hlarge.one_le_p]
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity [show 0 ≤ X.big from zero_le_one.trans hlarge.normal.big,
      show 0 ≤ X.b from zero_le_one.trans hlarge.normal.strength]
  have hg := Bg.Homotopy.gaussian_power_integrable (0 : I → ℝ) cov 3528
  let μ := Bg.gaussianCoords (0 : I → ℝ) cov
  have hprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Bg.gaussianCoords (0 : I → ℝ) cov)
    infer_instance
  let _ : IsProbabilityMeasure μ := hprob
  have hsplit := integral_split μ E hE f g hf hg (Cg * H ^ 41472 * N) b
    (by positivity) hb
    (fun z hz => hgood z (by push_cast; exact le_of_not_gt hz))
    (fun z hz => by
      dsimp [b, g]
      exact (hbad z).trans_eq (by ac_rfl))
  have ht := htail cov K τ hCovPos hK₀ hτ hdiag
  have hbig : 1 ≤ X.big := hlarge.normal.big
  have hstrength : 1 ≤ X.b := hlarge.normal.strength
  have hAt : A K ≤ J := ((le_max_left _ _).trans (le_max_right 1 _)).trans hF
  have hrate : 4 * K ^ 3 * ((n : ℝ) + 1) ^ 2 ≤ J :=
    ((le_max_right _ _).trans (le_max_right 1 _)).trans hF
  have hJ : 1 ≤ J := (le_max_left _ _).trans hF
  let c := (4 * K ^ 3 * ((n : ℝ) + 1) ^ 2)⁻¹
  have hc : 0 < c := by positivity
  have hcJ : J⁻¹ ≤ c := inv_anti₀ (by positivity : 0 <
      4 * K ^ 3 * ((n : ℝ) + 1) ^ 2) hrate
  have hAbs := absorb_gaussian hlarge hJ (by dsimp [A]; positivity : 0 ≤ A K)
    hc hs (by omega : 192 ≤ s) hAt hcJ
  have he : -τ ^ 2 / (4 * K) = -c * X.p ^ 2 := by
    dsimp [τ, c]
    field_simp [hK₀.ne']
  have htailb : b * (∫ z in E, g z ∂μ) ≤ H ^ 2039234 * N := by
    calc
      _ ≤ b * (C * (1 + (Fintype.card I : ℝ)) ^ 3529 * (1 + √K) ^ 3528 *
          Real.exp (-τ ^ 2 / (4 * K))) := mul_le_mul_of_nonneg_left ht hb
      _ ≤ b * (C * (Cd * X.big ^ 4 * H ^ 2) ^ 3529 * (1 + √K) ^ 3528 *
          Real.exp (-τ ^ 2 / (4 * K))) := by gcongr
      _ = (A K * (X.big ^ 96 * X.big ^ 14116) * X.b ^ 192 *
          Real.exp (-c * X.p ^ 2)) * ((H ^ 2032176 * H ^ 7058) * N) := by
        rw [he]
        dsimp only [A, b]
        simp only [mul_pow, ← pow_mul, Nat.reduceMul]
        generalize X.big ^ 96 = a₁, X.big ^ 14116 = a₂, X.b ^ 192 = a₃,
          H ^ 2032176 = a₄, H ^ 7058 = a₅, Cd ^ 3529 = a₆, (1 + √K) ^ 3528 = a₇
        ac_rfl
      _ = (A K * X.big ^ 14212 * X.b ^ 192 * Real.exp (-c * X.p ^ 2)) *
          (H ^ 2039234 * N) := by rw [← pow_add, ← pow_add]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hAbs
  have hgoodpow : H ^ 41472 ≤ H ^ 2039234 := pow_le_pow_right₀ hH (by omega)
  refine hsplit.trans ?_
  calc
    _ ≤ Cg * H ^ 2039234 * N + H ^ 2039234 * N :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgoodpow hCg) hN) htailb
    _ = _ := by rw [add_mul, add_mul, one_mul]

end SigmaModel.MovedLongAux

