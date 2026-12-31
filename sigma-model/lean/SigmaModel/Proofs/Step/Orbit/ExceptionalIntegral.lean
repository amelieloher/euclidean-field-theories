module

public import SigmaModel.Proofs.Step.Long.TailIntegral

/-! The Gaussian tail in the short-orbit argument (L1820–L1824).
The polynomial envelope is the one used by MovedLong; the coefficient is made
arbitrarily small before the step is quantified. -/

public section

namespace SigmaModel.Orbit

open MeasureTheory MovedLongAux
open scoped Matrix

/-- Absorb a polynomial Gaussian tail into any prescribed fraction of the old jet budget.
The dimension bound may include any constants fixed before the large-strength threshold. -/
theorem small_exception_integral (n a b d q : ℕ) (Cb Cd K ε : ℝ)
    (hCb : 0 ≤ Cb) (hCd : 1 ≤ Cd) (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ X : StepData, ∀ s : ℕ,
      a + d * (q + 1) ≤ s → b ≤ s → X.IsLarge s J →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (cov : Matrix I I ℝ),
        cov.PosSemidef → (∀ i, cov i i ≤ K) →
        1 + (Fintype.card I : ℝ) ≤ Cd * X.big ^ d →
        ∀ (N : ℝ) (f : (I → ℝ) → ℝ), 0 ≤ N →
          Integrable f (Bg.gaussianCoords 0 cov) →
          (∀ z, f z ≤ Cb * X.big ^ a * X.b ^ b * (1 + ‖z‖) ^ q * N) →
          (∫ z in {z : I → ℝ | X.p / (K * (n + 1 : ℕ)) < ‖z‖},
            f z ∂Bg.gaussianCoords 0 cov) ≤ ε * N := by
  obtain ⟨C, hC, htail⟩ := gaussian_sup_tail q
  let A := Cb * C * Cd ^ (q + 1) * (1 + √K) ^ q
  let c := (4 * K ^ 3 * ((n : ℝ) + 1) ^ 2)⁻¹
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let J₀ := max 1 (max (A / ε) c⁻¹)
  refine ⟨J₀, le_max_left _ _, ?_⟩
  intro J hJ X s ha hb hlarge I _ _ cov hcov hdiag hcard N f hN hf henv
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hJ
  have hτ : 0 ≤ X.p / (K * (n + 1 : ℕ)) := by
    positivity [show 0 ≤ X.p from zero_le_one.trans hlarge.one_le_p]
  let t := X.p / (K * (n + 1 : ℕ))
  let E := {z : I → ℝ | t < ‖z‖}
  let g := fun z : I → ℝ => (1 + ‖z‖) ^ q
  let μ := Bg.gaussianCoords (0 : I → ℝ) cov
  let D := Cb * X.big ^ a * X.b ^ b * N
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity [show 0 ≤ X.big from zero_le_one.trans hlarge.normal.big,
      show 0 ≤ X.b from zero_le_one.trans hlarge.normal.strength]
  have hg := Bg.Homotopy.gaussian_power_integrable (0 : I → ℝ) cov q
  have hle : (∫ z in E, f z ∂μ) ≤ D * ∫ z in E, g z ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hf.integrableOn (hg.const_mul D).integrableOn
    intro z
    exact (henv z).trans_eq (by dsimp [D, g]; ring)
  have htail' := htail cov K t hcov hK0 hτ hdiag
  have hrate : J⁻¹ ≤ c :=
    inv_anti₀ (inv_pos.mpr hc) (((le_max_right _ _).trans (le_max_right _ _)).trans hJ)
      |>.trans_eq (inv_inv _)
  have hcoeff : A / ε ≤ J := ((le_max_left _ _).trans (le_max_right _ _)).trans hJ
  have habs := absorb_gaussian hlarge hJ1 (div_nonneg hA hε.le) hc ha hb hcoeff hrate
  have he : -t ^ 2 / (4 * K) = -c * X.p ^ 2 := by
    dsimp [t, c]
    push_cast
    field_simp [hK0.ne']
  refine hle.trans ?_
  calc
    _ ≤ D * (C * (1 + (Fintype.card I : ℝ)) ^ (q + 1) * (1 + √K) ^ q *
        Real.exp (-t ^ 2 / (4 * K))) := mul_le_mul_of_nonneg_left htail' hD
    _ ≤ D * (C * (Cd * X.big ^ d) ^ (q + 1) * (1 + √K) ^ q *
        Real.exp (-t ^ 2 / (4 * K))) := by gcongr
    _ = (A / ε * X.big ^ (a + d * (q + 1)) * X.b ^ b *
        Real.exp (-c * X.p ^ 2)) * (ε * N) := by
      rw [he]
      dsimp [D, A]
      rw [mul_pow, ← pow_mul, pow_add]
      field_simp [hε.ne']
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) habs

end SigmaModel.Orbit

