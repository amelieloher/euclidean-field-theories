module

public import SigmaModel.Proofs.Mob.RadialReduction.ApproximationBudget

/-! L5188–L5191. The Taylor polynomial at the strength-dependent error scale. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

theorem budgeted_approximation {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (hΨ : MobRadialTest Ψ ψ) (M : ℝ) (hM : 2 < M) :
    let r := ⌈M⌉₊+2
    ∃ (a : ℕ → ℝ) (C : ℝ) (D : ℕ), 0 ≤ C ∧ 1 ≤ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (p : ℝ≥0), 1 ≤ p → ∀ (R Cm Cr bstar : ℝ), 0 ≤ R → 0 ≤ Cm → 0 ≤ Cr →
        1 ≤ bstar → 2*Cm ≤ bstar → 4*Cr ≤ bstar →
        ∀ f v : Ω → Amb n, StronglyMeasurable f → StronglyMeasurable v →
        (∀ q, ‖v q‖ ≤ R) →
        SpinLpLe μ (p*D) (fun q => ‖f q‖-1) (2*Cm/bstar) →
        SpinLpLe μ (p*D) (fun q => ‖f q-v q‖) (4*Cr*bstar^(-M-3)) →
        SpinLpLe μ p (fun q => Ψ (f q) -
          ∑ j : Fin (r+1), a j • radialContract n j.val (tensorPow (2*j.val+1) (v q)))
          ((C*(2*Cm)^(r+1)+(∑ j ∈ Finset.range (r+1),
            |a j| * (2*((2*j+1:ℝ)*(R+1)^(2*j))))*(4*Cr))*bstar^(-M-1)) := by
  intro r
  obtain ⟨a,C,D,hC,hD,hpoly⟩ := radial_approximate_reference hΨ r
  refine ⟨a,C,D,hC,hD,?_⟩
  intro Ω _ μ _ p hp R Cm Cr bstar hR hCm hCr hb hCm' hCr' f v hf hv hV hLength hRef
  have hb₀ : 0 < bstar := zero_lt_one.trans_le hb
  let δ := 2*Cm/bstar
  let η := 4*Cr*bstar^(-M-3)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := (div_le_one hb₀).mpr hCm'
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 := by
    have hh : bstar^(-M-3) ≤ bstar^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith only [hM])
    rw [Real.rpow_neg_one] at hh
    calc
      _ ≤ 4*Cr*bstar⁻¹ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 4*Cr/bstar := by rw [div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hb₀).mpr hCr'
  have hOrder : M+1 ≤ ((r+1:ℕ):ℝ) := by
    have hh := Nat.le_ceil M
    dsimp [r]
    push_cast
    linarith only [hh]
  let K := ∑ j ∈ Finset.range (r+1), |a j| * (2*((2*j+1:ℝ)*(R+1)^(2*j)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hh := hpoly μ p hp f v hf hv R δ η hR hδ hδ₁ hη hη₁ hV hLength hRef
  have hh' : SpinLpLe μ p _ ((C*(2*Cm)^(r+1)+K*(4*Cr))*bstar^(-M-1)) :=
    ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal
      (radial_error_budget hb hC hK (by positivity) (by positivity) r hOrder))⟩
  convert hh' using 1
  funext q
  exact congrArg (Ψ (f q) - ·) (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => a j • radialContract n j (tensorPow (2*j+1) (v q))) (r+1))

end SigmaModel.MobRadialReduction
