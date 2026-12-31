module

public import SigmaModel.Proofs.Spin.Contraction.LiftedOutput
public import SigmaModel.Proofs.Spin.Contraction.StrengthBounds
public import SigmaModel.Proofs.Spin.Linear.Window
public import SigmaModel.Proofs.Spin.Linear.Value

/-!
# Geometry and polynomial bounds for the realized output chart

L3439, L3445. Fix the side and make the adjacent strengths sufficiently
large. The lifted output coordinates and the admissible variations
then have polynomial bounds in the chart scale.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

private theorem output_distance_bound {O : Lattice} {b : ℝ} (hlog : 1 ≤ Real.log b)
    (y : spinWindow O (spinRadius 1 b)) :
    euclNorm (y.1 - O) ≤ 4 * Real.log b ^ 10 := by
  exact (SpinLinearBounds.window_distance y).trans
    (by
      have h := SpinLinearBounds.radius_le_of_log_ge_one hlog
      linarith only [h])

/-- The chart output field has size bounded by a fixed multiple of sigma squared. -/
theorem output_size_poly {O : Lattice} {n : ℕ} {b σ J : ℝ}
    (hlog : Real.log b ≤ 4 * σ) (hb : 1 < b) (hσ : 1 ≤ σ) (hJ : 1 ≤ J)
    (Y : spinWindow O (spinRadius 1 b)) (hY : Y.1 = O)
    (V : Config (spinWindow O (spinRadius 1 b)) n) (hV : spinGood b 3 V) :
    1 ≤ (spinSize Y b J V).toReal ∧ (spinSize Y b J V).toReal ≤ 97 * σ ^ 2 := by
  have hg : 0 < spinNoise b := by unfold spinNoise; positivity
  obtain ⟨hs, _⟩ := spinSize_chord_weight Y hg (zero_lt_one.trans_le hJ) V
  have h := SpinCutoffBounds.size_le Y hY hg hJ V hV
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + 6 * Real.log b ^ 2)] at H
  have hlog₀ := Real.log_nonneg hb.le
  have hlog₂ := pow_le_pow_left₀ hlog₀ hlog 2
  have hs₂ : 1 ≤ σ ^ 2 := one_le_pow₀ hσ
  exact ⟨hs, H.trans (by nlinarith only [hlog₂, hs₂])⟩

/-- Polynomial bound on the output coordinates and their tangent variation.
The numerical constants depend only on the scale definitions. -/
theorem lifted_output_polynomial {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    {b' σ : ℝ} (hb' : 1 < b') (hlog : 1 ≤ Real.log b') (hlog' : Real.log b' ≤ 4 * σ)
    (hσ : 1 ≤ σ) (hg : 0 < spinNoise D.b) (hgb' : spinNoise b' / spinNoise D.b ≤ 2)
    (O : Lattice) (Y : spinWindow O (spinRadius 1 b')) (hY : Y.1 = O)
    (hS : ∀ y : (spinAux L r).Grp 1,
      O + ((spinAux L r).per 1).lift y ∈ spinWindow O (spinRadius 1 b'))
    (V : Config (spinWindow O (spinRadius 1 b')) n) (hV : spinGood b' 3 V)
    (u : spinWindow O (spinRadius 1 b') → Amb n) (hu : SpinVelocity Y b' V u) :
    let p := liftedOutputLabel O hS
    let v := V ∘ p
    let h := fun y => (spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (u (p y))
    (∀ y, ‖D.coords v y‖ ≤ (48 * 4 ^ 12) * σ ^ 12) ∧
      ∀ y, ‖h y‖ ≤ (32 * 4 ^ 20) * σ ^ 20 := by
  intro p v h
  have he : v 0 = V Y := congrArg V (liftedOutputLabel_zero O Y hY hS)
  have hσ₀ := zero_le_one.trans hσ
  have hnoise : 0 < spinNoise b' := by
    unfold spinNoise
    positivity
  constructor
  · intro y
    unfold SpinAuxiliary.coords SpinAuxiliary.pole
    rw [he]
    have hch := SpinLinearBounds.chord_from_centre Y hY V hV (p y)
    have hd := output_distance_bound hlog (p y)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
    calc
      _ ≤ (spinNoise D.b)⁻¹ * (6 * spinNoise b' * Real.log b' ^ 2 *
          euclNorm ((p y).1 - O)) :=
        mul_le_mul_of_nonneg_left ((spinProj_chord_le _ _).trans hch) (inv_nonneg.mpr hg.le)
      _ ≤ (spinNoise D.b)⁻¹ * (6 * spinNoise b' * Real.log b' ^ 2 *
          (4 * Real.log b' ^ 10)) := by gcongr
      _ = 24 * (spinNoise b' / spinNoise D.b) * Real.log b' ^ 12 := by
        rw [show Real.log b' ^ 12 = Real.log b' ^ 2 * Real.log b' ^ 10 by rw [← pow_add]]
        ring
      _ ≤ _ := by
        calc
          _ ≤ 24 * 2 * (4 * σ) ^ 12 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hgb' (by norm_num))
              (pow_le_pow_left₀ (zero_le_one.trans hlog) hlog' _) (by positivity) (by norm_num)
          _ = _ := by ring
  · intro y
    have hd' : euclNorm ((p y).1 - Y.1) ≤ 4 * Real.log b' ^ 10 := by
      rw [hY]
      exact output_distance_bound hlog (p y)
    refine (output_projection_velocity Y b' hg V u hu (p y)).trans ?_
    calc
      _ ≤ 2 * (4 * Real.log b' ^ 10) ^ 2 := by
        gcongr
        exact ObsTorus.euclNorm_nonneg _
      _ ≤ 2 * (4 * (4 * σ) ^ 10) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, mul_pow]; ring

end SigmaModel.SpinContraction
