module

public import SigmaModel.Proofs.Spin.Contraction.PointGeometry
public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights

/-!
# Room in the output chart
L3472–L3477. The auxiliary coarse square has diameter of order r/L.
Choosing L large before the harmonic degree makes the actual output
coordinates fit the radius used by the action expansion.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction

private theorem square_lift_length {m : ℕ} [NeZero m] (y : Site m m) :
    euclNorm ((Periods.square m m).lift y) ≤ m := by
  have hc (i : Fin 2) : |(((Periods.square m m).lift y) i : ℝ)| ≤ (m : ℝ) / 2 := by
    have H (a : ZMod m) : |(a.valMinAbs : ℝ)| ≤ (m : ℝ) / 2 := by
      have h₁ : -(m : ℤ) < a.valMinAbs * 2 := (ZMod.valMinAbs_mem_Ioc a).1
      have h₂ : a.valMinAbs * 2 ≤ (m : ℤ) := (ZMod.valMinAbs_mem_Ioc a).2
      have h₁' : -(m : ℝ) < (a.valMinAbs : ℝ) * 2 := by exact_mod_cast h₁
      have h₂' : (a.valMinAbs : ℝ) * 2 ≤ (m : ℝ) := by exact_mod_cast h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    fin_cases i
    · exact H y.1
    · exact H y.2
  unfold euclNorm
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
  rw [sq_abs] at h₀ h₁
  nlinarith only [h₀, h₁, sq_nonneg (m : ℝ)]

/-- The auxiliary coarse lift lies within eleven times the ratio of radius to side. -/
theorem aux_output_lift_length {L r : ℕ} [NeZero L] (hr : L ≤ r)
    (y : (spinAux L r).Grp 1) :
    euclNorm (((spinAux L r).per 1).lift y) ≤ 11 * (r : ℝ) / L := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hR : 1 ≤ (r : ℝ) / L := (le_div_iff₀ hL).2 (by simpa only [one_mul] using
    (show (L : ℝ) ≤ r by exact_mod_cast hr))
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 4 * (r : ℝ) / L by positivity)
  have hm : (spinAuxSide L r : ℝ) ≤ 11 * (r : ℝ) / L := by
    unfold spinAuxSide
    push_cast
    linarith only [hceil, hR, show 4 * (r : ℝ) / L = 4 * (r / (L : ℝ)) by ring,
      show 11 * (r : ℝ) / L = 11 * (r / (L : ℝ)) by ring]
  have h := square_lift_length (m := towerSide L (spinAuxSide L r) 1 1) y
  exact h.trans (by simpa [towerSide] using hm)

/-- The fixed-pole output array satisfies the action expansion's radius bound. -/
theorem point_output_room {L n : ℕ} [NeZero L] {b b' J : ℝ}
    (D : SpinAuxiliary L (spinRadius 1 b) n) (φ : ℝ → ℝ) (o : Lattice)
    (x : spinWindow o (spinRadius 1 b))
    (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (hY : Y.1 = (ordinaryGrid φ L).index o)
    (hS : ∀ y : (spinAux L (spinRadius 1 b)).Grp 1,
      (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 b)).per 1).lift y ∈
        spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n)
    (hV : spinGood b' 3 V) (hr : L ≤ spinRadius 1 b)
    (hlog : 1 ≤ Real.log b) (hlogb : Real.log b ≤ 2 * D.σ)
    (hlog' : 1 ≤ Real.log b') (hlogb' : Real.log b' ≤ 4 * D.σ)
    (hL : (24 * 16 * 11 * 2 ^ 10 : ℝ) ≤ L)
    (hg : 0 < spinNoise D.b) (hRatio : spinNoise b' / spinNoise D.b ≤ 2) :
    ‖(stepPoint b b' J D φ o x Y hS V).coords‖ ≤ D.σ ^ 12 := by
  let P := stepPoint b b' J D φ o x Y hS V
  have hσ : 0 ≤ D.σ := by linarith
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hradius : (spinRadius 1 b : ℝ) ≤ 2 * (2 * D.σ) ^ 10 :=
    (SpinLinearBounds.radius_le_of_log_ge_one hlog).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlogb _) (by norm_num))
  have he : P.pole = V Y := P.pole_eq hY
  change ‖P.coords‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg hσ _)).2 fun j => ?_
  refine (PiLp.norm_apply_le (D.coords P.output j.1) j.2).trans ?_
  unfold SpinAuxiliary.coords SpinAuxiliary.pole
  change ‖(spinNoise D.b)⁻¹ • spinProj (P.pole : Amb n) (V (P.outLabel j.1))‖ ≤ _
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
  have hc := SpinLinearBounds.chord_from_centre Y hY V hV (P.outLabel j.1)
  have hd : euclNorm ((P.outLabel j.1).1 - (ordinaryGrid φ L).index o) ≤
      11 * (spinRadius 1 b : ℝ) / L := by
    change euclNorm ((ordinaryGrid φ L).index o + _ - (ordinaryGrid φ L).index o) ≤ _
    rw [add_sub_cancel_left]
    exact aux_output_lift_length hr j.1
  calc
    _ ≤ (spinNoise D.b)⁻¹ * (6 * spinNoise b' * Real.log b' ^ 2 *
        euclNorm ((P.outLabel j.1).1 - (ordinaryGrid φ L).index o)) :=
      mul_le_mul_of_nonneg_left ((spinProj_chord_le _ _).trans hc) (inv_nonneg.mpr hg.le)
    _ = 6 * (spinNoise b' / spinNoise D.b) * Real.log b' ^ 2 *
        euclNorm ((P.outLabel j.1).1 - (ordinaryGrid φ L).index o) := by ring
    _ ≤ 6 * 2 * (4 * D.σ) ^ 2 * (11 * (2 * (2 * D.σ) ^ 10) / L) := by
      have hb' : 0 ≤ spinNoise b' / spinNoise D.b := by
        unfold spinNoise
        positivity
      have hd' := hd.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hradius (by norm_num)) hLpos.le)
      gcongr
      exact ObsTorus.euclNorm_nonneg _
    _ = (24 * 16 * 11 * 2 ^ 10 / (L : ℝ)) * D.σ ^ 12 := by ring
    _ ≤ D.σ ^ 12 := mul_le_of_le_one_left (pow_nonneg hσ _) ((div_le_iff₀ hLpos).2
      (by simpa using hL))

end SigmaModel.SpinSource
