module

public import YMFlow.M1.Proofs.SmoothEnergy.First
public import YMFlow.M1.Proofs.SmoothEnergy.CoordGood
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10

/-!
# SmoothEnergy: the `L^D` bounds of the mixed derivatives of `Υ`

`good_ups_large`: for `α` large (`Mean`, `asym_final`), `Good μ D exp(-(log α)^D)` for the mixed derivatives
of `Υ` of order `1 ≤ j ≤ 5` (Statement 5.5 with `k = 5`, then interpolation with `Cp α⁵`).
`good_ups_small`: the other levels (the bound `Cp α^5` of Statement 5.7, measurability by 5.5 with `eps = Cp α`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The pointwise bound of the mixed derivatives of `Υ` by `Cp α^5`. -/
theorem pw_ups {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp : ℝ} (hCp : 1 ≤ Cp)
    (hB : Pointwise.Body F m hm Cp) {j : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ 5)
    {es : Fin j → Link (Torus (F.side m))} {As : Fin j → Field (Torus (F.side m)) (Lie N)}
    (hA : ∀ i, IsUnitFieldAt (es i) (As i)) (U : Field (Torus (F.side m)) (SU N)) :
    |mixedDeriv (F.Upsilon m hm) As U| ≤ Cp * F.βs m ^ 5 := by
  obtain ⟨-, -, -, -, -, hd⟩ := hB
  have hα : 1 ≤ F.βs m := by linarith [(@Lib.Misc.three_le_beta _ _ _ F m hm)]
  have h := hd j hj1 (by omega) es As hA U
  have a1 := abs_nonneg (mixedDeriv (F.energyAt m hm) As U)
  have h2 : Cp * F.βs m ^ j ≤ Cp * F.βs m ^ 5 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hα hj5) (by linarith)
  linarith

theorem good_ups_large (hIbp : Ibp.Stmt N)
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)
    (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp D : ℝ} (hD : 2 ≤ D) (hCp : 1 ≤ Cp)
    (hB : Pointwise.Body F m hm Cp) (h1 : 1 ≤ m)
    (hΥi : Integrable (F.Upsilon m hm) (F.law m hm))
    (hNi : Integrable (fun U => (plaqCount (F.tau m hm / 2) U : ℝ)) (F.law m hm))
    (hT : |∫ U, F.Upsilon m hm U ∂(F.law m hm)| + F.βs m ^ 2 *
        ∫ U, (plaqCount (F.tau m hm / 2) U : ℝ) ∂(F.law m hm) ≤
      ((F.side m : ℕ) : ℝ) ^ 4 * Real.exp (-(Real.log (F.βs m) ^ (D + 3))))
    (hlaw : ∀ Θ : Sym (Torus (F.side m)), (F.law m hm).map (fun V => Θ.pull V) = F.law m hm)
    (hE : SymInv (F.energyAt m hm))
    (hu : ∀ q : ℝ, 1 / 16 ≤ q → q ≤ 1 →
      Cp * Real.exp (Real.log (F.βs m)) ^ 5 * (2 * Cp ^ 2 * Real.exp (Real.log (F.βs m)) ^ 12 *
        Real.exp (tau0 (cOne Cp K.c) D (Real.log (F.βs m))) ^ q) ^ (2 / D) ≤
        Real.exp (-(Real.log (F.βs m) ^ D)))
    {j : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ 5) (es : Fin j → Link (Torus (F.side m)))
    (As : Fin j → Field (Torus (F.side m)) (Lie N)) (hA : ∀ i, IsUnitFieldAt (es i) (As i)) :
    Good (F.law m hm) D (Real.exp (-(Real.log (F.βs m) ^ D))) (mixedDeriv (F.Upsilon m hm) As) := by
  have hα3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hα0 : 0 < F.βs m := by linarith
  have hα1 : 1 ≤ F.βs m := by linarith
  have hfirst := fun e A hA => first_l2 hmul hconj hinv hexp hCp hB hΥi hNi hT hlaw hE e A hA
  have hib := ibp_level hIbp h1 hB hCp (Real.exp_pos _) hfirst j hj1 hj5 es As hA
  refine ⟨hib.1, ?_⟩
  haveI := (@Lib.Misc.isProbabilityMeasure_law _ _ _ F _ hm)
  have hq1 : (1 : ℝ) / 16 ≤ (2 : ℝ) ^ (1 - (j : ℝ)) := by
    have : (2 : ℝ) ^ (-4 : ℝ) ≤ (2 : ℝ) ^ (1 - (j : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
        linarith)
    have e : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    exact e.symm.le.trans this
  have hq2 : (2 : ℝ) ^ (1 - (j : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      linarith)
  have hM : 1 ≤ Cp * F.βs m ^ 5 := by
    have : 1 ≤ F.βs m ^ 5 := one_le_pow₀ hα1
    nlinarith
  have hint := eLpNorm_interp (μ := F.law m hm) (f := mixedDeriv (F.Upsilon m hm) As) hD hM
    (X := 2 * (Cp * F.βs m ^ 6) ^ 2 * Real.exp (tau0 (cOne Cp K.c) D (Real.log (F.βs m))) ^
      ((2 : ℝ) ^ (1 - (j : ℝ)))) (by positivity)
    (fun U => pw_ups hCp hB hj1 hj5 hA U) hib.2
  refine hint.trans (ENNReal.ofReal_le_ofReal ?_)
  have := hu _ hq1 hq2
  rw [Real.exp_log hα0] at this
  convert this using 3
  ring

end YMFlow.M1.SmoothEnergy
