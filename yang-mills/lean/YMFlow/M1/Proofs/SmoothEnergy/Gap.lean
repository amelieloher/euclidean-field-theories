module

public import YMFlow.M1.Proofs.SmoothEnergy.Final
public import YMFlow.M1.Proofs.SmoothEnergy.Body
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10

/-!
# SmoothEnergy: the `Good` bounds of the mixed derivatives of `H - S` at every defined level `m ≥ 1`
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem good_gap_of_ups (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) {F : Flow K} {m : ℕ}
    {hm : F.Def m} {D D' Cm : ℝ} (hDD : D ≤ D') (hC : 0 ≤ Cm)
    (hΥ : IsCk 6 (F.Upsilon m hm) Finset.univ)
    (hUps : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link (Torus (F.side m)))
      (As : Fin j → Field (Torus (F.side m)) (Lie N)), (∀ i, IsUnitFieldAt (es i) (As i)) →
      Good (F.law m hm) D' (SmoothEnergy.bound F m D' Cm) (mixedDeriv (F.Upsilon m hm) As)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link (Torus (F.side m)))
      (As : Fin j → Field (Torus (F.side m)) (Lie N)), (∀ i, IsUnitFieldAt (es i) (As i)) →
      Good (F.law m hm) D (SmoothEnergy.bound F m D Cm) (mixedDeriv (SmoothEnergy.gap F m hm) As) := by
  intro j hj1 hj5 es As hA
  haveI := (@Lib.Misc.isProbabilityMeasure_law _ _ _ F _ hm)
  have hα3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hu1 := Lib.Gaussian.one_le_log hα3
  have hfun : mixedDeriv (SmoothEnergy.gap F m hm) As = fun U => -mixedDeriv (F.Upsilon m hm) As U :=
    funext fun U => mixedDeriv_const_sub hN h hj1 (by omega) (c := SmoothEnergy.gap F m hm 1)
      (fun U => by rw [gap_eq]) hΥ As U
  rw [hfun]
  refine good_mono_exp hDD (hUps j hj1 hj5 es As hA).neg ?_
  unfold SmoothEnergy.bound
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
    (Real.rpow_le_rpow_of_exponent_le hu1 hDD))) hC

end YMFlow.M1.SmoothEnergy
