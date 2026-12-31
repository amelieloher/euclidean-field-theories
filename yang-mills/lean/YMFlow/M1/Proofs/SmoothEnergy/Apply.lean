module

public import YMFlow.M1.Proofs.SmoothEnergy.GradL2
public import YMFlow.M1.Statements.Energy
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10

/-!
# SmoothEnergy: the integration by parts (Statement 5.5) at a level
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem isCk_mono {R : Type} [DecidableEq R] {k k' : WithTop ℕ∞} {f : Field R (SU N) → ℝ}
    {X : Finset (Link R)} (h : IsCk k f X) (hk : k' ≤ k) : IsCk k' f X :=
  fun U => (h U).of_le hk

theorem ibp_level (hIbp : Ibp.Stmt N) {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp eps : ℝ} (h1 : 1 ≤ m)
    (hB : Pointwise.Body F m hm Cp) (hCp : 1 ≤ Cp) (heps : 0 < eps)
    (hfirst : ∀ (e : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N)),
      IsUnitFieldAt e A →
      eLpNorm (mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => A)) 2 (F.law m hm) ≤ ENNReal.ofReal eps) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link (Torus (F.side m)))
      (As : Fin j → Field (Torus (F.side m)) (Lie N)), (∀ l, IsUnitFieldAt (es l) (As l)) →
      AEStronglyMeasurable (mixedDeriv (F.Upsilon m hm) As) (F.law m hm) ∧
      eLpNorm (mixedDeriv (F.Upsilon m hm) As) 2 (F.law m hm) ≤
        ENNReal.ofReal (2 * (Cp * F.βs m ^ 6) ^ 2 * eps ^ ((2 : ℝ) ^ (1 - (j : ℝ)))) := by
  obtain ⟨-, hΥ, hH, -, -, hd⟩ := hB
  have hα3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hα : 1 ≤ F.βs m := by linarith
  have hP : 1 ≤ Cp * F.βs m ^ 6 := by
    have : 1 ≤ F.βs m ^ 6 := one_le_pow₀ hα
    nlinarith
  have hη0 : 0 < (Cp * F.βs m ^ 6)⁻¹ := by positivity
  have hη1 : (Cp * F.βs m ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
  haveI := (@Lib.Misc.isProbabilityMeasure_law _ _ _ F _ hm)
  have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → F.βs m ^ k ≤ F.βs m ^ 6 := fun k _ hk =>
    pow_le_pow_right₀ hα hk
  have hbd : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ∀ (es : Fin k → Link (Torus (F.side m)))
      (As : Fin k → Field (Torus (F.side m)) (Lie N)), (∀ i, IsUnitFieldAt (es i) (As i)) → ∀ U,
      |mixedDeriv (F.energyAt m hm) As U| ≤ Cp * F.βs m ^ 6 ∧
      |mixedDeriv (F.Upsilon m hm) As U| ≤ Cp * F.βs m ^ 6 := by
    intro k hk1 hk6 es As hA U
    have h := hd k hk1 hk6 es As hA U
    have hCp0 : 0 ≤ Cp := by linarith
    have h2 : Cp * F.βs m ^ k ≤ Cp * F.βs m ^ 6 := mul_le_mul_of_nonneg_left (hpow k hk1 hk6) hCp0
    have a1 := abs_nonneg (mixedDeriv (F.energyAt m hm) As U)
    have a2 := abs_nonneg (mixedDeriv (F.Upsilon m hm) As U)
    exact ⟨by linarith, by linarith⟩
  have := hIbp (F.side m) (F.law m hm) (F.energyAt m hm) (F.Upsilon m hm) 5 (Cp * F.βs m ^ 6)⁻¹ eps
    inferInstance ⟨0, by
      have := (Lib.Misc.isEnergy_law F hm h1).2
      simpa using this⟩
    (isCk_mono hH (by exact_mod_cast le_top)) (by norm_num) hη0 hη1 heps
    (isCk_mono hΥ (by norm_num))
    (fun e A hA U => by rw [inv_inv]; exact (hbd 1 le_rfl (by norm_num) (fun _ => e) (fun _ => A)
      (fun _ => hA) U).1)
    (fun i hi1 hi5 es As hA U => by
      rw [inv_inv]; exact (hbd i (by omega) (by omega) es As hA U).2)
    hfirst
  intro j hj1 hj5 es As hA
  obtain ⟨hm1, hm2⟩ := this j hj1 hj5 es As hA
  refine ⟨hm1, hm2.trans (le_of_eq ?_)⟩
  congr 1
  rw [inv_pow, inv_inv]

end YMFlow.M1.SmoothEnergy
