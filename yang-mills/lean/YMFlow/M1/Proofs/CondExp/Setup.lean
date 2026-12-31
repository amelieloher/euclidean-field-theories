module
public import YMFlow.M1.Statements.Volume
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Probability.Independence.Integration
public import YMFlow.M1.Statements.Large
public import YMFlow.Defs.Lattice
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.M1.Statements.Laws
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Haar.RJ1

/-!
# CondExp helper: the standing hypotheses of Statement 9.1 in the form used by the proof, and the numerics
-/

public section

noncomputable section

namespace YMFlow.M1.CondExp

open MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

variable {F : Flow K} {M : ℕ} {hM : F.Def M} {R h : ℕ}

theorem side_succ_eq (F : Flow K) (m : ℕ) : (F.side m : ℕ) = K.b ^ (F.n - m) * F.L' := rfl

/-- The hypotheses of Statement 9.1 give the standing facts. -/
theorem mkSetup (hJ : Joint.Stmt N ε K) (hH : Hinv.Stmt N ε K) (hRe : Realise.Stmt N ε K)
    {cstar βbar1 : ℝ} (hLev : LevelsHold K cstar βbar1) {β : ℝ} (hβ : βbar1 ≤ β) {R : ℕ}
    (hR4 : 4 ∣ R) (hRq : 3 * ((K.R₀ : ℝ) + 2) / 2 + 3 ≤ (R : ℝ) / 4)
    (hRlt : 2 * (R : ℝ) < (K.b : ℝ) ^ (3 * ε * (K.stepsM1 β : ℝ)))
    {F : Flow K} {L : ℕ+} (hF : F.IsLevelFlow β L) (hM : F.Def (K.levelM β)) :
    Lib.Haar.Setup F (K.levelM β) hM R (YMFlow.CondExp.hgt K β R) := by
  have hMn : K.levelM β ≤ F.n := hM.1
  have hn : F.n = K.stepsM1 β := hF.1
  have hlev := (hLev.2 β hβ).2.2.2.2.1
  have hb1 : (1 : ℝ) ≤ K.b := by exact_mod_cast K.b_pos
  refine ⟨hRe.1, hRe.2.1, hH.1, ((hJ.2 F).1 _ hM).2.2.2, ((hJ.2 F).1 _ hM).2.2.1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨R', rfl⟩ := hR4
    unfold YMFlow.CondExp.hgt
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num), ← mul_assoc]
  · have : (6 * K.R₀ + 24 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  · have h1 : 3 * ε * (K.stepsM1 β : ℝ) ≤ ((F.n - K.levelM β : ℕ) : ℝ) := by
      rw [Nat.cast_sub hMn, hn]
      exact hlev
    have h2 := Real.rpow_le_rpow_of_exponent_le hb1 h1
    rw [Real.rpow_natCast] at h2
    have h3 : 2 * R < K.b ^ (F.n - K.levelM β) := by
      have := hRlt.trans_le h2
      exact_mod_cast this
    rw [side_succ_eq]
    exact h3.trans_le (Nat.le_mul_of_pos_right _ F.L'.pos)
  · rw [side_succ_eq, side_succ_eq, ← mul_assoc, ← pow_add]
    congr 2
    omega

end YMFlow.M1.CondExp
