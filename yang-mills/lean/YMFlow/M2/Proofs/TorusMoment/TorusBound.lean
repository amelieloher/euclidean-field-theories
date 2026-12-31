module

public import YMFlow.M2.Proofs.TorusMoment.Abar
public import YMFlow.M2.Proofs.TorusMoment.Real
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep10
import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Taylor.Taylor26

/-!
# The torus clauses: `ā_0 = β` and (e.pererror)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem psiE_zero (F : Flow K) (h0 : F.Def 0) : Lib.Taylor.psiE (F.adm 0 h0) = 0 := by
  funext A
  simp [Lib.Taylor.psiE, Flow.adm, F.data0_E]

/-- **`ā_0 = β`.** -/
theorem abar_zero (hComp : _root_.YMFlow.M2.Composed.Stmt N ε K) (F : Flow K) (h0 : F.Def 0) :
    F.abar 0 h0 = F.βs 0 := by
  obtain ⟨Bj, W, hW⟩ := Lib.OneStep.exists_canonLT (N := N) K.c K.c_pos
  have hWt : ∀ U : Field (Torus (F.side 0)) (SU N), W.onTorus U = (F.adm 0 h0).W.onTorus U := by
    intro U
    have h1 : W.onTorus U = torusSum W.a U := rfl
    rw [h1, hW, Lib.OneStep.torusSum_canon]
    exact (F.data0_W U).symm
  rw [abar_split hComp F 0 h0 W hWt, Lib.OneStep.kernel_canon K.two_le_N W hW,
    torMom_curl _ (by have := Lib.Misc.side_ge_four F 0; omega), psiE_zero]
  have hz : iteratedFDeriv ℝ 2 (0 : Field (Torus (F.side 0)) (Lie N) → ℝ) 0 = 0 := by
    have := iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Field (Torus (F.side 0)) (Lie N)) (F := ℝ) (n := 2)
    exact congrFun this 0
  simp [hz, blockScalar, bilinOf]

/-- The bound `B` of the large sets, from x.omission. -/
def bigB (Cp β c P : ℝ) : ℝ :=
  Cp * β ^ (-c) * Real.log β ^ 10 * Real.exp (-(c * P / (20 * Real.log β ^ 2)))

theorem hOrd_of (hOm : _root_.YMFlow.M2.Omission.Stmt N ε K) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))),
      ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus (F.side m))) =>
          e ∈ X ∧ (((F.side m : ℕ+) : ℕ) : ℝ) / 10 ≤ (sdiam X : ℝ)),
        ∑' es : Fin 1 → Link (Torus (F.side m)),
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (1 + 1) → Link (Torus (F.side m))) : ℝ)) ^ (1 : ℝ)) *
            M2.grpCoef ((F.adm m hm).E X) X 1 (Fin.cons e es : Fin (1 + 1) → Link (Torus (F.side m))) ≤
        ENNReal.ofReal (bigB Cp (F.βs m) K.c (((F.side m : ℕ+) : ℕ) : ℝ)) := by
  obtain ⟨Cord, hCord⟩ := hOm.1 1 le_rfl
  refine ⟨max Cord 0, le_max_right _ _, fun F m hm e => ?_⟩
  have h := hCord F m hm 1 e ((((F.side m : ℕ+) : ℕ) : ℝ) / 10) (by positivity) 1 (by norm_num)
  unfold M2.eTermSum at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hβ : 3 ≤ F.βs m := (F.adm m hm).three_le
  have e1 : (((1 : ℕ) : ℝ) + 1) / 2 - 1 - K.c = -K.c := by norm_num
  have e2 : Real.log (F.βs m) ^ (2 * (1 : ℝ) + 8 * ((1 : ℕ) : ℝ)) = Real.log (F.βs m) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have e3 : K.c / 2 * ((((F.side m : ℕ+) : ℕ) : ℝ) / 10) / Real.log (F.βs m) ^ 2 =
      K.c * (((F.side m : ℕ+) : ℕ) : ℝ) / (20 * Real.log (F.βs m) ^ 2) := by
    field_simp; ring
  rw [e1, e2, e3]
  unfold bigB
  have hpos : 0 ≤ F.βs m ^ (-K.c) * Real.log (F.βs m) ^ 10 *
      Real.exp (-(K.c * (((F.side m : ℕ+) : ℕ) : ℝ) / (20 * Real.log (F.βs m) ^ 2))) := by
    have : 0 ≤ Real.log (F.βs m) := Real.log_nonneg (by linarith)
    positivity
  have := mul_le_mul_of_nonneg_right (le_max_left Cord 0) hpos
  simpa only [mul_assoc] using this

theorem bigB_le {Cp β c P : ℝ} (hCp : 0 ≤ Cp) (hβ : 3 ≤ β) (hc : 0 < c) (hP : 0 ≤ P) :
    P ^ 2 * bigB Cp β c P ≤
      Cp * (3200 / c ^ 2) * 14 ^ 14 * β * Real.exp (-(c / 40 * P / (1 + Real.log β ^ 2))) := by
  have hl : 0 < Real.log β := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log β ^ 2 := by positivity
  unfold bigB
  have h1 := sq_exp_le hc hl2 hP
  have h2 := exp_mono_ratio hc.le hP (by positivity : 0 < 40 * Real.log β ^ 2)
    (by linarith : 40 * Real.log β ^ 2 ≤ 40 * (1 + Real.log β ^ 2))
  have h3 : β ^ (-c) * Real.log β ^ 14 ≤ 14 ^ 14 * β :=
    (mul_le_of_le_one_left (by positivity) (rpow_neg_le_one (by linarith) hc.le)).trans
      (log_pow14_le (by linarith))
  have e1 : c * P / (40 * (1 + Real.log β ^ 2)) = c / 40 * P / (1 + Real.log β ^ 2) := by
    field_simp
  rw [e1] at h2
  have hB0 : 0 ≤ Cp * β ^ (-c) * Real.log β ^ 10 := by positivity
  calc P ^ 2 * (Cp * β ^ (-c) * Real.log β ^ 10 * Real.exp (-(c * P / (20 * Real.log β ^ 2))))
      = Cp * β ^ (-c) * Real.log β ^ 10 * (P ^ 2 * Real.exp (-(c * P / (20 * Real.log β ^ 2)))) := by ring
    _ ≤ Cp * β ^ (-c) * Real.log β ^ 10 *
          (3200 * (Real.log β ^ 2) ^ 2 / c ^ 2 * Real.exp (-(c * P / (40 * Real.log β ^ 2)))) :=
        mul_le_mul_of_nonneg_left h1 hB0
    _ = Cp * (3200 / c ^ 2) * (β ^ (-c) * Real.log β ^ 14) *
          Real.exp (-(c * P / (40 * Real.log β ^ 2))) := by ring
    _ ≤ Cp * (3200 / c ^ 2) * (14 ^ 14 * β) * Real.exp (-(c / 40 * P / (1 + Real.log β ^ 2))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 (Real.exp_pos _).le
          (by positivity)
    _ = _ := by ring

end YMFlow.M2.Proofs.TorusMoment
