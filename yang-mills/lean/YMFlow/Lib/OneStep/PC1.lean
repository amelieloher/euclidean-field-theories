module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.Defs.Admissible
public import YMFlow.Defs.Construction
public import YMFlow.Defs.Field
public import YMFlow.Defs.Flow
public import YMFlow.Defs.Group
public import YMFlow.Defs.Lattice
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.Torus
public import YMFlow.M2.Statements.OneStep

/-!
# The fields A(U,V) and B(V) of the one-step event setting: A vanishes on the tree, |B| ≤ (log β)^D

Collected from the proofs named
in each part below, text unchanged except for the names of the declarations it uses.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

/-! From `YMFlow.M2.Proofs.HSEquation.Support`. -/

section HSEquationSupport

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem Bfld_le (S : EventSetting F m hm1 c₁ χ₀ D) (hL : 0 ≤ Real.log (F.βs m)) (V)
    (f : Link (Torus (F.side (m + 1)))) : ‖S.Bfld V f‖ ≤ Real.log (F.βs m) ^ D := by
  classical
  unfold EventSetting.Bfld
  split_ifs with h
  · have hs : 0 < S.s := Real.rpow_pos_of_pos (by linarith [(F.adm m hm1.prev).three_le]) _
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    have := (S.event V h.1 f h.2).2
    rw [inv_mul_le_iff₀ hs]
    exact this
  · rw [norm_zero]
    exact Real.rpow_nonneg hL _

end HSEquationSupport

/-! From `YMFlow.M2.Proofs.HSEquation.TreeGauge`. -/

section HSEquationTreeGauge

open YMFlow

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- **The tree gauge makes `U` one on the tree.** -/
theorem gaugeAct_gPrime_tree (S : EventSetting F m hm1 c₁ χ₀ D) (U : Field (Torus (F.side m)) (SU N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) (e : Link (Torus (F.side m))) (he : inTreeT K.b e) :
    gaugeAct (S.gPrime U V) U e = 1 := by
  obtain ⟨x, i⟩ := e
  have := YMFlow.Lib.Taylor.ptree_step (Lc := F.side (m + 1)) (F.side_succ hm1) U x i he
  have hx := ((YMFlow.Lib.Taylor.inTreeT_iff x i).1 he).1
  simp only [YMFlow.Lib.Taylor.ptree] at this
  simp only [gaugeAct, EventSetting.gPrime, Link.tgt]
  rw [this, YMFlow.Lib.Taylor.cellBase_add_unit (F.side_succ hm1) x i hx]
  group

/-- **`A(U,V)` vanishes on the tree.** -/
theorem Afld_tree (hN : 0 < N) (hc : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e : Link (Torus (F.side m))) (he : inTreeT K.b e) : S.Afld U V e = 0 := by
  have h1 : absSU (1 : SU N) < c₁ := by rw [YMFlow.Lib.SUChart.absSU_one' hN]; exact hc.1
  simp [EventSetting.Afld, gaugeAct_gPrime_tree S U V e he, h1, YMFlow.Lib.SUChart.logSU_one_of hc]

end HSEquationTreeGauge

end YMFlow.Lib.OneStep
