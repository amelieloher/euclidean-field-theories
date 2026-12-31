module

public import YMFlow.M2.Proofs.FormalTorus.FZ.Lin2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Laws
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M2.Statements.Heat
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Paper.Defs.S8Heat
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Lib.Torus.Torus10
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import YMFlow.Lib.LatticeSym.LatticeSym04
import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Taylor.Taylor35
import YMFlow.Lib.Torus.Torus14
import YMFlow.Lib.Ward.Ward01

/-!
# x.formaltorus, helper: the seeds `Y_{j,d}` of the levels `m'` are bounded uniformly in `m'` and the chart

The lemmas up to `seeds_bound` are copied from the M2 proof of l.flowseries (`FlowSeries/Cover`, `Norm`, `Setup`, `Two`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.FormalTorus.SB

open YMFlow YMFlow.M2 FZ

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The seeds of one weight `j` are bounded in every degree. -/
theorem seeds_bound {r : ℝ} {j : ℕ} (hj : 1 ≤ j) (Cs : ℕ → ℝ)
    (hCs : ∀ d, ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l),
      M2.kernANorm (posZ K.b) r (seedZ K H q G j d) ≤
        ENNReal.ofReal (Cs d) + (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * (G ((j + 2 - d) / 2) d).wnorm r)
    {B : ℝ} (hB0 : 0 ≤ B) (H : HaarChart N) (G : ℕ → (l : ℕ) → Form N l)
    (hG : ∀ h l, l ≤ j + 2 → (G h l).wnorm r ≤ ENNReal.ofReal B) (d : ℕ) :
    M2.kernANorm (posZ K.b) r (seedZ K H q G j d) ≤
      ENNReal.ofReal (∑ d ∈ Finset.range (j + 3), (|Cs d| + (Fintype.card (LieIdx N) : ℝ) ^ d * B)) := by
  by_cases hd : d ≤ j + 2
  · refine (hCs d H q G).trans ?_
    have h1 : ENNReal.ofReal (Cs d) + (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * (G ((j + 2 - d) / 2) d).wnorm r ≤
        ENNReal.ofReal (|Cs d| + (Fintype.card (LieIdx N) : ℝ) ^ d * B) := by
      rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _))
        (by gcongr; exact hG _ d hd)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Finset.single_le_sum (f := fun d => |Cs d| + (Fintype.card (LieIdx N) : ℝ) ^ d * B)
      (fun d _ => by positivity) (Finset.mem_range.2 (by omega))
  · have h0 : seedZ K H q G j d = 0 := (Lib.Gaussian.partDeg K H q G).1 j hj d (Or.inl (by omega))
    rw [h0, Lib.Resolvent.kernANorm_zero]
    exact zero_le

/-- The seeds of the weight `j ≥ 1` of all the levels are bounded at every rate `ν ≤ c/2`. -/
theorem level_bound {n : ℕ} (Fd : PertFlow K n) {ν : ℝ} (hν : ν ≤ Fd.c / 2) {j : ℕ} (hj : 1 ≤ j) :
    ∃ B : ℝ, ∀ (H : HaarChart N) (m' d : ℕ),
      kernANorm (posZ K.b) ν (seedZ K H n (actionForms (Fd.W m')) j d) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB0, hB⟩ := Lib.OneStep.forms_bound (q := n) (Cj := Fd.Cj) (Lib.Taylor.SB.derivNorm N) (Lib.Misc.flow_c_pos Fd) j
  choose Cs hCs using fun d => Lib.Torus.partNorm K ν j d hj
  exact ⟨_, fun H m' d => seeds_bound (K := K) hj Cs (fun d => hCs d) hB0 H (actionForms (Fd.W m'))
    (fun h l hl => (Lib.OneStep.wnorm_mono_Actions _ hν).trans (hB (Fd.W m') h l hl)) d⟩

theorem ybound_mono {b : ℕ} {ν : ℝ} {Ψ : Lib.Majorant.EF (FineZ b) (Link ℤ) N} {Y Y' : ℝ≥0∞} (h : Lib.Majorant.YBound (posZ b) ν Ψ Y)
    (hY : Y ≤ Y') : Lib.Majorant.YBound (posZ b) ν Ψ Y' := fun e y α => (h e y α).trans hY

theorem seed_degLE {n : ℕ} (H : HaarChart N) (G : ℕ → (l : ℕ) → Form N l) (i d : ℕ) (hd : i + 3 < d) :
    seedZ K H n G (i + 1) d = 0 := Lib.Ward.seed_deg (Lib.Gaussian.partDeg K H n G).1 i d hd

/-- The degree and the bound of the derivatives of the seeds up to the weight `J`, uniform in the level. -/
theorem seed_ybound {n : ℕ} (Fd : PertFlow K n) (J : ℕ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ Fd.c / 2) :
    ∃ YB : ℝ≥0∞, YB ≠ ⊤ ∧ ∀ (H : HaarChart N) (m' i : ℕ), i + 1 ≤ J →
      Lib.Majorant.EF.DegLE (fun d s => ‖seedZ K H n (actionForms (Fd.W m')) (i + 1) d s‖ₑ) (i + 3) ∧
        Lib.Majorant.YBound (posZ K.b) ν (fun d s => ‖seedZ K H n (actionForms (Fd.W m')) (i + 1) d s‖ₑ) YB := by
  choose B hB using fun i : ℕ => level_bound Fd hν (j := i + 1) (by omega)
  refine ⟨∑ i ∈ Finset.range J, ((i + 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B i),
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top,
    fun H m' i hi => ⟨fun d hd => ?_, ?_⟩⟩
  · funext s
    simp [seed_degLE H (actionForms (Fd.W m')) i d hd]
  · refine ybound_mono (Lib.Majorant.ybound K.b hν0 _ i (fun d hd => seed_degLE H (actionForms (Fd.W m')) i d hd)
      fun d => hB i H m' d) ?_
    exact Finset.single_le_sum (f := fun i : ℕ => ((i + 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B i))
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))

end YMFlow.M2.Proofs.FormalTorus.SB
