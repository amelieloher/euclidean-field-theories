module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor25

/-!
# YMFlow.Lib.OneStep.OneStep08

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.WW`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ}

theorem rhoZ_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (Z : ι → Lie N × Lie N) (M : YMFlow.Lib.SUChart.Mat N) :
    YMFlow.Lib.Taylor.rhoZ (∑ b ∈ s, a b • Z b) M = ∑ b ∈ s, a b • YMFlow.Lib.Taylor.rhoZ (Z b) M := by
  simp only [YMFlow.Lib.Taylor.rhoZ_apply, Prod.fst_sum, Prod.snd_sum, YMFlow.Lib.SUChart.mat_sum, Prod.smul_fst, Prod.smul_snd, YMFlow.Lib.SUChart.mat_smul, ← Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [smul_add]

theorem ww_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (Z : ι → Lie N × Lie N) (A : Lie N) :
    YMFlow.Lib.Taylor.ww (∑ b ∈ s, a b • Z b) A = ∑ b ∈ s, a b • YMFlow.Lib.Taylor.ww (Z b) A := by
  unfold YMFlow.Lib.Taylor.ww
  rw [rhoZ_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, map_smul]

end YMFlow.Lib.OneStep
