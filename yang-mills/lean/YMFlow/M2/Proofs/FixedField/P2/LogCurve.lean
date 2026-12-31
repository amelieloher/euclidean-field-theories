module

public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor29
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# l.fixedfield (i), helper: `d/ds log(e^{-sa} e^{sb}) = b - a` at `s = 0`

Near `1`, `log = skew ∘ lmat` (`Lib.Taylor.logSU_eq_lg_near`) with `D lmat(1) = id` (`Lib.Taylor.fderiv_log_one`).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.Frobenius
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow

variable {N : ℕ}

/-- The curve `B(s)_e = log(e^{-sφ(x)} e^{sφ(x+e_i)})`. -/
def gcurve {R : Type} [CommRing R] (φ : Pt R → Lie N) (s : ℝ) : Field R (Lie N) := fun e =>
  logSU (expSU ((-s) • φ e.1) * expSU (s • φ e.tgt))

/-- **`d/ds log(e^{-sa} e^{sb}) = b - a` at `s = 0`**, along the curve `gcurve`: its derivative is `∇φ`. -/
theorem hasDerivAt_gcurve {R : Type} [CommRing R] (φ : Pt R → Lie N) (e : Link R) :
    HasDerivAt (fun s => gcurve φ s e) (grad φ e) 0 := by
  set a := φ e.1
  set b := φ e.tgt
  show HasDerivAt (fun s : ℝ => logSU (expSU ((-s) • a) * expSU (s • b))) (b - a) 0
  set M : ℝ → YMFlow.Lib.SUChart.Mat N := fun s =>
    NormedSpace.exp (s • -a.mat) * NormedSpace.exp (s • b.mat) with hMdef
  have hM : HasDerivAt M (-a.mat + b.mat) 0 := by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-a.mat) (0 : ℝ)).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) b.mat (0 : ℝ))
    exact h.congr_deriv (by simp [NormedSpace.exp_zero])
  have hM0 : M 0 = 1 := by simp [hMdef, NormedSpace.exp_zero]
  have hcoe : ∀ s : ℝ, ((expSU ((-s) • a) * expSU (s • b) : SU N) : YMFlow.Lib.SUChart.Mat N) = M s :=
    fun s => by
      show NormedSpace.exp ((-s) • a.mat) * NormedSpace.exp (s • b.mat) = _
      simp only [hMdef, neg_smul, smul_neg]
  have hΛ : fderiv ℝ (YMFlow.Lib.SUChart.lmat N) 1 = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext (YMFlow.Lib.Taylor.fderiv_log_one YMFlow.Lib.SUChart.contDiffAt_lmat
      YMFlow.Lib.SUChart.eventually_lmat_exp)
  have hL : HasFDerivAt (YMFlow.Lib.SUChart.lmat N) (ContinuousLinearMap.id ℝ _) (M 0) := by
    rw [hM0, ← hΛ]
    exact (YMFlow.Lib.SUChart.contDiffAt_lmat.differentiableAt (by simp)).hasFDerivAt
  have h := (YMFlow.Lib.SUChart.skewL N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hL.comp_hasDerivAt (0 : ℝ) hM)
  have hv : YMFlow.Lib.SUChart.skewL N ((ContinuousLinearMap.id ℝ _) (-a.mat + b.mat)) = b - a := by
    rw [ContinuousLinearMap.id_apply, ← YMFlow.Lib.SUChart.skewL_matL (b - a)]
    congr 1
    show -a.mat + b.mat = (b - a).mat
    rw [YMFlow.Lib.SUChart.lie_mat_sub]
    abel
  refine (h.congr_deriv hv).congr_of_eventuallyEq ?_
  have hcont : Tendsto M (𝓝 0) (𝓝 1) := hM0 ▸ hM.continuousAt.tendsto
  filter_upwards [hcont.eventually YMFlow.Lib.Taylor.logSU_eq_lg_near] with s hs
  exact hs _ (hcoe s)

end YMFlow.M2.Proofs.FixedField.P2
