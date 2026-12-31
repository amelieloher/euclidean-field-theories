module

public import SigmaModel.Statements.Bg.Gauss.JetNorm
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The normalized chart transition `SpinJetChartChange` used at L1826–1869.
-/

public section

open Filter

namespace SigmaModel.Bg

theorem SpinJetChartChange.proof : SpinJetChartChange.Stmt := by
  intro ι _ n p q w w' v₀ hw hp T
  constructor
  · refine contDiffAt_pi.2 fun i => ?_
    have hz : ContDiffAt ℝ ⊤ (fun v : ι → Amb n => (q i : Amb n) + w i • v i) v₀ :=
      contDiffAt_const.add ((contDiff_apply ℝ (Amb n) i).contDiffAt.const_smul (w i))
    exact (((contDiffAt_const.inner ℝ hz).inv (hp i).ne').smul hz
      |>.sub contDiffAt_const).const_smul _
  · have hev : ∀ᶠ v in nhds v₀, ∀ i, 0 < inner ℝ (p i : Amb n) ((q i : Amb n) + w i • v i) := by
      refine eventually_all.2 fun i => ?_
      have hc : Continuous (fun v : ι → Amb n =>
          inner ℝ (p i : Amb n) ((q i : Amb n) + w i • v i)) := by
        fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (hp i))
    filter_upwards [hev] with v hv
    funext i
    simp only [moveSpins, T, smul_smul, mul_inv_cancel₀ (hw i).ne', one_smul,
      add_sub_cancel, normalizeVector, norm_smul]
    have h := hv i
    rw [Real.norm_of_nonneg (inv_nonneg.2 h.le), mul_inv, inv_inv]
    congr 1
    field_simp

end SigmaModel.Bg
