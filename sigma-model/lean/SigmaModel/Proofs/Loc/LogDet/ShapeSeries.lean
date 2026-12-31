module

public import SigmaModel.Statements.Loc.Determinant
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.ModularForms.DedekindEta

/-! `LocShapeSeries.Stmt` (L3115-L3119, L3147, L3216).
The shape series is the real logarithm of the positive Euler product on the real unit interval. -/

public section

open Set

namespace SigmaModel

private noncomputable def shapeRatio (r : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * r)

private theorem shapeRatio_lt_one {r : ℝ} (hr : 0 < r) : shapeRatio r < 1 := by
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

private theorem shapeTerm_eq (r : ℝ) (k : ℕ) :
    locShapeTerm r k = Real.log (1 - shapeRatio r ^ (k + 1)) := by
  rw [locShapeTerm, shapeRatio, ← Real.exp_nat_mul]
  push_cast
  rw [show -2 * Real.pi * ((k : ℝ) + 1) * r =
    ((k : ℝ) + 1) * (-2 * Real.pi * r) by ring]

private theorem shapeSummable {r : ℝ} (hr : 0 < r) : Summable (locShapeTerm r) := by
  have hq : 0 ≤ shapeRatio r := (Real.exp_pos _).le
  have hs := summable_geometric_of_lt_one hq (shapeRatio_lt_one hr)
  have hp : Summable (fun k : ℕ => -(shapeRatio r ^ (k + 1))) :=
    (((summable_nat_add_iff 1).2 hs).neg)
  apply (Real.summable_log_one_add_of_summable hp).congr
  intro k
  rw [shapeTerm_eq, sub_eq_add_neg]

private noncomputable def shapeProduct (q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - q ^ (k + 1))

private theorem shapeProduct_eq {r : ℝ} (hr : 0 < r) :
    shapeProduct (shapeRatio r) = (Real.exp (∑' k, locShapeTerm r k) : ℝ) := by
  have hs := shapeSummable hr
  have hpos (k : ℕ) : 0 < 1 - shapeRatio r ^ (k + 1) := by
    exact sub_pos.mpr (pow_lt_one₀ (Real.exp_pos _).le (shapeRatio_lt_one hr) (by omega))
  have hsum : HasSum (fun k => Real.log (1 - shapeRatio r ^ (k + 1)))
      (∑' k, locShapeTerm r k) := by
    rw [show (fun k => Real.log (1 - shapeRatio r ^ (k + 1))) = locShapeTerm r
      from funext fun k => (shapeTerm_eq r k).symm]
    exact hs.hasSum
  have hp := (Real.hasProd_of_hasSum_log hpos hsum).map Complex.ofRealHom
    Complex.continuous_ofReal
  simpa only [shapeProduct, Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow] using hp.tprod_eq

private theorem shapeSeries_smooth :
    ContDiffOn ℝ 2 (fun r => ∑' k, locShapeTerm r k) (Ioi 0) := by
  rw [isOpen_Ioi.contDiffOn_iff]
  intro r hr
  have hq : (shapeRatio r : ℂ) ∈ Metric.ball 0 1 := by
    simpa [Metric.mem_ball, Complex.norm_real,
      abs_of_pos (show 0 < shapeRatio r from Real.exp_pos _)] using shapeRatio_lt_one hr
  have hc : ContDiffAt ℂ 2 shapeProduct (shapeRatio r) :=
    (ModularForm.differentiableOn_tprod_one_sub_pow.analyticOnNhd Metric.isOpen_ball
      _ hq).contDiffAt
  have hreal : ContDiffAt ℝ 2 shapeProduct (shapeRatio r) := hc.restrict_scalars ℝ
  have hinput : ContDiffAt ℝ 2 (fun s => (shapeRatio s : ℂ)) r := by
    have hs : ContDiff ℝ 2 shapeRatio := by unfold shapeRatio; fun_prop
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp r hs.contDiffAt
  have hinner := hreal.comp r hinput
  have hcomp : ContDiffAt ℝ 2 (fun s => (shapeProduct (shapeRatio s)).re) r := by
    have hre : ContDiff ℝ 2 Complex.reCLM := Complex.reCLM.contDiff
    exact hre.contDiffAt.comp r hinner
  have hlog := hcomp.log (by rw [shapeProduct_eq hr, Complex.ofReal_re]; positivity)
  apply hlog.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
  rw [shapeProduct_eq hs, Complex.ofReal_re, Real.log_exp]

theorem LocShapeSeries.proof : LocShapeSeries.Stmt := by
  refine ⟨fun _ hr => shapeSummable hr, ?_⟩
  unfold locRectShape
  exact (show ContDiff ℝ 2 (fun r : ℝ => -Real.pi * r / 3) by fun_prop).contDiffOn.add
    (contDiffOn_const.mul shapeSeries_smooth)

end SigmaModel
