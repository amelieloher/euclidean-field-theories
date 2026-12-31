module

public import YMFlow.M1.Proofs.Pointwise.HCurve3
public import YMFlow.M1.Proofs.Pointwise.LogCurve
public import YMFlow.M1.Proofs.Pointwise.HLog
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart06

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {R : Type} [DecidableEq R] [Fintype (Link R)] {α : Type} [MeasurableSpace α]

/-- The index type of the chart along all links. -/
abbrev LI (R : Type) [Fintype (Link R)] := ↥(Finset.univ : Finset (Link R))

/-- `U_e W_e(x)` along all links, as an element of `SU(N)`. -/
def Wu (W : α → Link R → SU N) (U : Field R (SU N)) : α → LI R → SU N :=
  fun x e => U e.1 * W x e.1

omit [DecidableEq R] in
theorem Gabs_expMul (P : Measure α) (γ : ℝ) (W : α → Link R → SU N) (B : Field R (Lie N))
    (U : Field R (SU N)) :
    Lib.Haar.Gabs P γ W (expMul B U) = Phi P γ (matOf (Wu W U)) (fun e : LI R => B e.1) := by
  unfold Lib.Haar.Gabs Phi
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [gH, matOf, Wu]
  congr 3
  rw [← Finset.sum_coe_sort Finset.univ]
  refine Finset.sum_congr rfl fun e _ => ?_
  show rho (expSU (B e.1) * U e.1 * W x e.1) = _
  rw [mul_assoc, Lib.SUChart.rho_expSU_mul]

omit [DecidableEq R] in
theorem aesm_matOf_Wu (P : Measure α) {W : α → Link R → SU N}
    (hW : AEStronglyMeasurable (fun x e => ((W x e : SU N) : Lib.SUChart.Mat N)) P) (U : Field R (SU N)) :
    AEStronglyMeasurable (matOf (Wu W U)) P := by
  have hc : Continuous fun m : Link R → Lib.SUChart.Mat N => fun e : LI R => ((U e.1 : SU N) : Lib.SUChart.Mat N) * m e.1 :=
    continuous_pi fun e => continuous_const.mul (continuous_apply e.1)
  exact hc.comp_aestronglyMeasurable hW

omit [DecidableEq R] in
theorem energy_eq_log {H : Field R (SU N) → ℝ} {K : ℝ} (hK : 0 < K) (P : Measure α)
    [IsProbabilityMeasure P] {γ : ℝ} {W : α → Link R → SU N}
    (hW : AEStronglyMeasurable (fun x e => ((W x e : SU N) : Lib.SUChart.Mat N)) P)
    (hH : ∀ V, Real.exp (-H V) = K * Lib.Haar.Gabs P γ W V) (B : Field R (Lie N)) (U : Field R (SU N)) :
    H (expMul B U) = -Real.log K - Real.log (Phi P γ (matOf (Wu W U)) (fun e : LI R => B e.1)) := by
  have hpos := Phi_pos P γ (aesm_matOf_Wu P hW U) (isSU_matOf (Wu W U)) (fun e : LI R => B e.1)
  have h1 := hH (expMul B U)
  rw [Gabs_expMul] at h1
  have h2 : -H (expMul B U) = Real.log K + Real.log (Phi P γ (matOf (Wu W U)) (fun e : LI R => B e.1)) := by
    rw [← Real.log_mul hK.ne' hpos.ne', ← h1, Real.log_exp]
  linarith

theorem chart_eq {H : Field R (SU N) → ℝ} {K : ℝ} (hK : 0 < K) (P : Measure α)
    [IsProbabilityMeasure P] {γ : ℝ} {W : α → Link R → SU N}
    (hW : AEStronglyMeasurable (fun x e => ((W x e : SU N) : Lib.SUChart.Mat N)) P)
    (hH : ∀ V, Real.exp (-H V) = K * Lib.Haar.Gabs P γ W V) (U : Field R (SU N)) :
    chart H Finset.univ U = fun a => -Real.log K - Real.log (Phi P γ (matOf (Wu W U)) a) := by
  funext a
  unfold chart
  rw [energy_eq_log hK P hW hH]
  congr 3
  funext e
  exact dif_pos (Finset.mem_univ _)

/-- `H` is smooth in the chart. -/
theorem H_isCk {H : Field R (SU N) → ℝ} {K : ℝ} (hK : 0 < K) (P : Measure α)
    [IsProbabilityMeasure P] {γ : ℝ} {W : α → Link R → SU N}
    (hW : AEStronglyMeasurable (fun x e => ((W x e : SU N) : Lib.SUChart.Mat N)) P)
    (hH : ∀ V, Real.exp (-H V) = K * Lib.Haar.Gabs P γ W V) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) H Finset.univ := by
  intro U
  rw [chart_eq hK P hW hH U]
  have hM := aesm_matOf_Wu P hW U
  have hS := isSU_matOf (Wu W U)
  refine contDiffAt_infty.2 fun n => ?_
  have h0 : (0 : LI R → Lie N) ∈ Metric.ball (0 : LI R → Lie N) 1 := Metric.mem_ball_self one_pos
  have h1 : ContDiffAt ℝ n (Phi P γ (matOf (Wu W U))) 0 :=
    ((Phi_smooth P γ hM hS n).1.contDiffAt (Metric.isOpen_ball.mem_nhds h0))
  exact contDiffAt_const.sub (h1.log (Phi_pos P γ hM hS 0).ne')

end YMFlow.M1.Pointwise
