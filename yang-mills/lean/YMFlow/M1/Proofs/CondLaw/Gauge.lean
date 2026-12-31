module

public import YMFlow.M1.Proofs.CondLaw.PartA
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc09

/-!
# CondLaw, helper: gauge covariance of `Ξ` (Statement 6.7(b)) and of `P̃_V` (Statement 6.7(c))
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.CondLaw

open MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem rho_gauge (L : ℕ+) (g : Gauge (Torus L) N) (V q : Field (Torus L) (SU N)) (e : Link (Torus L)) :
    rho (gaugeAct g V e * (gaugeAct g q e)⁻¹) = rho (V e * (q e)⁻¹) := by
  have : gaugeAct g V e * (gaugeAct g q e)⁻¹ = g e.1 * (V e * (q e)⁻¹) * (g e.1)⁻¹ := by
    simp only [gaugeAct]
    group
  rw [this, Lib.Haar.rho_conj]

theorem sum_rho_gauge (L : ℕ+) (g : Gauge (Torus L) N) (V q : Field (Torus L) (SU N)) :
    ∑ e, rho (gaugeAct g V e * (gaugeAct g q e)⁻¹) = ∑ e, rho (V e * (q e)⁻¹) :=
  Finset.sum_congr rfl fun e _ => rho_gauge L g V q e

theorem continuous_phiW (L : ℕ+) (β : ℝ) (V : Field (Torus L) (SU N)) :
    Continuous fun q : Field (Torus L) (SU N) =>
      Real.exp (-(β * ∑ e, rho (V e * (q e)⁻¹))) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ =>
    (continuous_rho N).comp (continuous_const.mul (continuous_apply e).inv))).neg

theorem measurable_Qomega (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) :
    Measurable fun ω => K.Q (F.side_succ hm1) U ω :=
  (K.Q_meas (F.side_succ hm1)).comp (measurable_const.prodMk measurable_id)

theorem partB : _root_.YMFlow.CondLaw.PartB N ε K := by
  intro F m hm1 g' U V
  unfold Flow.Xi
  set g : Gauge (Torus (F.side (m + 1))) N := fun y => g' (coarsePt (F.side_succ hm1) y) with hg
  have hQg := K.Q_gauge (F.side_succ hm1) g' U
  have hΦ := continuous_phiW (F.side (m + 1)) (F.βs m) (gaugeAct g V)
  have hmg : Measurable fun ω => gaugeAct g (K.Q (F.side_succ hm1) U ω) :=
    (Lib.Misc.continuous_gaugeAct g).measurable.comp (measurable_Qomega F m hm1 U)
  calc ∫ ω, Real.exp (-(F.βs m * ∑ e, rho (gaugeAct g V e *
          (K.Q (F.side_succ hm1) (gaugeAct g' U) ω e)⁻¹))) ∂(omegaLaw (F.side (m + 1)))
      = ∫ q, Real.exp (-(F.βs m * ∑ e, rho (gaugeAct g V e * (q e)⁻¹)))
          ∂((omegaLaw (F.side (m + 1))).map (fun ω => K.Q (F.side_succ hm1) (gaugeAct g' U) ω)) :=
        (integral_map (measurable_Qomega F m hm1 _).aemeasurable hΦ.aestronglyMeasurable).symm
    _ = ∫ q, Real.exp (-(F.βs m * ∑ e, rho (gaugeAct g V e * (q e)⁻¹)))
          ∂((omegaLaw (F.side (m + 1))).map (fun ω => gaugeAct g (K.Q (F.side_succ hm1) U ω))) := by
        rw [hQg]
    _ = ∫ ω, Real.exp (-(F.βs m * ∑ e, rho (gaugeAct g V e *
          (gaugeAct g (K.Q (F.side_succ hm1) U ω) e)⁻¹))) ∂(omegaLaw (F.side (m + 1))) :=
        integral_map hmg.aemeasurable hΦ.aestronglyMeasurable
    _ = _ := by simp_rw [sum_rho_gauge]

end YMFlow.M1.CondLaw
