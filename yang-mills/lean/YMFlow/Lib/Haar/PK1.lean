module

public import YMFlow.Lib.Taylor.Taylor18

/-!
# YMFlow.Lib.Haar.PK1

Library subject `Haar`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M456.Proofs.CubeProblem.Smooth`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open MeasureTheory
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- `Re tr` as a continuous real-linear map on the matrices. -/
def reTr (N : ℕ) : YMFlow.Lib.SUChart.Mat N →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℝ ℂ))

/-- `U ↦ ρ(U(p))` is smooth, for every plaquette `p` of a torus. -/
theorem isSmooth_rho_hol {L : ℕ+} (p : Plaq (Torus L)) :
    HS.IsSmooth (fun U : Field (Torus L) (SU N) => YMFlow.rho (hol U p)) := by
  intro U
  set M := fun a : Link (Torus L) → Lie N => YMFlow.Lib.SUChart.cf (HS.expMul a U) with hMdef
  have hM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M := YMFlow.Lib.Haar.contDiff_cf_expMul U
  have hc : ∀ e : Link (Torus L), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => M a e) :=
    fun e => (contDiff_apply ℝ (YMFlow.Lib.SUChart.Mat N) e).comp hM
  have e : (fun a : Link (Torus L) → Lie N => YMFlow.rho (hol (HS.expMul a U) p)) = fun a =>
      1 - reTr N (M a (p.1, p.2.1.1) * M a (p.1 + unit p.2.1.1, p.2.1.2) *
        star (M a (p.1 + unit p.2.1.2, p.2.1.1)) * star (M a (p.1, p.2.1.2))) / N := by
    funext a
    simp only [YMFlow.rho, hol, reTr, hMdef, YMFlow.Lib.SUChart.cf, Submonoid.coe_mul,
      YMFlow.Lib.SUChart.coe_inv_SU, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, Complex.reCLM_apply]
  have hs : ∀ e : Link (Torus L), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => star (M a e)) :=
    fun e => ((starL' ℝ : YMFlow.Lib.SUChart.Mat N ≃L[ℝ] YMFlow.Lib.SUChart.Mat N) :
      YMFlow.Lib.SUChart.Mat N →L[ℝ] YMFlow.Lib.SUChart.Mat N).contDiff.comp (hc e)
  rw [e]
  refine ContDiff.contDiffAt ?_
  refine contDiff_const.sub (ContDiff.div_const ?_ _)
  exact (reTr N).contDiff.comp ((((hc _).mul (hc _)).mul (hs _)).mul (hs _))

/-- `F = ρ(U(p))` is smooth (13:117). -/
theorem isSmooth_plaqRho (L : ℕ+) : HS.IsSmooth (plaqRho : Field (Torus L) (SU N) → ℝ) :=
  isSmooth_rho_hol (plaq0 L)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε}

/-- The energy `H_m` of the law `μ_m` is smooth, at every level. -/
theorem isSmooth_energyAt (F : Flow K) : ∀ (m : ℕ) (hm : F.Def m), HS.IsSmooth (F.energyAt m hm)
  | 0, _ => by
      show HS.IsSmooth (wilsonEnergy _ (F.βs 0))
      unfold wilsonEnergy wilsonAction
      exact YMFlow.Lib.Haar.isSmooth_add
        (YMFlow.Lib.Haar.isSmooth_mul (YMFlow.Lib.Haar.isSmooth_const _)
          (YMFlow.Lib.Haar.isSmooth_sum _ fun p _ => isSmooth_rho_hol p))
        (YMFlow.Lib.Haar.isSmooth_const _)
  | m + 1, hm => by
      haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law F m hm.prev
      exact fun V => ((YMFlow.Lib.Taylor.regFam_energy F m hm).smooth () V).contDiffAt

/-- `μ_m = e^{-H_m}` times the product of the Haar measures. -/
theorem law_eq (F : Flow K) (m : ℕ) (hm : F.Def m) :
    F.law m hm = (HS.haar (Link (Torus (F.side m))) N).withDensity
      (fun U => ENNReal.ofReal (Real.exp (-F.energyAt m hm U))) :=
  (YMFlow.Lib.Misc.isEnergy_energyAt F m hm).2

end YMFlow.Lib.Haar
