module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Subordination
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The kernel of `-A` as an integral of resolvents

`kineticResolvent` proves `KineticResolvent.Stmt` (`paper/phi44eps.tex`, lines 1066–1071): the resolvent is the Laplace transform of the heat kernel (`resolvent_eq_integral`), and with
`∫ s^β e^{-ts} ds = Γ(1+β) t^{-1-β}`, `β = α/2`, Tonelli's theorem turns the subordination formula off the diagonal into the integral over `s`. The constant is
`c_α/Γ(1+β) = 1/(Γ(β)Γ(1-β)) = sin(πβ)/π`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace KernelRP

/-- `(-Δ+s)⁻¹ = ∫₀^∞ e^{-ts} e^{tΔ} dt`, for the kernels on `ℤ³`. -/
private theorem resolvent_eq_integral {s : ℝ} (hs : 0 < s) (x : Site) :
    laplaceKernel (fun u => (u + s)⁻¹) x = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * heatKernel t x := by
  have hfin : IsFiniteMeasure ((volume : Measure Space).restrict brillouinZone) :=
    isFiniteMeasure_restrict.mpr Fourier.isCompact_brillouinZone.measure_lt_top.ne
  have hω : Measurable lapSymbol := Fourier.continuous_lapSymbol.measurable
  have hx : Measurable fun p : Space => momentumDot p x := (Fourier.continuous_momentumDot x).measurable
  have hpos : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod ((volume : Measure Space).restrict brillouinZone)), 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hj : Integrable (fun z : ℝ × Space => Real.exp (-s * z.1) * (Real.exp (-z.1 * lapSymbol z.2) * Real.cos (momentumDot z.2 x)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict brillouinZone)) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_prod
      (integrable_const (1 : ℝ) (μ := (volume : Measure Space).restrict brillouinZone))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (hpos.mono fun z hz => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (Fourier.lapSymbol_nonneg z.2)
  have hswap := integral_integral_swap
    (f := fun (t : ℝ) (p : Space) => Real.exp (-s * t) * (Real.exp (-t * lapSymbol p) * Real.cos (momentumDot p x))) hj
  have htime (p : Space) : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (Real.exp (-t * lapSymbol p) * Real.cos (momentumDot p x)) =
      (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p x) := by
    have hp : -(lapSymbol p + s) < 0 := by linarith [Fourier.lapSymbol_nonneg p]
    have h := integral_exp_mul_Ioi hp 0
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at h
    rw [← h, ← integral_mul_const]
    congr 1
    funext t
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [htime, integral_const_mul] at hswap
  rw [laplaceKernel, ← hswap, ← integral_const_mul]
  congr 1
  funext t
  rw [heatKernel, laplaceKernel]
  ring

/-- `∫₀^∞ s^β e^{-ts} ds = Γ(1+β) t^{-1-β}`. -/
private theorem integral_power_exp {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), s ^ β * Real.exp (-s * t) = Real.Gamma (1 + β) * t ^ (-1 - β) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 + β) (by linarith) ht
  rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, add_sub_cancel_left, neg_add', mul_comm] at h
  rw [← h]
  congr 1
  funext s
  rw [neg_mul, mul_comm t s]

private theorem integrableOn_power_exp {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => s ^ β * Real.exp (-s * t)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β) (by linarith) one_pos ht).congr (.of_forall fun s => ?_)
  dsimp only
  rw [Real.rpow_one, neg_mul, neg_mul, mul_comm t s]

/-- The constant: `c_α Γ(1+β)⁻¹ = sin(πβ)/π`. -/
private theorem subordConst_eq {ε : ℝ} (hβ : 0 < alphaExp ε / 2) :
    subordConst ε = Real.sin (Real.pi * (alphaExp ε / 2)) / Real.pi * Real.Gamma (1 + alphaExp ε / 2) := by
  have hG := (Real.Gamma_pos_of_pos hβ).ne'
  have h := congrArg Inv.inv (Real.Gamma_mul_Gamma_one_sub (alphaExp ε / 2))
  rw [inv_div, mul_inv] at h
  rw [subordConst, ← h, add_comm 1, Real.Gamma_add_one hβ.ne', div_eq_mul_inv]
  field_simp

end KernelRP

open KernelRP

/-- **`-A` as an integral of resolvents** (`Phi44Eps.KineticResolvent.Stmt`, lines 1066–1071). -/
theorem kineticResolvent : Phi44Eps.KineticResolvent.Stmt := by
  intro ε hε hε1 x hx
  have hβ : 0 < alphaExp ε / 2 := by rw [alphaExp]; linarith
  have hc := subordConst_eq hβ
  obtain ⟨hsub, hA⟩ := kineticSubordination ε hε hε1 x
  set β := alphaExp ε / 2
  simp only [hx, ite_false, zero_sub, neg_mul] at hsub hA
  replace hsub : IntegrableOn (fun t => heatKernel t x * t ^ (-1 - β)) (Ioi 0) :=
    hsub.neg.congr (.of_forall fun t => neg_neg _)
  rw [integral_neg, mul_neg] at hA
  have hheat (t : ℝ) (ht : 0 ≤ t) : 0 ≤ heatKernel t x := heatKernelEquation.2.2.1 t ht x
  have hpos : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 < t := ae_restrict_mem measurableSet_Ioi
  have hj : Integrable (fun z : ℝ × ℝ => z.2 ^ β * Real.exp (-z.2 * z.1) * heatKernel z.1 x)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable fun t => heatKernel t x := (Kernels.continuous_heatKernel x).measurable
    refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))).mpr
      ⟨hpos.mono fun t ht => (integrableOn_power_exp hβ ht).mul_const (heatKernel t x), ?_⟩
    refine (hsub.const_mul (Real.Gamma (1 + β))).congr (hpos.mono fun t ht => ?_)
    dsimp only
    rw [setIntegral_congr_fun (g := fun s => s ^ β * Real.exp (-s * t) * heatKernel t x) measurableSet_Ioi fun s hs => ?_,
      integral_mul_const, integral_power_exp hβ ht]
    · ring
    · have : 0 ≤ s ^ β := Real.rpow_nonneg (le_of_lt hs) β
      have := hheat t ht.le
      exact Real.norm_of_nonneg (by positivity)
  have hinner (s : ℝ) (hs : 0 < s) : ∫ t in Ioi (0 : ℝ), s ^ β * Real.exp (-s * t) * heatKernel t x =
      s ^ β * laplaceKernel (fun u => (u + s)⁻¹) x := by
    rw [resolvent_eq_integral hs, ← integral_const_mul]
    simp_rw [mul_assoc]
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rw [resolvent_eq_integral hs]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.exp_nonneg _) (hheat t (le_of_lt ht))
  · exact hj.integral_prod_right.congr (hpos.mono fun s hs => hinner s hs)
  · have hswap := integral_integral_swap (f := fun (t s : ℝ) => s ^ β * Real.exp (-s * t) * heatKernel t x) hj
    rw [integral_congr_ae (hpos.mono fun s hs => hinner s hs)] at hswap
    rw [hA, neg_neg, hc, mul_assoc, ← hswap, ← integral_const_mul (Real.Gamma (1 + β))]
    congr 1
    refine integral_congr_ae (hpos.mono fun t ht => ?_)
    dsimp only
    rw [integral_mul_const, integral_power_exp hβ ht]
    ring

end Phi44Eps.Proofs
