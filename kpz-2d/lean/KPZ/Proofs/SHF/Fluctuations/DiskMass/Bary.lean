module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Foundations.Products
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Sets
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Ball
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Lower
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Compose
import KPZ.Proofs.SHF.Fluctuations.DiskMass.HeatStart
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Jensen
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Step 5 of the proof of Lemma 6.2 of the SHF paper: the bound at the barycentre

Source: `paper-shf/sections/06-fluctuations.tex:139-146` ((e.ball.high), pathwise part).

* `zetaDens ω z = 1_{B_1}(z) ∫ 𝒰_1(x) Π^{[0,1/2]}_{0,1/2}(x,z) dx`, `zetaOne ω = ζ_1` (the normalized
  restriction of `ζ` to `B_1`), `bary ω = x̄` (its barycentre).
* `mass_remSet2_ge_bary`: almost surely, if `0 < ζ(B_1) < ∞`,
  `M^{remSet2 T}_{0,T+1}[𝒰_1 p_{T+1}] ≥ ζ(B_1) (2T)⁻¹ e^{-3} e^{G_{1/2,T}(x̄,x̄)}`
  (composition at `1/2`, `lintegral_remSet2`, convexity `Foundations.twoEndedConvex` and
  `lintegral_barycentre_ge`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

/-- The density `1_{B_1}(z) ∫ 𝒰_1(x) Π^{[0,1/2]}_{0,1/2}(x,z) dx` of `ζ` on `B_1`. -/
@[expose] noncomputable def zetaDens (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (ω : Ω) (z : Plane) : ℝ≥0∞ :=
  (∫⁻ x, unitDisk x * transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω) * ballInd z

/-- `ζ_1 = ζ(· ∩ B_1)/ζ(B_1)`. -/
@[expose] noncomputable def zetaOne (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (ω : Ω) : Measure Plane :=
  (ballMass η d v ξ ω)⁻¹ • (volume : Measure Plane).withDensity (zetaDens η d v ξ ω)

/-- The barycentre `x̄ = ∫ x' ζ_1(dx')`. -/
@[expose] noncomputable def bary (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (ω : Ω) : Plane :=
  ∫ z, z ∂(zetaOne η d v ξ ω)

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

theorem measurable_zetaDens (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (ω : Ω) :
    Measurable (zetaDens η d v ξ ω) := by
  have hK := measurable_transitionKernel η hξ hd hv
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 / 2))) (by norm_num : (0 : ℝ) < 1 / 2) ω
  have hf : Measurable fun p : Plane × Plane =>
      unitDisk p.1 * transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) p.1 p.2 ω :=
    (measurable_unitDisk.comp measurable_fst).mul hK
  exact hf.lintegral_prod_left'.mul measurable_ballInd

/-- `∫ ζ̃ f = ∫ 𝒰_1(x) ∫ Π^{[0,1/2]}_{0,1/2}(x,z) 1_{B_1}(z) f(z) dz dx`. -/
theorem lintegral_zetaDens (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (ω : Ω)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, zetaDens η d v ξ ω z * f z = ∫⁻ x, unitDisk x *
      ∫⁻ z, transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω * (ballInd z * f z) := by
  have hK := measurable_transitionKernel η hξ hd hv
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 / 2))) (by norm_num : (0 : ℝ) < 1 / 2) ω
  have hF : Measurable (Function.uncurry fun (z x : Plane) => unitDisk x *
      transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω * (ballInd z * f z)) :=
    ((measurable_unitDisk.comp measurable_snd).mul
      (hK.comp (f := fun p : Plane × Plane => (p.2, p.1)) measurable_swap)).mul
      ((measurable_ballInd.comp measurable_fst).mul (hf.comp measurable_fst))
  have e1 : ∀ z, zetaDens η d v ξ ω z * f z = ∫⁻ x, unitDisk x *
      transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω * (ballInd z * f z) := by
    intro z
    have hx : Measurable fun x : Plane => unitDisk x *
        transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω :=
      measurable_unitDisk.mul (hK.comp (f := fun x : Plane => (x, z))
        (measurable_id.prodMk measurable_const))
    rw [zetaDens, mul_assoc, lintegral_mul_const _ hx]
  simp_rw [e1]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hz : Measurable fun z : Plane =>
      transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω * (ballInd z * f z) :=
    (hK.comp (f := fun z : Plane => (x, z)) (measurable_const.prodMk measurable_id)).mul
      (measurable_ballInd.mul hf)
  rw [← lintegral_const_mul _ hz]
  refine lintegral_congr fun z => ?_
  ring

theorem zetaOne_isProb (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {ω : Ω}
    (h0 : 0 < ballMass η d v ξ ω) (htop : ballMass η d v ξ ω < ⊤) :
    IsProbabilityMeasure (zetaOne η d v ξ ω) := by
  constructor
  rw [zetaOne, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  have h := lintegral_zetaDens η hξ hd hv ω (f := fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [h, ← ballMass_eq_iter η hξ hd hv ω]
  exact ENNReal.inv_mul_cancel h0.ne' htop.ne

theorem zetaOne_compl (ω : Ω) :
    zetaOne η d v ξ ω (Metric.closedBall (0 : Plane) 1)ᶜ = 0 := by
  rw [zetaOne, Measure.smul_apply, withDensity_apply _
    Metric.isClosed_closedBall.measurableSet.compl, smul_eq_mul]
  have : ∫⁻ z in (Metric.closedBall (0 : Plane) 1)ᶜ, zetaDens η d v ξ ω z = 0 := by
    have hae : (zetaDens η d v ξ ω) =ᵐ[volume.restrict (Metric.closedBall (0 : Plane) 1)ᶜ] 0 :=
      (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).2
        (Filter.Eventually.of_forall fun z hz => by
          simp [zetaDens, ballInd, indicator_of_notMem hz])
    rw [lintegral_congr_ae hae]
    simp
  rw [this, mul_zero]

/-- The function `Π(z) = ∫ Π^{[3/2,T-1]}_{1/2,T}(z,y) dy` through the convex function `h`. -/
theorem pi_eq_exp {T : ℝ} (hT : 3 ≤ T) {ω : Ω}
    (hM : ∀ x y, twoEndedMass η d v ξ (1 / 2) T x y ω =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (1 / 2) T x y ω))) (z : Plane) :
    ∫⁻ y, transitionKernel η d v ξ (Icc (3 / 2) (T - 1)) (1 / 2) T z y ω =
      ∫⁻ y, ENNReal.ofReal (Real.exp ((twoEndedHeight η d v ξ (1 / 2) T z y ω +
        Real.log (heatKernel (T - 1 / 2) (y - z)) + (‖z‖ ^ 2 + ‖y‖ ^ 2) / 2) -
          (‖z‖ ^ 2 + ‖y‖ ^ 2) / 2)) := by
  refine lintegral_congr fun y => ?_
  have hp : 0 < heatKernel (T - 1 / 2) (y - z) := by
    unfold heatKernel
    have : 0 < T - 1 / 2 := by linarith
    positivity
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, ← heat_mul_twoEndedMass, hM,
    ← ENNReal.ofReal_mul hp.le, add_sub_cancel_right, Real.exp_add, Real.exp_log hp, mul_comm]

/-- **The bound at the barycentre** (pathwise part of (e.ball.high)). -/
theorem mass_remSet2_ge_bary (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ}
    (hT : 3 ≤ T) :
    ∀ᵐ ω ∂P, 0 < ballMass η d v ξ ω → ballMass η d v ξ ω < ⊤ →
      ballMass η d v ξ ω * ENNReal.ofReal ((2 * T)⁻¹ * Real.exp (-3) *
        Real.exp (twoEndedHeight η d v ξ (1 / 2) T (bary η d v ξ ω) (bary η d v ξ ω) ω)) ≤
      mass η d v ξ (remSet2 T) 0 (T + 1)
        (ProbabilityTheory.Kernel.const Ω (diskLaw 1 (T + 1))) ω := by
  have hc := mass_compose η hξ hd hv (measurableSet_remSet2 T) (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : (1 / 2 : ℝ) < T + 1) (remSet2_inter_start hT) measurable_unitDisk
  have hconv := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ (1 / 2) T
    (by linarith)
  filter_upwards [hc, hconv.1] with ω hω hM h0 htop
  have hμ := zetaOne_isProb η hξ hd hv h0 htop
  set G := fun x y => twoEndedHeight η d v ξ (1 / 2) T x y ω
  set h : Plane × Plane → ℝ := fun w => G w.1 w.2 +
    Real.log (heatKernel (T - 1 / 2) (w.2 - w.1)) + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / 2 with hhdef
  have hh : ConvexOn ℝ univ h := by
    have := hconv.2.2.1 ω
    rwa [show T - 1 / 2 = T - 1 / 2 from rfl] at this
  set x := bary η d v ξ ω with hx
  -- the function `Π`
  set Pi : Plane → ℝ≥0∞ := fun z =>
    ∫⁻ y, transitionKernel η d v ξ (Icc (3 / 2) (T - 1)) (1 / 2) T z y ω with hPi
  have hT2 : (1 / 2 : ℝ) < T := by linarith
  have hPim : Measurable Pi :=
    (measurable_transitionKernel η hξ hd hv measurableSet_Icc hT2 ω).lintegral_prod_right'
  have hbar := lintegral_barycentre_ge hh (μ := zetaOne η d v ξ ω) (zetaOne_compl η ω)
  have hPi' : ∀ z, Pi z = ∫⁻ y, ENNReal.ofReal (Real.exp (h (z, y) - (‖z‖ ^ 2 + ‖y‖ ^ 2) / 2)) :=
    fun z => pi_eq_exp η hT hM z
  simp_rw [← hPi'] at hbar
  -- the mass through `Π`
  have e : diskLaw 1 (T + 1) = (volume : Measure (Plane × Plane)).withDensity
      fun w => unitDisk w.1 * ENNReal.ofReal (heatKernel (T + 1 - 0) (w.2 - w.1)) := by
    rw [diskLaw, sub_zero]
    rfl
  have hmass : ballMass η d v ξ ω * ∫⁻ z, Pi z ∂(zetaOne η d v ξ ω) ≤
      mass η d v ξ (remSet2 T) 0 (T + 1)
        (ProbabilityTheory.Kernel.const Ω (diskLaw 1 (T + 1))) ω := by
    rw [e, hω, zetaOne, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h0.ne' htop.ne, one_mul,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_zetaDens η hξ hd hv ω) hPim]
    change ∫⁻ z, zetaDens η d v ξ ω z * Pi z ≤ _
    rw [lintegral_zetaDens η hξ hd hv ω hPim]
    refine lintegral_mono fun x' => ?_
    gcongr with z
    rw [lintegral_remSet2 η hξ hd hv hT z ω]
    calc ballInd z * Pi z ≤ 1 * Pi z := by gcongr; exact ballInd_le_one z
      _ = Pi z := one_mul _
  refine le_trans ?_ hmass
  gcongr
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hbar
  -- `π e^{-3} e^{h(x̄,x̄)} ≥ (2T)⁻¹ e^{-3} e^{G(x̄,x̄)}`
  have hpT : (2 * T)⁻¹ ≤ Real.pi * (2 * Real.pi * (T - 1 / 2))⁻¹ := by
    have hπ := Real.pi_pos
    have hT' : 0 < T - 1 / 2 := by linarith
    have e : Real.pi * (2 * Real.pi * (T - 1 / 2))⁻¹ = (2 * (T - 1 / 2))⁻¹ := by
      field_simp
    rw [e]
    exact inv_anti₀ (by linarith) (by linarith)
  have hh0 : Real.exp (G x x) * (2 * Real.pi * (T - 1 / 2))⁻¹ ≤ Real.exp (h (x, x)) := by
    simp only [hhdef, sub_self]
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by
      unfold heatKernel; have : 0 < T - 1 / 2 := by linarith
      positivity)]
    have : heatKernel (T - 1 / 2) 0 = (2 * Real.pi * (T - 1 / 2))⁻¹ := by simp [heatKernel]
    rw [this]
    have := Real.one_le_exp (by positivity : 0 ≤ (‖x‖ ^ 2 + ‖x‖ ^ 2) / 2)
    have hpos : 0 < Real.exp (G x x) * (2 * Real.pi * (T - 1 / 2))⁻¹ := by
      have : 0 < T - 1 / 2 := by linarith
      positivity
    nlinarith
  calc (2 * T)⁻¹ * Real.exp (-3) * Real.exp (G x x)
      ≤ Real.pi * (2 * Real.pi * (T - 1 / 2))⁻¹ * Real.exp (-3) * Real.exp (G x x) := by
        gcongr
    _ = Real.pi * Real.exp (-3) * (Real.exp (G x x) * (2 * Real.pi * (T - 1 / 2))⁻¹) := by ring
    _ ≤ Real.pi * Real.exp (-3) * Real.exp (h (x, x)) := by gcongr

end KPZ.SHF.DiskMassProof
