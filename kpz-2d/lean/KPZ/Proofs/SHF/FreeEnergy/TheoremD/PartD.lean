module

public import KPZ.Statements.SHF.FreeEnergy
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.PartA
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Units
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Rate
import KPZ.Proofs.SHF.Scaling
import KPZ.Proofs.SHF.Transfer.Unconditional

/-!
# Theorem D(d) of the SHF paper, given Theorem C

Source: `paper-shf/sections/06-fluctuations.tex:191` (proof of Theorem D(d)): "By (e.scaling) with
`R = √t` and `f = 𝒰_d ⊗ 1`, `Z^θ_{0,t}(𝒰_{d√t} ⊗ 1)` has the law of
`(πd²)⁻¹ Z^{θ+log t}_{0,1}(B_d × ℝ²)`. By Theorem C(e) its logarithm differs from `γ₀e^θ t` by at
most `C(p,d) A_{θ+log t}(1) + C(d)` in `L^p`, and `A_{θ+log t}(1) = A_*(te^{θ-θ_*}) ≤
C(te^{θ-θ_*})^{1/2-δ}`."

Here the identity is pathwise: for `Z = dilate R_*(θ) Z₀` and `W = dilate R_*(θ + log t) Z₀`
(a `(θ + log t)`-limit point), `Z_{0,t}(𝒰_{d√t} ⊗ 1) = (πd²)⁻¹ W_{0,1}(B̄_d × ℝ²)` for every
sample (`diskLog_dilate`), since `R_*(θ + log t) = R_*(θ)/√t`. The constant `C(d)` is
`|log(πd²)|`, from `|log(cx) - log x| ≤ |log c|` (with `log 0 = 0`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremDProof

/-- `∫ 𝒰_q(x) μ(dx, dy) = (πq²)⁻¹ μ(B̄_q × ℝ²)`. -/
theorem lintegral_uniformDisk (μ : Measure (Plane × Plane)) (q : ℝ) :
    ∫⁻ z, ENNReal.ofReal (uniformDisk q z.1) ∂μ =
      ENNReal.ofReal (Real.pi * q ^ 2)⁻¹ * μ (Metric.closedBall (0 : Plane) q ×ˢ Set.univ) := by
  have he : (fun z : Plane × Plane => ENNReal.ofReal (uniformDisk q z.1)) =
      (Metric.closedBall (0 : Plane) q ×ˢ Set.univ).indicator
        (fun _ => ENNReal.ofReal (Real.pi * q ^ 2)⁻¹) := by
    funext z
    by_cases hz : z.1 ∈ Metric.closedBall (0 : Plane) q
    · simp [uniformDisk, Set.indicator, hz]
    · simp [uniformDisk, Set.indicator, hz]
  rw [he, lintegral_indicator_const (measurableSet_closedBall.prod MeasurableSet.univ)]

/-- `log Z_{0,t}(𝒰_q ⊗ 1) = log((πq²)⁻¹ Z_{0,t}(B̄_q × ℝ²))`. -/
theorem diskLog_eq {Ω : Type} (Z : Flow Ω) (t q : ℝ) (ω : Ω) :
    diskLog Z t q ω = Real.log ((Real.pi * q ^ 2)⁻¹ *
      (Z 0 t ω (Metric.closedBall (0 : Plane) q ×ˢ Set.univ)).toReal) := by
  rw [diskLog, lintegral_uniformDisk, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 (by positivity))]

/-- `|log(cx) - log x| ≤ |log c|` for `c > 0` (with `log 0 = 0`). -/
theorem abs_log_mul_sub_log_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |Real.log (c * x) - Real.log x| ≤ |Real.log c| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.log_mul hc.ne' hx, add_sub_cancel_right]

/-- `R_*(θ + log t) = R_*(θ)/√t`. -/
theorem unitLength_add_log (η : Mollifier) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    unitLength η (θ + Real.log t) = unitLength η θ * (Real.sqrt t)⁻¹ := by
  rw [← unitLength_add_two_mul_log η θ (Real.sqrt_pos.2 ht), Real.log_sqrt ht.le]
  ring_nf

/-- **The disk at time `t` is the disk `B̄_d` at time `1` in the unit `√t`**:
`log Z_{0,t}(𝒰_{d√t} ⊗ 1) = log((πd²)⁻¹ W_{0,1}(B̄_d × ℝ²))` for `Z = dilate R_*(θ) Z₀` and
`W = dilate R_*(θ + log t) Z₀`. -/
theorem diskLog_dilate {Ω : Type} (η : Mollifier) (Z₀ : Flow Ω) (θ : ℝ) {t d : ℝ} (ht : 0 < t)
    (hd : 0 < d) (ω : Ω) :
    diskLog (dilate (unitLength η θ) Z₀) t (d * Real.sqrt t) ω =
      Real.log ((Real.pi * d ^ 2)⁻¹ * (dilate (unitLength η (θ + Real.log t)) Z₀ 0 1 ω
        (Metric.closedBall (0 : Plane) d ×ˢ Set.univ)).toReal) := by
  have hR := unitLength_pos η θ
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hW := unitLength_add_log η θ ht
  have hRW := unitLength_pos η (θ + Real.log t)
  rw [diskLog_eq, measure_dilate_ball Z₀ hR, measure_dilate_ball Z₀ hRW, smul_zero, smul_zero,
    hW]
  have h1 : 1 / (unitLength η θ * (Real.sqrt t)⁻¹) ^ 2 = t / unitLength η θ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt ht.le]
    field_simp
  have h2 : d / (unitLength η θ * (Real.sqrt t)⁻¹) = d * Real.sqrt t / unitLength η θ := by
    field_simp
  rw [h1, h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt ht.le]
  field_simp

/-- **Theorem D(d)**, given Theorem C: for `d > 0` and `p ≥ 1`,
`‖t⁻¹ log Z^θ_{0,t}(𝒰_{d√t} ⊗ 1) - γ₀e^θ‖_p → 0`. -/
theorem theoremD_partD_of (hC : TheoremC.Stmt) (η : Mollifier) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀)
    (θ d p : ℝ) (hd : 0 < d) (hp : 1 ≤ p) :
    Tendsto (fun t => eLpNorm (fun ω => diskLog (dilate (unitLength η θ) Z₀) t
      (d * Real.sqrt t) ω / t - gammaZero η (thetaStar η) P Z₀ * Real.exp θ)
      (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  obtain ⟨C₁, c₁, -, -, hη⟩ := hC
  obtain ⟨δ, C, c, -, -, -, -, Cp, Cpα, -, -, -, -, hE, -⟩ := hη η
  obtain ⟨θ₀, Cd, -, Cpd, hCpd, hEd⟩ := hE d hd
  obtain ⟨Cg, a, hCg, ha0, ha1, hg⟩ := flowSize_le_rpow η
  obtain ⟨δ', T₀', C', c', -, -, -, -, -, Cpα', -, hB⟩ := transfer_partBounds.2 η
  have hlim := (hB Ω P Z₀ hZ₀).1
  set γ := gammaZero η (thetaStar η) P Z₀ * Real.exp θ with hγ
  set l := Real.exp (θ - thetaStar η) with hl
  have hl0 : 0 < l := Real.exp_pos _
  set c0 := (Real.pi * d ^ 2)⁻¹ with hc0
  have hc0p : 0 < c0 := by positivity
  refine tendsto_eLpNorm_div (g := fun t => |Real.log c0| + Cpd p * Cg * (l * t) ^ a)
    (tendsto_rate _ _ l a hl0.le (by linarith)) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Real.exp (θ₀ - θ)),
    eventually_ge_atTop l⁻¹] with t ht htθ htl
  set RW := unitLength η (θ + Real.log t) with hRWdef
  have hRW : 0 < RW := unitLength_pos η (θ + Real.log t)
  set W := dilate RW Z₀ with hWdef
  have hθ' : θ₀ ≤ θ + Real.log t := by
    have := Real.log_le_log (Real.exp_pos _) htθ
    rw [Real.log_exp] at this
    linarith
  have hLp := ((hEd (θ + Real.log t) Ω P W ⟨Z₀, hZ₀, rfl⟩).2 hθ').1 p hp
  rw [gammaZero_dilate_eq η _ P Z₀ hlim, flowSize_dilate_one P Z₀ hRW] at hLp
  have hlt : 1 / RW ^ 2 = l * t := by
    rw [hRWdef, unitLength_sq, one_div, ← Real.exp_neg, hl, ← Real.exp_log ht, ← Real.exp_add,
      Real.exp_log ht]
    congr 1
    ring
  have hlt1 : 1 ≤ l * t := by
    have := mul_le_mul_of_nonneg_left htl hl0.le
    rwa [mul_inv_cancel₀ hl0.ne'] at this
  rw [hlt] at hLp
  have hLp' : eLpNorm (fun ω => Real.log (W 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ
      Set.univ)).toReal - γ * t) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Cpd p * Cg * (l * t) ^ a) := by
    have he : gammaZero η (thetaStar η) P Z₀ * Real.exp (θ + Real.log t) = γ * t := by
      rw [Real.exp_add, Real.exp_log ht, hγ, mul_assoc]
    rw [he] at hLp
    refine hLp.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg Ω P Z₀ hZ₀ _ hlt1) (hCpd p).le
  -- the mass of the disk is a measurable function of the sample
  have hm : Measurable fun ω => W 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ Set.univ) := by
    have he : (fun ω => W 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ Set.univ)) = fun ω =>
        ENNReal.ofReal (RW ^ 2) * Z₀ 0 (1 / RW ^ 2) ω
          (Metric.closedBall (RW⁻¹ • (0 : Plane)) (d / RW) ×ˢ Set.univ) := by
      funext ω
      exact measure_dilate_ball Z₀ hRW 1 ω 0 d
    rw [he]
    exact ((Measure.measurable_coe (measurableSet_closedBall.prod MeasurableSet.univ)).comp
      (hZ₀.1.measurable 0 _)).const_mul _
  have hx := hm.ennreal_toReal
  have hbd : eLpNorm (fun ω => Real.log (c0 * (W 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ
      Set.univ)).toReal) - Real.log (W 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ
      Set.univ)).toReal) (ENNReal.ofReal p) P ≤ ENNReal.ofReal |Real.log c0| :=
    eLpNorm_le_of_abs_le (((hx.const_mul c0).log).sub hx.log)
      fun ω => abs_log_mul_sub_log_le hc0p _
  have hsum := eLpNorm_add_le_ofReal hp
    (mul_nonneg (mul_nonneg (hCpd p).le hCg.le) (Real.rpow_nonneg (by positivity) _))
    (abs_nonneg _) hLp' hbd
  rw [add_comm] at hsum
  refine le_trans (le_of_eq ?_) hsum
  congr 1
  funext ω
  rw [diskLog_dilate η Z₀ θ ht hd]
  ring

end KPZ.SHF.TheoremDProof
