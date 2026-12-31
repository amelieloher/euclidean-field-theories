module

public import SigmaModel.Proofs.Euclid.Parameters.LocalBounds
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Differentiating unnormalized Gibbs integrals (P2:L2564, L2610, L3143). -/

public section

open Set MeasureTheory Filter SigmaModel.LiftFlatScore

namespace SigmaModel.EuclidParameters

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {U : Set (κ → ℝ)} {F W : (κ → ℝ) → EuclidCoords ι d → ℝ}
    {γ b : ℝ}

private theorem weighted_jet_envelope (hb : 0 < b) (hW : EuclidFamily U W γ)
    (hF : EuclidParamTest U F) {θ : κ → ℝ} (hθ : θ ∈ U) (r : ℕ) :
    ∃ V : Set (κ → ℝ), IsOpen V ∧ θ ∈ V ∧ V ⊆ U ∧
      ∃ B : EuclidCoords ι d → ℝ, Integrable B ∧
        ∀ t ∈ V, ∀ z, JetAt r (fun u => F u z * Real.exp (-b * W u z)) t (B z) := by
  obtain ⟨ε, hε, hεU, hWb⟩ := hW.1.2.2 θ hθ
  obtain ⟨δ, hδ, hδU, hFb⟩ := hF.2.2 θ hθ
  let V := Metric.ball θ ε ∩ Metric.ball θ δ
  have hV : V ⊆ U := fun _ ht => hεU ht.1
  have hθV : θ ∈ V := ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hδ⟩
  have hwbound J : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ t ∈ V, ∀ z, |euclidMixed W J t z| ≤ C * (1 + ‖z‖)^k := by
    obtain ⟨C, k, hC, h⟩ := hWb J
    exact ⟨C, k, hC, fun t (ht : t ∈ V) z => h t ht.1 z⟩
  have hfbound J : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ t ∈ V, ∀ z, |euclidMixed F J t z| ≤ C * (1 + ‖z‖)^k := by
    obtain ⟨C, k, hC, h⟩ := hFb J
    exact ⟨C, k, hC, fun t (ht : t ∈ V) z => h t ht.2 z⟩
  obtain ⟨A, k, hA, hAJ⟩ := local_parameter_jets hW.1 hV hwbound r
  obtain ⟨D, l, hD, hDJ⟩ := local_parameter_jets hF hV hfbound r
  obtain ⟨C, hC, hden⟩ := local_density_bound hb hW hV ⟨θ, hθV⟩ hwbound
  let M := max 1 b * A
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hA
  let K := (2 : ℝ) ^ r * D * r.factorial * C * M ^ r
  have hγ := (hW.2.1 θ hθ).1
  refine ⟨V, Metric.isOpen_ball.inter Metric.isOpen_ball, hθV, hV,
    fun z => K * ((1 + ‖z‖) ^ (l + k*r) * Real.exp (-(b*γ/4 * ‖z‖^2))),
    (DriftTorus.gaussian_moment volume (by positivity : 0 < b*γ/4) (l+k*r)).const_mul K,
    fun t ht z => ?_⟩
  have hw := (hAJ t ht z).smul (-b)
  have hw' : JetAt r (fun u => -b * W u z) t (M * (1 + ‖z‖)^k) := by
    apply hw.mono
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos hb, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 b) (by linarith)) (by positivity)
  have hbase : 1 ≤ M * (1 + ‖z‖)^k :=
    one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (by linarith [norm_nonneg z]))
  have he := Tools.jetAt_exp hw'
  rw [max_eq_right hbase] at he
  apply ((hDJ t ht z).mul he).mono
  calc
    _ ≤ 2^r * (D * (1 + ‖z‖)^l) *
        (r.factorial * (C * Real.exp (-(b*γ/4 * ‖z‖^2))) * (M * (1 + ‖z‖)^k)^r) := by
      gcongr
      exact hden t ht z
    _ = _ := by
      dsimp [K]
      rw [mul_pow, ← pow_mul, pow_add]
      ring

/-- All finite parameter orders pass under the unnormalized integral. -/
private theorem weighted_integral_jets (hb : 0 < b) (hW : EuclidFamily U W γ)
    (hF : EuclidParamTest U F) {θ : κ → ℝ} (hθ : θ ∈ U) (r : ℕ) :
    let H := fun t z => F t z * Real.exp (-b * W t z)
    let I := fun t => ∫ z, H t z
    ContDiffAt ℝ r I θ ∧ ∀ j ≤ r,
      Integrable (fun z => iteratedFDeriv ℝ j (H · z) θ) ∧
      iteratedFDeriv ℝ j I θ = ∫ z, iteratedFDeriv ℝ j (H · z) θ := by
  dsimp
  obtain ⟨V, hVo, hθV, hVU, B, hBi, hB⟩ := weighted_jet_envelope hb hW hF hθ r
  let H := fun t z => F t z * Real.exp (-b * W t z)
  have hs (z : EuclidCoords ι d) : ContDiffOn ℝ (r : WithTop ℕ∞) (H · z) V := by
    intro t ht
    exact (hB t ht z).smooth.contDiffWithinAt
  have hm (t : κ → ℝ) (ht : t ∈ V) : AEStronglyMeasurable (H t) volume := by
    have hf := (mixed_smooth_slice hF (hVU ht) []).continuous
    have hw := (hW.2.1 t (hVU ht)).2.1.1.continuous
    exact (hf.mul (Real.continuous_exp.comp (continuous_const.mul hw))).aestronglyMeasurable
  have hms := Bg.IteratedFDerivMeasurable.proof (𝕜 := ℝ) volume r V H hVo hm
    (Filter.Eventually.of_forall hs)
  obtain ⟨hi, hj⟩ := Bg.ParametricIntegralJet.proof volume r V H B hVo hBi hms
    (Filter.Eventually.of_forall fun z => ⟨hs z, fun t ht j hj => (hB t ht z).norm_le j hj⟩)
  exact ⟨hi.contDiffAt (hVo.mem_nhds hθV), (hj θ hθV).1⟩

/-- The unnormalized expectation is smooth, with the first partial given by the
product rule under the integral. -/
theorem weighted_integral_derivative (hb : 0 < b) (hW : EuclidFamily U W γ)
    (hF : EuclidParamTest U F) :
    let I := fun t => ∫ z, F t z * Real.exp (-b * W t z)
    ContDiffOn ℝ (⊤ : ℕ∞) I U ∧
      ∀ θ ∈ U, ∀ k,
        Bg.coordDeriv k I θ =
          ∫ z, (euclidJet F [k] [] θ z - b * euclidJet W [k] [] θ z * F θ z) *
            Real.exp (-b * W θ z) := by
  dsimp
  refine ⟨?_, fun θ hθ k => ?_⟩
  · intro t ht
    exact (contDiffAt_infty.mpr fun r =>
      (weighted_integral_jets hb hW hF ht r).1).contDiffWithinAt
  · obtain ⟨hi, hj⟩ := weighted_integral_jets hb hW hF hθ 1
    have h := hj 1 le_rfl
    have he := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => κ → ℝ) ℝ =>
      M (fun _ => Pi.single k 1)) h.2
    rw [ContinuousMultilinearMap.integral_apply h.1] at he
    simp only [iteratedFDeriv_one_apply] at he
    rw [Bg.coordDeriv, he]
    apply integral_congr_ae
    filter_upwards [] with z
    have hf := ((mixed_smooth_param hF z []).contDiffAt
      (hF.1.mem_nhds hθ)).differentiableAt (by simp)
    have hw := ((mixed_smooth_param hW.1 z []).contDiffAt
      (hF.1.mem_nhds hθ)).differentiableAt (by simp)
    have hd := hf.hasFDerivAt.mul (hw.hasFDerivAt.const_mul (-b)).exp
    change HasFDerivAt (fun t => F t z * Real.exp (-b * W t z)) _ θ at hd
    rw [hd.fderiv]
    simp [euclidJet, euclidMixed, Bg.coordDeriv]
    ring

end SigmaModel.EuclidParameters
