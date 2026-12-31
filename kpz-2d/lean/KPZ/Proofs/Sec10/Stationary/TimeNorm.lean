module

public import KPZ.Proofs.Sec10.Stationary.Observables
import KPZ.Proofs.Sec10.Stationary.BootstrapStep
import KPZ.Proofs.Sec10.Stationary.BoxInput
import KPZ.Proofs.Sec10.Stationary.Smoothing
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Taking moments of the Gaussian smoothing and time increment bounds in
Step 3 of Proposition 10.4. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.StationaryProof

public theorem quadratic_increment_norm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    {X Θ M F : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) (hΘ : ∀ ω, 0 ≤ Θ ω)
    (hXm : MemLp X (ENNReal.ofReal (p * 2)) P) (hΘm : MemLp Θ (ENNReal.ofReal (p * 2)) P)
    (hMm : MemLp M (ENNReal.ofReal p) P) (hFm : AEMeasurable F P)
    (h : ∀ᵐ ω ∂P, |F ω| ≤ C * (1 + X ω + Θ ω) ^ 2 + |M ω|) :
    MemLp F (ENNReal.ofReal p) P ∧ lpNorm F (ENNReal.ofReal p) P ≤
      C * (1 + lpNorm X (ENNReal.ofReal (p * 2)) P + lpNorm Θ (ENNReal.ofReal (p * 2)) P) ^ 2 +
        lpNorm M (ENNReal.ofReal p) P := by
  let p' := ENNReal.ofReal p
  let p₂ := ENNReal.ofReal (p * 2)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp₂ : 1 ≤ p * 2 := by linarith
  have hp' : 1 ≤ p' := by simpa only [p', ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hp₂' : 1 ≤ p₂ := by simpa only [p₂, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₂
  let U := (fun ω => (1 : ℝ) + X ω) + Θ
  have hU₀ ω : 0 ≤ U ω := by
    change 0 ≤ 1 + X ω + Θ ω
    linarith only [hX ω, hΘ ω]
  obtain ⟨hUm₀, hUn₀⟩ := lp_const_add hp₂ zero_le_one hXm
  have hUm : MemLp U p₂ P := hUm₀.add hΘm
  have hUn : lpNorm U p₂ P ≤ 1 + lpNorm X p₂ P + lpNorm Θ p₂ P :=
    (lpNorm_add_le hUm₀ hp₂').trans (add_le_add_left hUn₀ _)
  let W : Ω → ℝ := fun ω => U ω ^ 2
  obtain ⟨hWm, hWn⟩ := lp_power hp₀ (by norm_num : (0 : ℝ) < 2) hU₀ hUm
  simp_rw [Real.rpow_two] at hWm hWn
  have hWm' : MemLp (C • W + fun ω => |M ω|) p' P := (hWm.const_smul C).add hMm.abs
  obtain ⟨hF, hFn⟩ := real_lp_domination hFm hWm' h
  refine ⟨hF, hFn.trans ((lpNorm_add_le (hWm.const_smul C) hp').trans ?_)⟩
  rw [lp_nonneg_smul hC, lpNorm_fun_abs hMm.aestronglyMeasurable]
  change lpNorm W p' P = _ at hWn
  rw [hWn]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hUn 2) hC) _

public theorem smoothing_increment_norm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → Height} (hH : Measurable H) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) {r A p C b : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hp : 1 ≤ p) (hC : 0 ≤ C) (hb : 1 ≤ b)
    (hrA : (b - 1) * A ≤ r ^ 2)
    (hF : MemLp (fun ω => weightedOsc r 0 (H ω)) (ENNReal.ofReal (p * 2)) P)
    (hFn : eLpNorm (fun ω => weightedOsc r 0 (H ω)) (ENNReal.ofReal (p * 2)) P ≤ ENNReal.ofReal (A * C)) :
    let F := fun ω => smoothedHeight b (H ω) 0 - smoothedHeight 1 (H ω) 0
    MemLp F (ENNReal.ofReal p) P ∧ lpNorm F (ENNReal.ofReal p) P ≤ (131072 * (1 + C) ^ 2) * A := by
  let X := fun ω => (weightedOsc r 0 (H ω)).toReal / A
  let F := fun ω => smoothedHeight b (H ω) 0 - smoothedHeight 1 (H ω) 0
  have hp₀ : 0 < p * 2 := by linarith
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨hXm, hXn, hfin⟩ := box_to_normalized hA₀ hp₀ hC hF hFn
  have hX ω : 0 ≤ X ω := div_nonneg ENNReal.toReal_nonneg hA₀.le
  have hm (s : ℝ) : Measurable (fun ω => smoothedHeight s (H ω) 0) :=
    Foundations.maximiserMeasurable.1.comp ((measurable_const.prodMk hH).prodMk measurable_const)
  have hpoint : ∀ᵐ ω ∂P, |F ω| ≤ 131072 * A * (1 + X ω + 0) ^ 2 + |(0 : ℝ)| := by
    filter_upwards [hfin, hper] with ω hω hpω
    simp only [add_zero, abs_zero]
    apply smoothing_increment_bound (H ω) (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h :=
      H ω) hpω)
      hA hr (hX ω) hb hrA 0
    intro x
    have hh := weightedOsc_point hr 0 hω x
    simpa only [X, heightWeight, mul_comm A, div_mul_cancel₀ _ hA₀.ne'] using hh
  obtain ⟨hmem, hnorm⟩ := quadratic_increment_norm hp (by positivity : 0 ≤ 131072 * A)
    hX (fun _ => le_rfl) hXm (memLp_const (0 : ℝ)) (memLp_const (0 : ℝ))
    ((hm b).sub (hm 1)).aemeasurable hpoint
  refine ⟨hmem, hnorm.trans ?_⟩
  have hzero q : lpNorm (fun _ : Ω => (0 : ℝ)) q P = 0 := lpNorm_zero q P
  simp only [hzero, add_zero]
  calc
    _ ≤ (131072 * A) * (1 + C) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one lpNorm_nonneg)
        (add_le_add_right hXn 1) _) (by positivity)
    _ = _ := by ring

end KPZ.StationaryProof
