module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartsAB
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Translate
import KPZ.Proofs.SHF.Fluctuations.TheoremC.FixedBound
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.SHF.KernelLimit.All

/-!
# Theorem C(d) of the SHF paper: the bound in `L^p` for a fixed smoothing time

Source: `paper-shf/sections/06-fluctuations.tex:37-64`: with `s = bT - 1`, `T' = T - 2s`,
`A = A_*(T')`, `𝔯 = 𝔯_*(T')`, "`Σ = A⁻¹ sup |G^*_{s,T-s}(𝔯x,𝔯y) - γ_*T'|/(1+|x|+|y|)^{1/2}`, so
that `‖Σ‖_p ≤ C(p)`, by Proposition 2.4(vi) and the invariance (T.inv) under translations of
time. ... `‖G - γ_0(1-2b)e^θ‖_p ≤ C(p,b) A_*(T)`".

Lean form, for a reference limit point `Z₀`, `B = bT ≥ 2` and `2B < T` (`lp_bound`): with
`Z' = translate s 0 Z₀` (a reference limit point with the same `γ_*` and `A_*`), Proposition
2.4(vi) at the time `T'` with the exponent `α = 1` (instead of `1/2`) gives `M` with
`|G^{Z₀,1}_{s,T-s}(x,y) - γ_*T'| ≤ M(1 + |x|/𝔯 + |y|/𝔯)`, and `gain_abs_le` gives
`|G - γ_*T'| ≤ M + 4BM²/𝔯² + log 2` with `𝔯² = T'A`. So
`‖G - γ_*T'‖_p ≤ (C(2p,1) + (4B/T') C(2p,1)² + log 2) A`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {η : Mollifier}

omit [IsProbabilityMeasure P] in
/-- A function with finite `p`-norm is a.e. strongly measurable. -/
theorem aestronglyMeasurable_of_eLpNorm_ne_top {f : Ω → ℝ} {p : ℝ≥0∞}
    (h : eLpNorm f p P ≠ ⊤) : AEStronglyMeasurable f P := by
  by_contra hf
  exact h (eLpNorm_of_not_aestronglyMeasurable hf)

/-- The linear-growth bound on the gain over `[s, T - s]` from Proposition 2.4(vi) for the
translated limit point, at the time `T' = T - 2s`. -/
theorem ae_linear_bound {Cpα : ℝ → ℝ → ℝ} {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀)
    (hsup : ∀ Z : Flow Ω, IsRefLimitPoint η P Z → SupBound P Z Cpα) {B T p : ℝ}
    (hT : 2 * B < T) (hp : 1 ≤ p) :
    ∃ M : Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ x y : Plane,
        |flowGain Z₀ 1 (B - 1) (T - (B - 1)) x y ω - flowFreeEnergy P Z₀ 1 * (T - 2 * (B - 1))| ≤
          M ω * (1 + ‖x‖ / flowRadius P Z₀ 1 (T - 2 * (B - 1)) +
            ‖y‖ / flowRadius P Z₀ 1 (T - 2 * (B - 1)))) ∧
      eLpNorm M (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cpα p 1 * flowSize P Z₀ 1 (T - 2 * (B - 1))) := by
  set s := B - 1
  set T' := T - 2 * s
  have hT' : 2 ≤ T' := by simp only [T', s]; linarith
  have hZ' := isRefLimitPoint_translate hZ₀ s
  have hF : flowFreeEnergy P (translate s 0 Z₀) 1 = flowFreeEnergy P Z₀ 1 :=
    (flowFreeEnergy_translate hZ₀ s (hsup Z₀ hZ₀).1).2
  have hA : flowSize P (translate s 0 Z₀) 1 T' = flowSize P Z₀ 1 T' := flowSize_translate hZ₀ s T'
  have hr : flowRadius P (translate s 0 Z₀) 1 T' = flowRadius P Z₀ 1 T' := by
    unfold flowRadius
    rw [hA]
  have hr0 : 0 < flowRadius P Z₀ 1 T' := by
    unfold flowRadius
    exact Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith [Transfer.one_le_flowSize P Z₀ 1 T']))
  obtain ⟨M, hM, hMp⟩ := (hsup _ hZ').2 T' 1 p hT' one_pos hp
  refine ⟨M, ?_, by rwa [hA] at hMp⟩
  filter_upwards [hM] with ω hω x y
  set r := flowRadius P Z₀ 1 T'
  have h1 := hω (r⁻¹ • x) (r⁻¹ • y)
  have hsT : s + T' = T - s := by simp only [T']; ring
  rw [hr, flowGain_translate, hsT, hF, smul_smul, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul,
    one_smul, Real.rpow_one, norm_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0] at h1
  calc _ ≤ _ := h1
    _ = _ := by rw [inv_mul_eq_div, inv_mul_eq_div]

/-- **The bound in `L^p`**, for a reference limit point. -/
theorem lp_bound {Cpα : ℝ → ℝ → ℝ} (hCpα : ∀ p α, 0 < Cpα p α) {Z₀ : Flow Ω}
    (hZ₀ : IsRefLimitPoint η P Z₀) (hsup : ∀ Z : Flow Ω, IsRefLimitPoint η P Z → SupBound P Z Cpα) {B T p : ℝ} (hB : 2 ≤ B)
    (hT : 2 * B < T) (hp : 1 ≤ p) :
    eLpNorm (fun ω => flowGain Z₀ B 0 T 0 0 ω - flowFreeEnergy P Z₀ 1 * (T - 2 * (B - 1)))
        (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((Cpα (2 * p) 1 + 4 * B / (T - 2 * (B - 1)) * Cpα (2 * p) 1 ^ 2 +
        Real.log 2) * flowSize P Z₀ 1 (T - 2 * (B - 1))) := by
  set T' := T - 2 * (B - 1)
  set A := flowSize P Z₀ 1 T'
  set γ := flowFreeEnergy P Z₀ 1
  set c := Cpα (2 * p) 1
  have hT' : 2 ≤ T' := by simp only [T']; linarith
  have hA1 : 1 ≤ A := Transfer.one_le_flowSize P Z₀ 1 T'
  have hr0 : 0 < flowRadius P Z₀ 1 T' := by
    unfold flowRadius
    exact Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  have hr2 : flowRadius P Z₀ 1 T' ^ 2 = T' * A := by
    unfold flowRadius
    exact Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  obtain ⟨M, hM, hMp⟩ := ae_linear_bound hZ₀ hsup hT (p := 2 * p) (by linarith)
  have hc0 : 0 ≤ c := (hCpα _ _).le
  have hMfin : eLpNorm M (ENNReal.ofReal (2 * p)) P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMp
  have hMm := aestronglyMeasurable_of_eLpNorm_ne_top hMfin
  have hpart := kernelLimit_partFunctions.1 η Ω P Z₀ hZ₀
    ⟨(1, B - 1, T - (B - 1)), one_pos, by linarith⟩
  set k := 4 * B / flowRadius P Z₀ 1 T' ^ 2
  have hk0 : 0 ≤ k := by positivity
  have hpt : ∀ᵐ ω ∂P, ‖flowGain Z₀ B 0 T 0 0 ω - γ * T'‖ ≤
      M ω + k * ‖M ω‖ ^ (2 : ℝ) + Real.log 2 := by
    filter_upwards [hM, hpart] with ω hω hfin
    have := gain_abs_le hZ₀.1 (by linarith) hT hr0 hfin.1 hω
    rw [Real.norm_eq_abs, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    calc _ ≤ _ := this
      _ = _ := by simp only [k]; ring
  have hGm : AEStronglyMeasurable (fun ω => flowGain Z₀ B 0 T 0 0 ω - γ * T') P :=
    ((Transfer.measurable_flowGain hZ₀.1 B 0 T 0 0).sub_const _).aestronglyMeasurable
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have h2p : ENNReal.ofReal p * ENNReal.ofReal 2 = ENNReal.ofReal (2 * p) := by
    rw [← ENNReal.ofReal_mul (by linarith), mul_comm]
  -- the three terms
  have e1 : eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (c * A) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans hMp
  have e2 : eLpNorm (fun ω => k * ‖M ω‖ ^ (2 : ℝ)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (k * (c * A) ^ (2 : ℝ)) := by
    have hsm : (fun ω => k * ‖M ω‖ ^ (2 : ℝ)) = k • fun ω => ‖M ω‖ ^ (2 : ℝ) := rfl
    rw [hsm, eLpNorm_const_smul, eLpNorm_norm_rpow M hMm two_pos, h2p, Real.enorm_eq_ofReal hk0,
      ENNReal.ofReal_mul hk0, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    gcongr
  have e3 : eLpNorm (fun _ : Ω => Real.log 2) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Real.log 2) := by
    rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal (Real.log_nonneg one_le_two)]
  have hsum : eLpNorm (fun ω => M ω + k * ‖M ω‖ ^ (2 : ℝ) + Real.log 2) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (c * A) + ENNReal.ofReal (k * (c * A) ^ (2 : ℝ)) +
        ENNReal.ofReal (Real.log 2) := by
    have hfun : (fun ω => M ω + k * ‖M ω‖ ^ (2 : ℝ) + Real.log 2) =
        (M + fun ω => k * ‖M ω‖ ^ (2 : ℝ)) + fun _ => Real.log 2 := rfl
    rw [hfun]
    calc _ ≤ _ := eLpNorm_add_le hp1
      _ ≤ _ := add_le_add (eLpNorm_add_le hp1) le_rfl
      _ ≤ _ := add_le_add (add_le_add e1 e2) e3
  have hcA : 0 ≤ c * A := by positivity
  have hfinal : c * A + k * (c * A) ^ (2 : ℝ) + Real.log 2 ≤
      (c + 4 * B / T' * c ^ 2 + Real.log 2) * A := by
    have hkA : k * (c * A) ^ (2 : ℝ) = 4 * B / T' * c ^ 2 * A := by
      simp only [k]
      rw [Real.rpow_two, hr2]
      field_simp
    rw [hkA]
    nlinarith [Real.log_nonneg one_le_two]
  calc _ ≤ _ := eLpNorm_mono_ae_real hGm hpt
    _ ≤ _ := hsum
    _ = ENNReal.ofReal (c * A + k * (c * A) ^ (2 : ℝ) + Real.log 2) := by
      rw [ENNReal.ofReal_add (by positivity) (Real.log_nonneg one_le_two),
        ENNReal.ofReal_add hcA (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

end KPZ.SHF.TheoremCProof
