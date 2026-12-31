module

public import SigmaModel.Statements.Spin.CovarianceExpansion
public import Mathlib.MeasureTheory.Function.L2Space

/-! L3683–L3687 and L3727: stability of contracted moments under chart truncation. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- Centering contracts finite moments up to a factor of two. -/
theorem center_bound {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Ω → E} (hf : MemLp f p μ) :
    let F := fun z => f z - ∫ y, f y ∂μ
    MemLp F p μ ∧ eLpNorm F p μ ≤ 2 * eLpNorm f p μ := by
  intro F
  have he : eLpNorm (fun _ => ∫ y, f y ∂μ) p μ ≤ eLpNorm f p μ := by
    rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp))
      (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le hp
  refine ⟨hf.sub (memLp_const _), ?_⟩
  rw [two_mul]
  exact (eLpNorm_sub_le hp).trans (add_le_add_right he _)

/-- The L² product bound for a pair of Hilbert-space valued L⁴ functions. -/
theorem inner_memLp_four {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) {f g : Ω → E} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun z => inner ℝ (f z) (g z)) 2 μ ∧
      eLpNorm (fun z => inner ℝ (f z) (g z)) 2 μ ≤
        eLpNorm f 4 μ * eLpNorm g 4 μ := by
  let inst : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num : 0 ≤ (4:ℝ)⁻¹) (by norm_num)]
    norm_num⟩
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (inner ℝ) 1 continuous_inner hf.aestronglyMeasurable hg.aestronglyMeasurable
    (ae_of_all _ fun z => by
      simpa only [NNReal.coe_one, one_mul, Real.norm_eq_abs] using
        abs_real_inner_le_norm (f z) (g z))
  simp only [ENNReal.coe_one, one_mul] at h
  have hmem : MemLp (fun z => inner ℝ (f z) (g z)) 2 μ := by
    rw [memLp_iff]
    exact h.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
  exact ⟨hmem, h⟩

/-- A triple contracted moment is bounded by two L⁴ norms and one L² norm. -/
theorem triple_bound {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → E} {u : Ω → ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) (hu : MemLp u 2 μ) :
    |spinContractedTriple μ f g u| ≤
      8 * (eLpNorm f 4 μ).toReal * (eLpNorm g 4 μ).toReal * (eLpNorm u 2 μ).toReal := by
  obtain ⟨hf₀,hfb⟩ := center_bound μ (by norm_num) hf
  obtain ⟨hg₀,hgb⟩ := center_bound μ (by norm_num) hg
  obtain ⟨hu₀,hub⟩ := center_bound μ (by norm_num) hu
  obtain ⟨hfg,hfgb⟩ := inner_memLp_four μ hf₀ hg₀
  have h := abs_real_inner_le_norm (hfg.toLp _) (hu₀.toLp _)
  rw [L2.inner_def] at h
  have he : (∫ z, inner ℝ (hfg.toLp _ z) (hu₀.toLp _ z) ∂μ) =
      spinContractedTriple μ f g u := by
    unfold spinContractedTriple
    apply integral_congr_ae
    filter_upwards [hfg.coeFn_toLp, hu₀.coeFn_toLp] with z h₁ h₂
    rw [h₁,h₂,Real.inner_apply]
  rw [he, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfg.coeFn_toLp,
    eLpNorm_congr_ae hu₀.coeFn_toLp] at h
  have hfgb' := hfgb.trans (mul_le_mul' hfb hgb)
  have hfgb₀ : (2*eLpNorm f 4 μ)*(2*eLpNorm g 4 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hf.eLpNorm_ne_top)
      (ENNReal.mul_ne_top (by norm_num) hg.eLpNorm_ne_top)
  have hub₀ : 2*eLpNorm u 2 μ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hu.eLpNorm_ne_top
  have hle := ENNReal.toReal_mono hfgb₀ hfgb'
  have hle' := ENNReal.toReal_mono hub₀ hub
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hle hle'
  exact h.trans ((mul_le_mul hle hle' ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring))

private theorem triple_integrable {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → E} {u : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) (hu : MemLp u 2 μ) :
    Integrable (fun z => inner ℝ (f z-∫ x, f x ∂μ) (g z-∫ x, g x ∂μ) *
      (u z-∫ x, u x ∂μ)) μ := by
  exact ((inner_memLp_four μ (center_bound μ (by norm_num) hf).1
    (center_bound μ (by norm_num) hg).1).1.integrable_mul
    (center_bound μ (by norm_num) hu).1)

/-- Replacing any of the three factors in a centered triple moment gives
three terms, each containing one replacement error. -/
theorem triple_difference {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g F G : Ω → E} {u U : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hF : MemLp F 4 μ) (hG : MemLp G 4 μ) (hu : MemLp u 2 μ) (hU : MemLp U 2 μ) :
    spinContractedTriple μ f g u - spinContractedTriple μ F G U =
      spinContractedTriple μ (f-F) g u + spinContractedTriple μ F (g-G) u +
        spinContractedTriple μ F G (u-U) := by
  let T := fun (f g : Ω → E) (u : Ω → ℝ) z => inner ℝ (f z-∫ x, f x ∂μ)
    (g z-∫ x, g x ∂μ) * (u z-∫ x, u x ∂μ)
  have h₁ : Integrable (T f g u) μ := triple_integrable μ hf hg hu
  have h₂ : Integrable (T F G U) μ := triple_integrable μ hF hG hU
  have h₃ : Integrable (T (f-F) g u) μ := triple_integrable μ (hf.sub hF) hg hu
  have h₄ : Integrable (T F (g-G) u) μ := triple_integrable μ hF (hg.sub hG) hu
  have h₅ : Integrable (T F G (u-U)) μ := triple_integrable μ hF hG (hu.sub hU)
  change (∫ z, T f g u z ∂μ) - (∫ z, T F G U z ∂μ) =
    (∫ z, T (f-F) g u z ∂μ) + (∫ z, T F (g-G) u z ∂μ) +
      (∫ z, T F G (u-U) z ∂μ)
  have h₃₄ : Integrable (fun z => T (f-F) g u z + T F (g-G) u z) μ := h₃.add h₄
  rw [← integral_sub h₁ h₂, ← integral_add h₃ h₄, ← integral_add h₃₄ h₅]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [T,Pi.sub_apply,integral_sub (hf.integrable (by norm_num))
      (hF.integrable (by norm_num)),
    integral_sub (hg.integrable (by norm_num)) (hG.integrable (by norm_num)),
    integral_sub (hu.integrable (by norm_num)) (hU.integrable (by norm_num))]
  have he {V : Type} [AddCommGroup V] (a b c d : V) : a-b-(c-d) = (a-c)-(b-d) := by abel
  rw [he,he]
  simp only [inner_sub_left,inner_sub_right]
  ring

/-- The covariance of two tests is bounded by four times their L² product. -/
theorem covariance_bound {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |spinContractedCovariance μ f g| ≤
      4*(eLpNorm f 2 μ).toReal*(eLpNorm g 2 μ).toReal := by
  obtain ⟨hf₀,hfb⟩ := center_bound μ (by norm_num) hf
  obtain ⟨hg₀,hgb⟩ := center_bound μ (by norm_num) hg
  have h := abs_real_inner_le_norm (hf₀.toLp _) (hg₀.toLp _)
  rw [L2.inner_def] at h
  have he : (∫ z, inner ℝ (hf₀.toLp _ z) (hg₀.toLp _ z) ∂μ) =
      spinContractedCovariance μ f g := by
    unfold spinContractedCovariance
    apply integral_congr_ae
    filter_upwards [hf₀.coeFn_toLp,hg₀.coeFn_toLp] with z h₁ h₂
    rw [h₁,h₂]
  rw [he,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae hf₀.coeFn_toLp,
    eLpNorm_congr_ae hg₀.coeFn_toLp] at h
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hf.eLpNorm_ne_top) hfb
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hg.eLpNorm_ne_top) hgb
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at h₁ h₂
  exact h.trans ((mul_le_mul h₁ h₂ ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring))

private theorem covariance_integrable {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => inner ℝ (f z-∫ x, f x ∂μ) (g z-∫ x, g x ∂μ)) μ := by
  obtain ⟨hf₀,_⟩ := center_bound μ (by norm_num) hf
  obtain ⟨hg₀,_⟩ := center_bound μ (by norm_num) hg
  refine (L2.integrable_inner (hf₀.toLp _) (hg₀.toLp _)).congr ?_
  filter_upwards [hf₀.coeFn_toLp,hg₀.coeFn_toLp] with z h₁ h₂
  rw [h₁,h₂]

/-- A covariance changes by the two mixed terms containing the change of one test. -/
theorem covariance_difference {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g F G : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    spinContractedCovariance μ f g - spinContractedCovariance μ F G =
      spinContractedCovariance μ (f-F) g + spinContractedCovariance μ F (g-G) := by
  unfold spinContractedCovariance
  rw [← integral_sub (covariance_integrable μ hf hg) (covariance_integrable μ hF hG),
    ← integral_add (covariance_integrable μ (hf.sub hF) hg)
      (covariance_integrable μ hF (hg.sub hG))]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [Pi.sub_apply,integral_sub (hf.integrable (by norm_num)) (hF.integrable (by norm_num)),
    integral_sub (hg.integrable (by norm_num)) (hG.integrable (by norm_num))]
  have he {V : Type} [AddCommGroup V] (a b c d : V) : a-b-(c-d) = (a-c)-(b-d) := by abel
  rw [he,he]
  simp only [inner_sub_left,inner_sub_right]
  ring

/-- Two covariance arguments of L² norm at most K, changed by at most ε
in L², produce an error of at most 8 K ε. -/
theorem covariance_change_norm {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g F G : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hgK : eLpNorm g 2 μ ≤ ENNReal.ofReal K)
    (hFK : eLpNorm F 2 μ ≤ ENNReal.ofReal K)
    (hfε : eLpNorm (f-F) 2 μ ≤ ENNReal.ofReal ε)
    (hgε : eLpNorm (g-G) 2 μ ≤ ENNReal.ofReal ε) :
    |spinContractedCovariance μ f g - spinContractedCovariance μ F G| ≤ 8*K*ε := by
  rw [covariance_difference μ hf hg hF hG]
  have h (X Y : Ω → E) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hXa : eLpNorm X 2 μ ≤ ENNReal.ofReal a)
      (hYb : eLpNorm Y 2 μ ≤ ENNReal.ofReal b) :
      |spinContractedCovariance μ X Y| ≤ 4*a*b := by
    have hx := ENNReal.toReal_mono ENNReal.ofReal_ne_top hXa
    have hy := ENNReal.toReal_mono ENNReal.ofReal_ne_top hYb
    rw [ENNReal.toReal_ofReal ha] at hx
    rw [ENNReal.toReal_ofReal hb] at hy
    exact (covariance_bound μ hX hY).trans (by gcongr)
  exact (abs_add_le _ _).trans ((add_le_add (h _ _ (hf.sub hF) hg ε K hε hK hfε hgK)
    (h _ _ hF (hg.sub hG) K ε hK hε hFK hgε)).trans_eq (by ring))

/-- The three replacements in a contracted triple cost at most 24 K² ε. -/
theorem triple_change_norm {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g F G : Ω → E} {u U : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hF : MemLp F 4 μ) (hG : MemLp G 4 μ) (hu : MemLp u 2 μ) (hU : MemLp U 2 μ)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hgK : eLpNorm g 4 μ ≤ ENNReal.ofReal K)
    (hFK : eLpNorm F 4 μ ≤ ENNReal.ofReal K)
    (hGK : eLpNorm G 4 μ ≤ ENNReal.ofReal K)
    (huK : eLpNorm u 2 μ ≤ ENNReal.ofReal K)
    (hfε : eLpNorm (f-F) 4 μ ≤ ENNReal.ofReal ε)
    (hgε : eLpNorm (g-G) 4 μ ≤ ENNReal.ofReal ε)
    (huε : eLpNorm (u-U) 2 μ ≤ ENNReal.ofReal ε) :
    |spinContractedTriple μ f g u - spinContractedTriple μ F G U| ≤ 24*K^2*ε := by
  rw [triple_difference μ hf hg hF hG hu hU]
  have h (X Y : Ω → E) (Z : Ω → ℝ) (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ)
      (hZ : MemLp Z 2 μ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hXa : eLpNorm X 4 μ ≤ ENNReal.ofReal a) (hYb : eLpNorm Y 4 μ ≤ ENNReal.ofReal b)
      (hZc : eLpNorm Z 2 μ ≤ ENNReal.ofReal c) :
      |spinContractedTriple μ X Y Z| ≤ 8*a*b*c := by
    have hx := ENNReal.toReal_mono ENNReal.ofReal_ne_top hXa
    have hy := ENNReal.toReal_mono ENNReal.ofReal_ne_top hYb
    have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZc
    rw [ENNReal.toReal_ofReal ha] at hx
    rw [ENNReal.toReal_ofReal hb] at hy
    rw [ENNReal.toReal_ofReal hc] at hz
    exact (triple_bound μ hX hY hZ).trans (by gcongr)
  have h₁ := h _ _ _ (hf.sub hF) hg hu ε K K hε hK hK hfε hgK huK
  have h₂ := h _ _ _ hF (hg.sub hG) hu K ε K hK hε hK hFK hgε huK
  have h₃ := h _ _ _ hF hG (hu.sub hU) K K ε hK hK hε hFK hGK huε
  have H := add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃
  exact (abs_add_le _ _).trans (H.trans_eq (by ring))

end SigmaModel.SpinSameAncestor
