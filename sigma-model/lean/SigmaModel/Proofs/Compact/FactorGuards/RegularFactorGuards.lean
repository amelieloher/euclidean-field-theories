module

public import SigmaModel.Statements.Compact.Laws
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import SigmaModel.Proofs.Compact.FactorGuards.MeasurableExtension
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# CompactRegularFactorGuards (P2:L923–924, L1876, L2481)
The closed residual support lies in the incoming chart. The regular factor
is positive, finite and defines a measurable family of probability measures.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel

open Compact FactorGuards

private theorem chart_open {R n : ℕ} [NeZero R] (t : ℝ) :
    IsOpen (chart t : Set (Config (Site R R) n)) := by
  rw [show (chart t : Set (Config (Site R R) n)) =
    ⋂ e : Bond R, {q : Config (Site R R) n | chord q e < t} by
      ext q; simp [chart]]
  apply isOpen_iInter_of_finite
  intro e
  unfold chord
  exact isOpen_lt (by fun_prop) continuous_const

private theorem wall_measurable (d : Tests) (hd : d.Valid) : Measurable d.ξ := by
  have hc : ContinuousOn (fun u => Real.exp (-d.wall u)) (Iio (2 * d.σ ^ 2)) :=
    (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn.neg).rexp
  have hm := measurable_indicator_of_continuousOn measurableSet_Iio hc
  have he : d.ξ = fun r =>
      (Iio (2 * d.σ ^ 2)).indicator (fun u => Real.exp (-d.wall u)) (r ^ 2 / 2) := by
    funext r
    simp [Tests.ξ, Set.indicator]
  rw [he]
  exact hm.comp (by fun_prop)

private theorem wall_bounds (d : Tests) (hd : d.Valid) (r : ℝ) :
    0 ≤ d.ξ r ∧ d.ξ r ≤ 1 := by
  unfold Tests.ξ
  split_ifs with h
  · refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
    have hσ : 0 < d.σ := hd.2.2.2.2.2.2.2.2.2.2.1
    have hmono := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h0 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hz : d.wall 0 = 0 := h0 0 (by positivity)
    have hle := hmono (mem_Iio.mpr (by positivity : (0 : ℝ) < 2 * d.σ ^ 2))
      (mem_Iio.mpr h) (by positivity : 0 ≤ r ^ 2 / 2)
    linarith
  · norm_num

private theorem wall_pos_iff (d : Tests) (hd : d.Valid) {r : ℝ} (hr : 0 ≤ r) :
    0 < d.ξ r ↔ r < 2 * d.σ := by
  have hσ : 0 < d.σ := hd.2.2.2.2.2.2.2.2.2.2.1
  have hsq : r ^ 2 / 2 < 2 * d.σ ^ 2 ↔ r < 2 * d.σ := by
    constructor
    · intro h
      by_contra! hn
      have := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * d.σ) hn 2
      nlinarith
    · intro h
      have := pow_lt_pow_left₀ h hr (by decide : 2 ≠ 0)
      nlinarith
  unfold Tests.ξ
  rw [← hsq]
  split_ifs with h <;> simp [Real.exp_pos, h]

private structure RegularInput where
  n : ℕ
  g : Grid
  d : Tests
  φ : ℝ → ℝ
  ρ : ℝ
  ρ' : ℝ
  b : ℝ
  U : Config g.X n → ℝ
  S : Config g.Y n → Config g.X n
  Z : Config g.X n × Config g.Y n → ℝ
  hn : 0 < n
  hd : d.Valid
  hρ' : ρ' ≤ d.τ
  hb : 0 < b
  hU : ContinuousOn U (chart d.τ)
  hS : ContinuousOn S (chart ρ)
  hZ : ContinuousOn Z (chart d.τ ×ˢ chart ρ)
  hZpos : ∀ q ∈ chart d.τ, ∀ V ∈ chart ρ, 1 ≤ Z (q, V)
  margin : ∀ V ∈ chart ρ, ∀ q : Config g.X n,
    (∀ x, residualChord q (S V) x ≤ 2 * d.σ) → q ∈ chart ρ'

namespace RegularInput

private abbrev Fine (F : RegularInput) := Config F.g.X F.n

private abbrev Coarse (F : RegularInput) :=
  (chart F.ρ : Set (Config F.g.Y F.n))

private abbrev fineChart (F : RegularInput) : Set F.Fine := chart F.d.τ

private noncomputable abbrev area (F : RegularInput) := productUnif F.g.X F.n

private noncomputable abbrev integrand (F : RegularInput) :=
  F.g.regularIntegrand F.φ F.d F.b F.U F.S F.Z

private noncomputable def weight (F : RegularInput) (q : F.Fine) (V : F.Coarse) : ℝ :=
  F.fineChart.indicator (fun q => F.integrand q V) q

private theorem chart_mem (F : RegularInput) {q : F.Fine} (h : q ∈ chart F.ρ') :
    q ∈ F.fineChart :=
  fun e => (h e).trans_le F.hρ'

private theorem continuous_residual (F : RegularInput) (x : F.g.X) :
    Continuous (fun z : F.Fine × F.Coarse => residualChord z.1 (F.S z.2) x) := by
  have hS : Continuous (fun V : F.Coarse => F.S V) :=
    continuousOn_iff_continuous_domRestrict.mp F.hS
  unfold residualChord
  exact (continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst) |>.sub
    (continuous_subtype_val.comp ((continuous_apply x).comp (hS.comp continuous_snd)))).norm

private theorem measurable_noise (F : RegularInput) (Y : F.g.Y) :
    Measurable (fun z : F.Fine × F.Coarse => F.g.noiseChord F.φ z.1 z.2 Y) := by
  have hm : Continuous (fun z : F.Fine × F.Coarse => F.g.mean F.φ z.1 Y) := by
    unfold Grid.mean
    apply continuous_finsetSum
    intro x _
    have hx : Continuous (fun z : F.Fine × F.Coarse => (z.1 x : Amb F.n)) :=
      continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    exact (continuous_const (y := F.g.Q F.φ Y x)).smul hx
  have hv : Continuous (fun z : F.Fine × F.Coarse => (z.2.val Y : Amb F.n)) :=
    continuous_subtype_val.comp
      ((continuous_apply Y).comp (continuous_subtype_val.comp continuous_snd))
  unfold Grid.noiseChord hat
  exact (hv.measurable.sub (hm.measurable.norm.inv.smul hm.measurable)).norm

private theorem measurable_weight (F : RegularInput) :
    Measurable (fun z : F.Fine × F.Coarse => F.weight z.1 z.2) := by
  let U₀ := F.fineChart.indicator F.U
  let Z₀ := (F.fineChart ×ˢ (chart F.ρ : Set (Config F.g.Y F.n))).indicator F.Z
  have hc : MeasurableSet F.fineChart := (chart_open F.d.τ).measurableSet
  have hU : Measurable (fun z : F.Fine × F.Coarse => U₀ z.1) :=
    (measurable_indicator_of_continuousOn hc F.hU).comp measurable_fst
  have hZ : Measurable (fun z : F.Fine × F.Coarse => Z₀ (z.1, z.2.val)) :=
    (measurable_indicator_of_continuousOn
      (hc.prod (chart_open F.ρ).measurableSet) F.hZ).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hW : Measurable (fun z : F.Fine × F.Coarse => F.g.Wzero F.φ z.1 z.2) := by
    unfold Grid.Wzero
    exact Finset.measurable_sum _ fun Y _ => ((F.measurable_noise Y).pow_const 2).div_const 2
  have hD : Measurable (fun z : F.Fine × F.Coarse => F.d.Dres z.1 (F.S z.2)) := by
    unfold Tests.Dres
    exact measurable_const.mul (Finset.measurable_sum _ fun x _ =>
      ((penalty_smooth F.d _).continuous.measurable).comp (F.continuous_residual x).measurable)
  have hP : Measurable (fun z : F.Fine × F.Coarse =>
      ∏ x, F.d.ξ (residualChord z.1 (F.S z.2) x)) :=
    Finset.measurable_prod _ fun x _ =>
      (wall_measurable F.d F.hd).comp (F.continuous_residual x).measurable
  have hm := (((measurable_const (a := -F.b)).mul ((hU.add hW).add hD)).exp.mul hZ).mul hP
  convert hm.indicator (hc.preimage measurable_fst) using 1
  funext z
  by_cases hz : z.1 ∈ F.fineChart
  · simp [weight, U₀, Z₀, Grid.regularIntegrand, hz]
  · simp [weight, hz]

private theorem weight_nonneg (F : RegularInput) (q : F.Fine) (V : F.Coarse) :
    0 ≤ F.weight q V := by
  by_cases hq : q ∈ F.fineChart
  · rw [weight, Set.indicator_of_mem hq]
    unfold integrand Grid.regularIntegrand
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (by linarith [F.hZpos q hq V V.property]))
      (Finset.prod_nonneg fun _ _ => (wall_bounds F.d F.hd _).1)
  · simp [weight, hq]

private theorem weight_pos_iff (F : RegularInput) (q : F.Fine) (V : F.Coarse) :
    0 < F.weight q V ↔ ∀ x, residualChord q (F.S V) x < 2 * F.d.σ := by
  constructor
  · intro hp
    have hq : q ∈ F.fineChart := by
      by_contra hq
      simp [weight, hq] at hp
    rw [weight, Set.indicator_of_mem hq] at hp
    unfold integrand Grid.regularIntegrand at hp
    have hprod : (∏ x, F.d.ξ (residualChord q (F.S V) x)) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hp
      exact lt_irrefl _ hp
    intro x
    have hn := Finset.prod_ne_zero_iff.mp hprod x (Finset.mem_univ _)
    have hpos := lt_of_le_of_ne (wall_bounds F.d F.hd (residualChord q (F.S V) x)).1 hn.symm
    exact (wall_pos_iff F.d F.hd (norm_nonneg _)).mp hpos
  · intro hr
    have hq := F.chart_mem (F.margin V V.property q (fun x => (hr x).le))
    rw [weight, Set.indicator_of_mem hq]
    unfold integrand Grid.regularIntegrand
    exact mul_pos (mul_pos (Real.exp_pos _) (by linarith [F.hZpos q hq V V.property]))
      (Finset.prod_pos fun x _ => (wall_pos_iff F.d F.hd (norm_nonneg _)).mpr (hr x))

private theorem weight_le (F : RegularInput) (q : F.Fine) (V : F.Coarse)
    (hq : q ∈ F.fineChart) :
    F.weight q V ≤ Real.exp (-F.b * F.U q) * F.Z (q, V) := by
  have hW : 0 ≤ F.g.Wzero F.φ q V := by
    unfold Grid.Wzero
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hD : 0 ≤ F.d.Dres q (F.S V) := by
    unfold Tests.Dres
    have hk : 0 < F.d.kpen := F.hd.2.1
    have hδ : 0 < F.d.δ := F.hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact mul_nonneg F.hd.2.2.1.le
      (Finset.sum_nonneg fun _ _ => penalty_nonneg F.d (mul_pos hk hδ))
  have hZ : 0 ≤ F.Z (q, V) := by linarith [F.hZpos q hq V V.property]
  rw [weight, Set.indicator_of_mem hq]
  unfold integrand Grid.regularIntegrand
  apply (mul_le_of_le_one_right (mul_nonneg (Real.exp_nonneg _) hZ) ?_).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ)
  · exact Finset.prod_le_one₀ (fun _ _ => (wall_bounds F.d F.hd _).1)
      (fun _ _ => (wall_bounds F.d F.hd _).2)
  · nlinarith [mul_nonneg F.hb.le hW, mul_nonneg F.hb.le hD]

private theorem weight_bounded (F : RegularInput) (V : F.Coarse) :
    ∃ M : ℝ, ∀ q : F.Fine, ‖F.weight q V‖ ≤ M := by
  let K : Set F.Fine := {q | ∀ x, residualChord q (F.S V) x ≤ 2 * F.d.σ}
  have hcont (x : F.g.X) : Continuous (fun q : F.Fine => residualChord q (F.S V) x) := by
    unfold residualChord
    have hx : Continuous (fun q : F.Fine => (q x : Amb F.n)) :=
      continuous_subtype_val.comp (continuous_apply x)
    exact (hx.sub continuous_const).norm
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    rw [show K = ⋂ x : F.g.X, {q | residualChord q (F.S V) x ≤ 2 * F.d.σ} by
      ext q; simp [K]]
    exact isClosed_iInter fun x => isClosed_le (hcont x) continuous_const
  have hKC : K ⊆ F.fineChart := fun q hq => F.chart_mem (F.margin V V.property q hq)
  have hUZ : ContinuousOn (fun q => Real.exp (-F.b * F.U q) * F.Z (q, V)) K := by
    have hU := F.hU.mono hKC
    have hZ : ContinuousOn (fun q => F.Z (q, V)) K :=
      F.hZ.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun q hq => ⟨hKC hq, V.property⟩)
    exact (continuousOn_const.mul hU).rexp.mul hZ
  obtain ⟨M, hM⟩ := hK.bddAbove_image hUZ
  refine ⟨max M 0, fun q => ?_⟩
  rw [Real.norm_of_nonneg (F.weight_nonneg q V)]
  by_cases hq : q ∈ K
  · exact (F.weight_le q V (hKC hq)).trans ((hM ⟨q, hq, rfl⟩).trans (le_max_left _ _))
  · have hz : F.weight q V = 0 := by
      apply le_antisymm _ (F.weight_nonneg q V)
      apply le_of_not_gt
      intro hp
      exact hq (fun x => ((F.weight_pos_iff q V).mp hp x).le)
    rw [hz]
    exact le_max_right _ _

private theorem area_probability (F : RegularInput) : IsProbabilityMeasure F.area := by
  have := isProbabilityMeasure_sphUnif F.hn
  unfold area productUnif
  infer_instance

private theorem measurable_section (F : RegularInput) (V : F.Coarse) :
    Measurable (fun q : F.Fine => F.weight q V) := by
  change Measurable ((fun z : F.Fine × F.Coarse => F.weight z.1 z.2) ∘ fun q => (q, V))
  exact F.measurable_weight.comp (measurable_id.prodMk measurable_const)

private theorem integrable_weight (F : RegularInput) (V : F.Coarse) :
    Integrable (fun q => F.weight q V) F.area := by
  have := F.area_probability
  obtain ⟨M, hM⟩ := F.weight_bounded V
  exact Integrable.of_bound (F.measurable_section V).aestronglyMeasurable M
    (ae_of_all F.area hM)

private theorem positive_weight_integral (F : RegularInput) (V : F.Coarse) :
    0 < ∫ q, F.weight q V ∂F.area := by
  let W : Set F.Fine := {q | ∀ x, residualChord q (F.S V) x < 2 * F.d.σ}
  have hW : IsOpen W := by
    rw [show W = ⋂ x : F.g.X, {q | residualChord q (F.S V) x < 2 * F.d.σ} by
      ext q; simp [W]]
    apply isOpen_iInter_of_finite
    intro x
    have hc : Continuous (fun q : F.Fine => (q x : Amb F.n)) :=
      continuous_subtype_val.comp (continuous_apply x)
    exact isOpen_lt (hc.sub continuous_const).norm continuous_const
  have hσ : 0 < F.d.σ := F.hd.2.2.2.2.2.2.2.2.2.2.1
  have hcenter : F.S V ∈ W := by
    intro x
    simp [residualChord, hσ]
  have hs : F.S V ∈ F.area.support := by
    rw [(Bg.SphereUniformSupport.proof F.n F.hn).2 (ι := F.g.X)]
    exact mem_univ _
  have hpos := (Measure.mem_support_iff_forall (F.S V)).mp hs W (hW.mem_nhds hcenter)
  apply (integral_pos_iff_support_of_nonneg (fun q => F.weight_nonneg q V)
    (F.integrable_weight V)).mpr
  exact lt_of_lt_of_le hpos (measure_mono fun q hq =>
    ((F.weight_pos_iff q V).mpr hq).ne')

private noncomputable abbrev factor (F : RegularInput) (V : F.Coarse) :=
  F.g.regularFactor F.φ F.d F.b F.U F.S F.Z V

private noncomputable abbrev conditional (F : RegularInput) (V : F.Coarse) :=
  F.g.conditionalFine F.φ F.d F.b F.U F.S F.Z V

private theorem factor_eq_integral (F : RegularInput) (V : F.Coarse) :
    F.factor V = ∫ q, F.weight q V ∂F.area := by
  unfold factor Grid.regularFactor weight
  rw [integral_indicator (chart_open F.d.τ).measurableSet]

private theorem integrable_integrand (F : RegularInput) (V : F.Coarse) :
    IntegrableOn (fun q => F.integrand q V) F.fineChart F.area :=
  (integrable_indicator_iff (chart_open F.d.τ).measurableSet).mp (F.integrable_weight V)

private theorem factor_pos (F : RegularInput) (V : F.Coarse) : 0 < F.factor V := by
  rw [F.factor_eq_integral]
  exact F.positive_weight_integral V

private theorem conditional_eq_density (F : RegularInput) (V : F.Coarse) :
    F.conditional V = F.area.withDensity (fun q => ENNReal.ofReal (F.weight q V / F.factor V)) := by
  unfold conditional Grid.conditionalFine
  rw [← withDensity_indicator (chart_open F.d.τ).measurableSet]
  congr 1
  funext q
  by_cases hq : q ∈ F.fineChart <;> simp [weight, hq, integrand, factor]

private theorem conditional_probability (F : RegularInput) (V : F.Coarse) :
    IsProbabilityMeasure (F.conditional V) := by
  rw [F.conditional_eq_density, isProbabilityMeasure_iff,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal ((F.integrable_weight V).div_const _)
    (ae_of_all _ fun q => div_nonneg (F.weight_nonneg q V) (F.factor_pos V).le)]
  rw [integral_div, ← F.factor_eq_integral, div_self (F.factor_pos V).ne',
    ENNReal.ofReal_one]

private theorem conditional_support (F : RegularInput) (V : F.Coarse) :
    ∀ᵐ q ∂F.conditional V, q ∈ chart F.ρ' ∧
      ∀ x, residualChord q (F.S V) x < 2 * F.d.σ := by
  rw [F.conditional_eq_density]
  apply (ae_withDensity_iff ((F.measurable_section V).div_const _).ennreal_ofReal).mpr
  refine ae_of_all _ fun q hq => ?_
  have hp : 0 < F.weight q V := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le] at hq
    exact (div_pos_iff.mp hq).resolve_right (by
      intro h; exact not_lt_of_ge (F.factor_pos V).le h.2) |>.1
  have hr := (F.weight_pos_iff q V).mp hp
  exact ⟨F.margin V V.property q (fun x => (hr x).le), hr⟩

private theorem measurable_factor (F : RegularInput) : Measurable F.factor := by
  have := F.area_probability
  have h := StronglyMeasurable.integral_prod_left (μ := F.area) (f := F.weight)
    F.measurable_weight.stronglyMeasurable
  have he : F.factor = fun V => ∫ q, F.weight q V ∂F.area :=
    funext F.factor_eq_integral
  rw [he]
  exact h.measurable

private theorem measurable_conditional (F : RegularInput) (A : Set F.Fine)
    (hA : MeasurableSet A) : Measurable (fun V => F.conditional V A) := by
  have := F.area_probability
  have hm : Measurable (fun z : F.Fine × F.Coarse =>
      ENNReal.ofReal (F.weight z.1 z.2 / F.factor z.2)) :=
    (F.measurable_weight.div (F.measurable_factor.comp measurable_snd)).ennreal_ofReal
  have he : (fun V => F.conditional V A) = fun V =>
      ∫⁻ q in A, ENNReal.ofReal (F.weight q V / F.factor V) ∂F.area := by
    funext V
    rw [F.conditional_eq_density, withDensity_apply _ hA]
  rw [he]
  exact hm.lintegral_prod_left' (μ := F.area.restrict A)

end RegularInput

theorem CompactRegularFactorGuards.proof : CompactRegularFactorGuards.Stmt := by
  intro n hn g φ d _ _ hd ρ ρ' _ hρ' b hb U S Z hU hS hZ hZpos hm
  let F : RegularInput :=
    ⟨n, g, d, φ, ρ, ρ', b, U, S, Z, by omega, hd, hρ', hb, hU, hS, hZ, hZpos,
      fun V hV q hq => (hm V hV q hq).1⟩
  refine ⟨?_, F.measurable_factor, F.measurable_conditional, ?_⟩
  · intro V hV
    let v : F.Coarse := ⟨V, hV⟩
    exact ⟨F.integrable_integrand v, F.factor_pos v, F.conditional_probability v,
      F.conditional_support v⟩
  · intro b' hb' V hV
    let v : F.Coarse := ⟨V, hV⟩
    unfold Grid.nextEnergy
    change Real.exp (-b' * (-Real.log (F.factor v) / b')) = F.factor v
    rw [show -b' * (-Real.log (F.factor v) / b') = Real.log (F.factor v) by
      field_simp]
    exact Real.exp_log (F.factor_pos v)

end SigmaModel
