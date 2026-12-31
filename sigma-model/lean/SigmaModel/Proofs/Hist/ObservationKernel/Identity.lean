module

public import SigmaModel.Proofs.Hist.ObservationKernel.Reverse
public import SigmaModel.Defs.Hist.Omissions

/-!
# The omitted coarse laws followed by the reverse draw (P2:L1866–1890)

For `HistoryObservationKernel`: the omitted coarse law of the next energy, followed by the
retained reverse draw, is the omitted joint density of the step up to the ratio of the two
normalizers.  The joint law of the history theorem later shows that the ratio is one.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryObservationKernel

open CompactLaws FactorGuards

variable {n : ℕ} {g : Grid}

/-- The truncated energy guard places a configuration in the chart. -/
theorem mem_chart_of_ecut {R : ℕ} [NeZero R] (t : Tests) (ht : t.Valid)
    (h8 : 8 * t.T < t.τ ^ Compact.p) {q : Config (Site R R) n} (hq : Ecut t.rate q < 8 * t.T) :
    q ∈ chart t.τ := by
  intro e
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  by_contra! he
  have hpow := Real.rpow_le_rpow hτ.le he (by norm_num [Compact.p] : 0 ≤ Compact.p)
  linarith [chord_rpow_le_ecut t.rate q e]

/-- The product of the omitted cutoff factors vanishes unless all omitted cutoffs fail. -/
private theorem prod_omitted {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset ι)
    (χ : ι → ℝ) [Decidable (∀ y ∈ D, χ y < 1)] :
    (∏ y, if y ∈ D then (if χ y < 1 then 1 else 0) else χ y) =
      if ∀ y ∈ D, χ y < 1 then ∏ y ∈ Finset.univ \ D, χ y else 0 := by
  split_ifs with h
  · have he : (∏ y, if y ∈ D then (if χ y < 1 then 1 else 0) else χ y) =
        ∏ y, if y ∈ D then 1 else χ y :=
      Finset.prod_congr rfl fun y _ => by
        by_cases hy : y ∈ D
        · simp [hy, h y hy]
        · simp [hy]
    rw [he, Finset.prod_ite, Finset.prod_const_one, one_mul]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  · push Not at h
    obtain ⟨y, hy, hχ⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hy, not_lt.mpr hχ])

variable [LinearOrder g.TestLabel] (d : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ)
  (t : Tests) (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (θ : ℝ)
  (a : Allocation g)
  (ht : t.Valid) (h8 : 8 * t.T < t.τ ^ Compact.p)
  (hchart : d.chart = {r | r.1 ∈ chart t.τ})
  (houtput : d.output = {r | Ecut t.rate r.2 < 8 * t.T ∧
    ∀ x, residualChord r.1 (S r.2) x ≤ 2 * t.σ})
  (henergy : ∀ r ∈ d.chart, d.energy r = g.Aincoming φ t U r)
  (hrun : ∀ r ∈ d.output, r ∈ d.running)
  (hsub : d.output ⊆ d.chart)
  (hpass : ∀ j, ∀ r ∈ d.running, (d.rules j).pass r = a.pass φ t d.b θ r.1 r.2 (S r.2) j)
  (W : Config g.Y n → ℝ)

include ht hchart houtput henergy hrun hsub hpass in
/-- The pointwise identity between the omitted coarse density times the regular integrand and
the omitted joint density of the step. -/
private theorem density_identity (D : Finset g.Y) (q : Config g.X n) (V : Config g.Y n)
    (hV : V ∈ chart t.τ) (I : ℝ) (hI : I ≠ 0)
    (hW : Real.exp (-(d.b * θ) * W V) = I) (hZ : q ∈ chart t.τ → d.Z ∅ (q, V) ≠ 0)
    [Decidable (q ∈ chart t.τ)]
    [Decidable ((q, V) ∈ d.output ∩ {r | r.2 ∈ badOutput t D})] :
    (if q ∈ chart t.τ then
        omittedWeight t (d.b * θ) W D V * g.regularIntegrand φ t d.b U S (d.Z ∅) q V /
          (I * d.Z ∅ (q, V))
      else 0) =
      if (q, V) ∈ d.output ∩ {r | r.2 ∈ badOutput t D} then
        Real.exp (-d.b * d.energy (q, V)) *
          ∏ j ∈ Finset.univ \ observationCutoffLabels g D, (d.rules j).pass (q, V)
      else 0 := by
  classical
  have hmem : (q, V) ∈ d.output ∩ {r | r.2 ∈ badOutput t D} ↔
      (Ecut t.rate V < 8 * t.T ∧ ∀ x, residualChord q (S V) x ≤ 2 * t.σ) ∧
        ∀ y ∈ D, t.χ V y < 1 := by
    rw [houtput]
    rfl
  by_cases hq : q ∈ chart t.τ
  swap
  · rw [ite_eq_right hq, ite_eq_right]
    intro h
    have hc := hsub h.1
    rw [hchart] at hc
    exact hq hc
  rw [ite_eq_left hq]
  by_cases hE : Ecut t.rate V < 8 * t.T
  swap
  · rw [ite_eq_right (fun h => hE (hmem.mp h).1.1),
      show omittedWeight t (d.b * θ) W D V = 0 by
        rw [omittedWeight, ite_eq_right (mt And.right hE)], zero_mul, zero_div]
  have hω : omittedWeight t (d.b * θ) W D V =
      I * Real.exp (-(d.b * θ) * t.V V) *
        (if ∀ y ∈ D, t.χ V y < 1 then ∏ y ∈ Finset.univ \ D, t.χ V y else 0) := by
    rw [omittedWeight, ite_eq_left ⟨hV, hE⟩, ← hW, ← Real.exp_add,
      ← prod_omitted D (t.χ V), ← mul_add]
  by_cases hD : ∀ y ∈ D, t.χ V y < 1
  swap
  · rw [ite_eq_right (fun h => hD (hmem.mp h).2), hω, ite_eq_right hD, mul_zero, zero_mul,
      zero_div]
  by_cases hres : ∀ x, residualChord q (S V) x ≤ 2 * t.σ
  swap
  · rw [ite_eq_right (fun h => hres (hmem.mp h).1.2)]
    have h0 : ∏ x, t.ξ (residualChord q (S V) x) = 0 := by
      push Not at hres
      obtain ⟨x, hx⟩ := hres
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      by_contra h
      exact hx.not_ge (residual_le_of_xi_ne_zero t ht.2.2.2.2.2.2.2.2.2.2.1 h)
    rw [Grid.regularIntegrand, h0, mul_zero, mul_zero, zero_div]
  have hout : (q, V) ∈ d.output := by
    rw [houtput]
    exact ⟨hE, hres⟩
  have hch : (q, V) ∈ d.chart := by
    rw [hchart]
    exact hq
  rw [ite_eq_left (hmem.mpr ⟨⟨hE, hres⟩, hD⟩), hω, ite_eq_left hD,
    Finset.prod_congr rfl fun j _ => hpass j (q, V) (hrun _ hout),
    prod_pass_omit a φ t d.b θ q V (S V) D, henergy _ hch, Grid.regularIntegrand,
    Grid.Aincoming]
  have hZ' := hZ hq
  field_simp
  have he : Real.exp (-(d.b * θ * t.V V)) *
      Real.exp (-(d.b * (U q + g.Wzero φ q V + t.Dres q (S V)))) =
      Real.exp (-(d.b * (U q + t.V q + g.Wzero φ q V + g.Nzero φ t q V))) *
        Real.exp (-(d.b * (θ * t.V V + t.Dres q (S V) - t.V q - g.Nzero φ t q V))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linear_combination ((∏ y ∈ Finset.univ \ D, t.χ V y) *
    ∏ x, t.ξ (residualChord q (S V) x)) * he

variable [SFinite (d.weights ∅).reference]
  (hw : Measurable (Function.uncurry (d.weights ∅).weight))
  (hpassm : ∀ j, Measurable (d.rules j).pass) (henm : Measurable d.energy)
  (houtm : MeasurableSet d.output)
  (hZ1 : ∀ r ∈ d.chart, 1 ≤ d.Z ∅ r)
  (hIpos : ∀ V ∈ chart t.τ, 0 < g.regularFactor φ t d.b U S (d.Z ∅) V)
  (hi : ∀ V ∈ chart t.τ,
    IntegrableOn (fun q => g.regularIntegrand φ t d.b U S (d.Z ∅) q V) (chart t.τ)
      (productUnif g.X n))
  (hW : ∀ V ∈ chart t.τ,
    Real.exp (-(d.b * θ) * W V) = g.regularFactor φ t d.b U S (d.Z ∅) V)
  (hWm : ∀ D, Measurable (omittedWeight t (d.b * θ) W D))
  (hZc : 0 < compactZ t (d.b * θ) W)
  (hN : 0 < ∫ r, d.inWeight r ∂d.area)

include ht h8 hchart houtput henergy hrun hsub hpass hw hpassm henm houtm hZ1 hIpos hi hW hWm
  hZc hN in
/-- The omitted coarse law followed by the reverse draw is the omitted joint density, up to the
ratio of the incoming and outgoing normalizers. -/
theorem bind_omitted (D : Finset g.Y)
    (ham : AEMeasurable (g.reverseJoint φ t d.b U S (d.weights ∅))
      (omittedLaw t (d.b * θ) W D)) :
    (omittedLaw t (d.b * θ) W D).bind (g.reverseJoint φ t d.b U S (d.weights ∅)) =
      ENNReal.ofReal ((∫ r, d.inWeight r ∂d.area) / compactZ t (d.b * θ) W) •
        d.omittedJoint (observationCutoffLabels g D) {r | r.2 ∈ badOutput t D} := by
  classical
  have : SFinite (productUnif g.X n) := by unfold productUnif sphUnif normalize; infer_instance
  have : SFinite (productUnif g.Y n) := by unfold productUnif sphUnif normalize; infer_instance
  have hc : MeasurableSet (chart t.τ : Set (Config g.X n)) := (isOpen_chart t.τ).measurableSet
  set N := ∫ r, d.inWeight r ∂d.area with hNdef
  set Zc := compactZ t (d.b * θ) W with hZcdef
  have hbad : MeasurableSet {r : State g.X g.Y n | r.2 ∈ badOutput t D} := by
    have : {r : State g.X g.Y n | r.2 ∈ badOutput t D} =
        ⋂ y ∈ D, {r : State g.X g.Y n | t.χ r.2 y < 1} := by
      ext r
      simp [badOutput]
    rw [this]
    exact Finset.measurableSet_biInter _ fun y _ =>
      measurableSet_lt ((continuous_χ t y).measurable.comp measurable_snd) measurable_const
  set ρ : State g.X g.Y n × d.Collection → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (if z.1 ∈ d.output ∩ {r | r.2 ∈ badOutput t D} then
      Real.exp (-d.b * d.energy z.1) * d.weight ∅ z.1 z.2 *
        (∏ j ∈ Finset.univ \ observationCutoffLabels g D, (d.rules j).pass z.1) / N
    else 0) with hρ
  have hρm : Measurable ρ := by
    refine (Measurable.ite (measurable_fst (houtm.inter hbad)) ?_ measurable_const).ennreal_ofReal
    exact (((henm.comp measurable_fst).const_mul (-d.b)).exp.mul hw).mul
      (Finset.measurable_prod _ fun j _ => (hpassm j).comp measurable_fst) |>.div_const N
  ext A hA
  have hdens : AEMeasurable (fun V => ENNReal.ofReal (omittedWeight t (d.b * θ) W D V / Zc))
      (productUnif g.Y n) := ((hWm D).div_const _).ennreal_ofReal.aemeasurable
  have hrev : AEMeasurable (fun V => g.reverseJoint φ t d.b U S (d.weights ∅) V A)
      (omittedLaw t (d.b * θ) W D) :=
    (Measure.measurable_coe hA).comp_aemeasurable ham
  rw [Measure.bind_apply hA ham, omittedLaw, ← hZcdef,
    lintegral_withDensity_eq_lintegral_mul₀' hdens (by rwa [omittedLaw, ← hZcdef] at hrev),
    Measure.smul_apply, smul_eq_mul,
    show d.omittedJoint (observationCutoffLabels g D) {r | r.2 ∈ badOutput t D} =
      (d.area.prod (d.weights ∅).reference).withDensity ρ by
        unfold StepData.omittedJoint
        congr 1
        funext z
        simp only [hρ, ← hNdef]
        congr
        exact Subsingleton.elim _ _,
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hH : Measurable (A.indicator ρ) := hρm.indicator hA
  have hsplit : ∫⁻ z, A.indicator ρ z ∂d.area.prod (d.weights ∅).reference =
      ∫⁻ V, ∫⁻ q, ∫⁻ γ, A.indicator ρ ((q, V), γ) ∂(d.weights ∅).reference
        ∂productUnif g.X n ∂productUnif g.Y n := by
    have : SFinite d.area := by unfold StepData.area; infer_instance
    rw [lintegral_prod _ hH.aemeasurable]
    exact lintegral_prod_symm _ hH.lintegral_prod_right'.aemeasurable
  rw [hsplit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun V => ?_
  rw [Pi.mul_apply]
  by_cases hV : V ∈ chart t.τ
  swap
  · have h0 : omittedWeight t (d.b * θ) W D V = 0 := by
      rw [omittedWeight, ite_eq_right (mt And.left hV)]
    have hρ0 (q : Config g.X n) (γ : d.Collection) : A.indicator ρ ((q, V), γ) = 0 := by
      refine Set.indicator_apply_eq_zero.mpr fun _ => ?_
      have : (q, V) ∉ d.output ∩ {r | r.2 ∈ badOutput t D} := by
        intro h
        have h1 := h.1
        rw [houtput] at h1
        exact hV (mem_chart_of_ecut t ht h8 h1.1)
      simp only [hρ, ite_eq_right this, ENNReal.ofReal_zero]
    simp [h0, hρ0]
  have hrevV : g.reverseJoint φ t d.b U S (d.weights ∅) V A =
      ∫⁻ q in chart t.τ, ENNReal.ofReal (g.regularIntegrand φ t d.b U S (d.Z ∅) q V /
          g.regularFactor φ t d.b U S (d.Z ∅) V) *
        ∫⁻ γ, ENNReal.ofReal (d.weight ∅ (q, V) γ / d.Z ∅ (q, V)) *
          A.indicator 1 ((q, V), γ) ∂(d.weights ∅).reference ∂productUnif g.X n := by
    rw [← lintegral_indicator_one hA, lintegral_reverseJoint φ t d.b U S (d.weights ∅) hw V
      (hi V hV) (measurable_one.indicator hA)]
    refine setLIntegral_congr_fun hc fun q _ => ?_
    rw [lintegral_joint (d.weights ∅) hw (q, V) (measurable_one.indicator hA)]
    rfl
  rw [hrevV, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  have hZq (hq : q ∈ chart t.τ) : 1 ≤ d.Z ∅ (q, V) := hZ1 _ (by rw [hchart]; exact hq)
  have hid := density_identity d φ t U S θ a ht hchart houtput henergy hrun hsub hpass W D q V
    hV _ (hIpos V hV).ne' (hW V hV) fun hq => (zero_lt_one.trans_le (hZq hq)).ne'
  by_cases hq : q ∈ chart t.τ
  swap
  · have hρ0 (γ : d.Collection) : A.indicator ρ ((q, V), γ) = 0 := by
      refine Set.indicator_apply_eq_zero.mpr fun _ => ?_
      have : (q, V) ∉ d.output ∩ {r | r.2 ∈ badOutput t D} := by
        intro h
        have h1 := hsub h.1
        rw [hchart] at h1
        exact hq h1
      simp only [hρ, ite_eq_right this, ENNReal.ofReal_zero]
    simp [Set.indicator_of_notMem hq, hρ0]
  rw [Set.indicator_of_mem hq, ← mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun γ => ?_
  by_cases hγ : ((q, V), γ) ∈ A
  swap
  · simp [Set.indicator_of_notMem hγ]
  rw [Set.indicator_of_mem hγ, Set.indicator_of_mem hγ, Pi.one_apply, mul_one]
  have hω : 0 ≤ omittedWeight t (d.b * θ) W D V := by
    unfold omittedWeight
    split_ifs
    · refine mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun y _ => ?_)
      split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact (t.cut.bounds _).1
    · exact le_rfl
  have hch : (q, V) ∈ d.chart := by rw [hchart]; exact hq
  have hf : 0 ≤ g.regularIntegrand φ t d.b U S (d.Z ∅) q V := by
    unfold Grid.regularIntegrand
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (hZq hq)))
      (Finset.prod_nonneg fun x _ => ?_)
    unfold Tests.ξ
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  rw [← ENNReal.ofReal_mul (div_nonneg hω hZc.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hω hZc.le)
      (div_nonneg hf (hIpos V hV).le)), hρ]
  dsimp only
  rw [← ENNReal.ofReal_mul (div_nonneg hN.le hZc.le)]
  congr 1
  rw [ite_eq_left hq] at hid
  have hre (ω f I w Z : ℝ) : ω / Zc * (f / I) * (w / Z) = ω * f / (I * Z) * w / Zc := by ring
  rw [hre, hid]
  split_ifs
  · have hN0 : N ≠ 0 := hN.ne'
    field_simp
  · simp

end SigmaModel.HistoryObservationKernel
