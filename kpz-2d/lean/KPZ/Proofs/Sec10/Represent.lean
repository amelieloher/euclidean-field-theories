module

public import KPZ.Proofs.Sec10.Represent.Congr
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Mass.Representation
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec08.StationaryRemoval
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Representation of the smoothed stationary height

The common free heat normalization cancels in the removal ratio. For the
removed mass, split at time one as in Section 10.3.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open HeightHeat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}

private theorem unnormalize (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsRegularWhiteNoise l ξ P) {J : Set ℝ} (hJ : MeasurableSet J)
    {T : ℝ} (hT : 0 < T) (h : Height) (y : Plane) (ω : Ω)
    (ν : Kernel Ω (Plane × Plane))
    (hν : ν ω = (maximiser T h y).prod (Measure.dirac y)) :
    ENNReal.ofReal (Real.exp (smoothedHeight T h y)) * pathMass η d v ξ J 0 T ν 1 ω =
      ∫⁻ a, transitionKernel η d v ξ J 0 T a y ω * ENNReal.ofReal (Real.exp (h a)) := by
  have hm := Measurability.measurable_inner η hd hv hl hξ.measurable_uncurry hJ 0 T
    (measurable_const (a := (1 : ℝ≥0∞)))
  have hmω : Measurable (fun z : Plane × Plane =>
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ Icc 0 T) X ω) ∂bridge 0 T z.1 z.2) := by
    have hs := hm.comp (measurable_id.prodMk (measurable_const (a := ω)))
    change Measurable (fun z : Plane × Plane =>
      ∫⁻ X, 1 * ENNReal.ofReal (weight η d v ξ (J ∩ Icc 0 T) X ω) ∂bridge 0 T z.1 z.2) at hs
    simpa only [one_mul] using hs
  rw [← mass_eq_pathMass, mass, hν, lintegral_prod _ hmω.aemeasurable]
  simp_rw [lintegral_dirac]
  have hmy : Measurable (fun a =>
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ Icc 0 T) X ω) ∂bridge 0 T a y) :=
    hmω.comp (measurable_id.prodMk (measurable_const (a := y)))
  rw [maximiser, lintegral_withDensity_eq_lintegral_mul _ (by unfold heatKernel; fun_prop) hmy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun a => ?_
  simp only [Pi.mul_apply, transitionKernel, sub_eq_add_neg, neg_zero, add_zero, Real.exp_add,
    ENNReal.ofReal_mul (kernel_pos hT _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [show Real.exp (-smoothedHeight T h y) = (Real.exp (smoothedHeight T h y))⁻¹
    from Real.exp_neg _, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  rw [show ∀ A B C D : ℝ≥0∞, A * (B * (C * A⁻¹) * D) = (A * A⁻¹) * (B * D * C)
    from fun _ _ _ _ => by ac_rfl,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top,
    one_mul]

private theorem removed_transition (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsRegularWhiteNoise l ξ P) {t : ℝ} (ht : 2 ≤ t) (ω : Ω) (a y : Plane) :
    transitionKernel η d v ξ (Icc 0 t \ Icc 0 2) 0 (t + 1) a y ω =
      ∫⁻ x, ENNReal.ofReal (heatKernel 1 (x - a)) *
        (ENNReal.ofReal (heatKernel t (y - x)) * twoEndedMass η d v ξ 1 (t + 1) x y ω) := by
  have ht0 : 0 < t := by linarith
  have hT : 0 < t + 1 := by linarith
  have hcut : (1 : ℝ) < t + 1 := by linarith
  have hactive : Icc (0 : ℝ) t \ Icc 0 2 = Ioc 2 t := by
    ext r
    simp only [Set.mem_sdiff, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨hr, hrt⟩, h⟩
      exact ⟨lt_of_not_ge (fun h₂ => h ⟨hr, h₂⟩), hrt⟩
    · rintro ⟨hr, hrt⟩
      exact ⟨⟨by linarith, hrt⟩, fun h => (not_le_of_gt hr) h.2⟩
  have hsub : Icc (2 : ℝ) t ⊆ Icc 1 (t + 1) := Icc_subset_Icc (by norm_num) (by linarith)
  have hsub₀ : Ioc (2 : ℝ) t ⊆ Icc 0 (t + 1) :=
    Ioc_subset_Icc_self.trans (hsub.trans (Icc_subset_Icc_left (by norm_num)))
  let W : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ (Icc 2 t) X ω)
  have hW : Measurable W := (Measurability.measurable_weight_path η hd hv hl
    hξ.measurable_uncurry measurableSet_Icc (Metric.isBounded_Icc _ _) ω).ennreal_ofReal
  have hsplit := bridgeSplit 0 1 (t + 1) zero_lt_one hcut a y (fun _ => 1) W
    measurable_const hW
  simp only [W, one_mul, lintegral_one, measure_univ, sub_zero, add_sub_cancel_right,
    Additivity.weight_clamp η hsub] at hsplit
  unfold transitionKernel
  rw [hactive, inter_eq_left.mpr hsub₀, sub_zero]
  simp_rw [Additivity.weight_eq_of_ae η hd hv hl measurableSet_Ioc measurableSet_Icc
    (Metric.isBounded_Ioc _ _).measure_lt_top (Metric.isBounded_Icc _ _).measure_lt_top
    Ioc_ae_eq_Icc]
  rw [hsplit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have hJ : Icc (1 + 1 : ℝ) (t + 1 - 1) ∩ Icc 1 (t + 1) = Icc 2 t := by
    rw [add_sub_cancel_right, show (1 + 1 : ℝ) = 2 by norm_num, inter_eq_left.mpr hsub]
  rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac, hJ]
  let k := heatKernel (t + 1) (y - a)
  let k₁ := heatKernel 1 (x - a)
  let k₂ := heatKernel t (y - x)
  let m := ∫⁻ X, W X ∂bridge 1 (t + 1) x y
  change ENNReal.ofReal k * (ENNReal.ofReal (k₁ * k₂ / k) * m) =
    ENNReal.ofReal k₁ * (ENNReal.ofReal k₂ * m)
  have hk : 0 < k := kernel_pos hT _
  have hk₁ : 0 < k₁ := kernel_pos zero_lt_one _
  have hcancel : k * (k₁ * k₂ / k) = k₁ * k₂ := by
    rw [mul_comm k, div_mul_cancel₀ _ hk.ne']
  rw [← mul_assoc, ← ENNReal.ofReal_mul hk.le, hcancel, ENNReal.ofReal_mul hk₁.le, mul_assoc]

private theorem removed_integral (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsRegularWhiteNoise l ξ P) {t : ℝ} (ht : 2 ≤ t)
    (h : Height) (hb : ∃ C : ℝ, ∀ a, |h a| ≤ C) (y : Plane) (ω : Ω)
    (hmass : ∀ x, twoEndedMass η d v ξ 1 (t + 1) x y ω =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 1 (t + 1) x y ω)))
    (hcont : Continuous fun x => twoEndedHeight η d v ξ 1 (t + 1) x y ω) :
    (∫⁻ a, transitionKernel η d v ξ (Icc 0 t \ Icc 0 2) 0 (t + 1) a y ω *
        ENNReal.ofReal (Real.exp (h a))) =
      ∫⁻ x, ENNReal.ofReal (heatKernel t (y - x) *
        Real.exp (smoothedHeight 1 h x + twoEndedHeight η d v ξ 1 (t + 1) x y ω)) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨C, hC⟩ := hb
  have hu (a : Plane) : h a ≤ C := (le_abs_self _).trans (hC a)
  let B (x : Plane) := ENNReal.ofReal (heatKernel t (y - x)) *
    ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 1 (t + 1) x y ω))
  have hB : Measurable B := by
    unfold B heatKernel
    fun_prop
  let A (a x : Plane) := ENNReal.ofReal (heatKernel 1 (x - a) * Real.exp (h a))
  have hA : Measurable (Function.uncurry A) := by
    unfold A Function.uncurry heatKernel
    fun_prop
  have hswap : Measurable (fun p : Plane × Plane => A p.1 p.2 * B p.2) :=
    hA.mul (hB.comp measurable_snd)
  simp_rw [removed_transition hd hv hl hξ ht ω, hmass,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ a, ∫⁻ x, A a x * B x := by
      refine lintegral_congr fun a => lintegral_congr fun x => ?_
      unfold A
      rw [ENNReal.ofReal_mul (kernel_pos zero_lt_one _).le]
      unfold B
      ac_rfl
    _ = ∫⁻ x, (∫⁻ a, A a x) * B x := by
      rw [lintegral_lintegral_swap hswap.aemeasurable]
      refine lintegral_congr fun x => ?_
      have hAx : Measurable (fun a => A a x) := by
        have hcomp := hA.comp (measurable_id.prodMk (measurable_const (a := x)))
        change Measurable (fun a => A a x) at hcomp
        exact hcomp
      exact lintegral_mul_const (B x) hAx
    _ = _ := by
      refine lintegral_congr fun x => ?_
      have he : (∫⁻ a, A a x) = ENNReal.ofReal (Real.exp (smoothedHeight 1 h x)) := by
        rw [smoothedHeight, Real.exp_log (average_pos zero_lt_one h.continuous.measurable hu x),
          ofReal_integral_eq_lintegral_ofReal
            (average_integrable zero_lt_one h.continuous.measurable hu x)
            (ae_of_all _ fun a => mul_nonneg (kernel_pos zero_lt_one _).le (Real.exp_pos _).le)]
      rw [he, Real.exp_add, ENNReal.ofReal_mul (kernel_pos ht0 _).le,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      unfold B
      ac_rfl

private theorem exp_log_rpow {z : ℝ≥0∞} (hz : 0 < z.toReal) (hzt : z ≠ ⊤) (q : ℝ) :
    ENNReal.ofReal (Real.exp (q * Real.log z.toReal)) = z ^ q := by
  rw [mul_comm, ← Real.rpow_def_of_pos hz, ← ENNReal.ofReal_rpow_of_pos hz, ENNReal.ofReal_toReal hzt]

private theorem log_mass_ratio {F S : ℝ} {M N : ℝ≥0∞} {f : Plane → ℝ}
    (hm : ENNReal.ofReal (Real.exp S) * M = ENNReal.ofReal (Real.exp F))
    (hn : ENNReal.ofReal (Real.exp S) * N = ∫⁻ x, ENNReal.ofReal (f x))
    (hN₀ : N ≠ 0) (hNtop : N ≠ ⊤) (hq : 0 < (M / N).toReal)
    (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) :
    Integrable f ∧ F = Real.log (∫ x, f x) + Real.log (M / N).toReal := by
  have hfint : Integrable f := (lintegral_ofReal_ne_top_iff_integrable
    hfm.aestronglyMeasurable (ae_of_all _ hf₀)).mp
    (hn ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNtop)
  refine ⟨hfint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ hf₀)] at hn
  have hmreal := congrArg ENNReal.toReal hm
  have hnreal := congrArg ENNReal.toReal hn
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (integral_nonneg hf₀)] at hmreal hnreal
  have hNpos := ENNReal.toReal_pos hN₀ hNtop
  have hIpos : 0 < ∫ x, f x := hnreal ▸ mul_pos (Real.exp_pos _) hNpos
  have hexp : Real.exp F = (∫ x, f x) * (M / N).toReal := by
    rw [← hmreal, ← hnreal, ENNReal.toReal_div, mul_assoc]
    congr 1
    field_simp
  have hlog := congrArg Real.log hexp
  rwa [Real.log_exp, Real.log_mul hIpos.ne' hq.ne'] at hlog

public theorem stationaryRepresentation : StationaryRepresentation.Stmt := by
  intro η Cw hCw p hp
  obtain ⟨C, hC, hrem⟩ := KPZ.removal_partStationary η Cw hCw p hp
  refine ⟨C, hC, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ d v hw μ hμ H₀ hH₀ hmap hind t ht y
  have ht0 : 0 < t := by linarith
  have hT : 0 < t + 1 := by linarith
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hl₁ : (1 : ℝ≥0∞) ≤ l := (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl₈
  have hdl : ENNReal.ofReal d ≤ l := calc
    ENNReal.ofReal d ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hw.d_le_one
    _ = 1 := ENNReal.ofReal_one
    _ ≤ l := hl₁
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hsupp := StationaryProof.start_support hl hlt hμ hH₀ hmap
  have hper := hsupp.mono fun _ h => h.1
  have hc : P.map (fun ω => center l (H₀ ω)) = μ := by
    rw [← hmap]
    apply Measure.map_congr
    filter_upwards [hsupp] with ω hω
    simp [center, hω.2]
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 (t + 1) hT l hl hlt y
  let ν := (κ ×ₖ Kernel.const Height (Measure.dirac y)).comap H₀ hH₀
  have hν : ∀ᵐ ω ∂P, ν ω = (maximiser (t + 1) (H₀ ω) y).prod (Measure.dirac y) := by
    filter_upwards [hper] with ω hω
    simp only [ν, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply, hκeq _ hω]
  let I := Icc (0 : ℝ) t
  let J := I \ Icc 0 2
  have hJ : MeasurableSet J := measurableSet_Icc.diff measurableSet_Icc
  let M := pathMass η d v ξ I 0 (t + 1) ν 1
  let N := pathMass η d v ξ J 0 (t + 1) ν 1
  let Q (ω : Ω) := M ω / N ω
  obtain ⟨hfinite, hmoment⟩ := hrem d v hw.toWindow l hl₈ hdl hlt Ω P ξ hξ μ hμ
    H₀ hH₀ hper hc hind t 1 2 zero_lt_two ht le_rfl le_rfl y I measurableSet_Icc
    Subset.rfl ν inferInstance hν 1 (Or.inl rfl)
  change (∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤ ∧ N ω ≠ 0 ∧ N ω ≠ ⊤) at hfinite
  change (∫⁻ ω, Q ω ^ (2 : ℝ) + Q ω ^ (-p) ∂P) ≤ ENNReal.ofReal C at hmoment
  have hMm : Measurable M := Measurability.measurable_pathMass η hd hv hl hξ.measurable_uncurry
    measurableSet_Icc 0 (t + 1) ν measurable_const
  have hNm : Measurable N := Measurability.measurable_pathMass η hd hv hl hξ.measurable_uncurry
    hJ 0 (t + 1) ν measurable_const
  have hQ : ∀ᵐ ω ∂P, 0 < (Q ω).toReal ∧ Q ω ≠ ⊤ := by
    filter_upwards [hfinite] with ω ⟨hM₀, hMtop, hN₀, hNtop⟩
    refine ⟨?_, ENNReal.div_ne_top hMtop hN₀⟩
    change 0 < (M ω / N ω).toReal
    rw [ENNReal.toReal_div]
    exact div_pos (ENNReal.toReal_pos hM₀ hMtop) (ENNReal.toReal_pos hN₀ hNtop)
  let R (ω : Ω) := Real.log (Q ω).toReal
  refine ⟨R, ((hMm.div hNm).ennreal_toReal.log).aemeasurable, ?_, ?_⟩
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hmoment
    filter_upwards [hQ] with ω ⟨hω, hωt⟩
    dsimp only [R]
    rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      exp_log_rpow hω hωt, exp_log_rpow hω hωt]
  have hflow := FlowMassProof.ae_smoothed_flow_exp (η := η) flowBasic hd hv hdl hlt hξ
    ht0 zero_lt_one y
  obtain ⟨hend, _, _, hcont⟩ := twoEndedConvex η d v l hd hv hdl Ω P ξ
    hξ.toIsWhiteNoise 1 (t + 1) (by linarith)
  filter_upwards [hper, hν, hfinite, hflow, hend, hQ] with ω hω hνω hfin hfw he hq
  let h := H₀ ω
  let f (x : Plane) := heatKernel t (y - x) *
    Real.exp (smoothedHeight 1 h x + twoEndedHeight η d v ξ 1 (t + 1) x y ω)
  change Integrable f ∧ _ = Real.log (∫ x, f x) + R ω
  have hb := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hω
  have hpair : Continuous (fun x : Plane => (x, y)) := continuous_id.prodMk continuous_const
  have hcend := (hcont ω).comp' hpair
  change Continuous (fun x => twoEndedHeight η d v ξ 1 (t + 1) x y ω) at hcend
  have hm := (unnormalize (η := η) hd hv hl hξ (J := I) measurableSet_Icc hT h y ω ν hνω).trans (hfw h hω)
  have hn := (unnormalize (η := η) hd hv hl hξ hJ hT h y ω ν hνω).trans
    (removed_integral hd hv hl hξ ht h hb y ω (fun x => he x y) hcend)
  change _ * N ω = ∫⁻ x, ENNReal.ofReal (f x) at hn
  have hsmooth := (smoothedHeightCalculus h hb 1 zero_lt_one).2.1.continuous
  have hfcont : Continuous f := by
    unfold f heatKernel
    fun_prop
  have hfnonneg : ∀ x, 0 ≤ f x := fun x =>
    mul_nonneg (kernel_pos ht0 _).le (Real.exp_pos _).le
  exact log_mass_ratio hm hn hfin.2.2.1 hfin.2.2.2 hq.1 hfcont.measurable hfnonneg

end KPZ.Foundations
