module

public import KPZ.Proofs.Sec10.Localisation.Gaussian
public import KPZ.Proofs.Sec10.Localisation.Free
import KPZ.Proofs.Foundations.ConditionalSplit
import KPZ.Proofs.Foundations.ConditionalSplit.Bridge
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec08.Resolvent.HeatKernel

/-! The displacement bound under the removed law, conditional on the
later endpoint. The bounds on the retained field enter through the
weighted perturbation in Step 2 of the proof of Proposition 10.5. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

open Foundations

private theorem normalized_density_congr {f : Plane → ℝ≥0∞}
    (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤) :
    (∫⁻ x, c * f x)⁻¹ • (volume.withDensity fun x => c * f x) =
      (∫⁻ x, f x)⁻¹ • volume.withDensity f := by
  ext E hE
  simp only [Measure.smul_apply, withDensity_apply _ hE]
  rw [lintegral_const_mul c hf, lintegral_const_mul c hf,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hct)]
  change (c⁻¹ * (∫⁻ x, f x)⁻¹) * (c * ∫⁻ x in E, f x) =
    (∫⁻ x, f x)⁻¹ * ∫⁻ x in E, f x
  rw [show ∀ x y z : ℝ≥0∞, (x⁻¹ * y) * (x * z) = (x⁻¹ * x) * (y * z) from
    fun _ _ _ => by ac_rfl, ENNReal.inv_mul_cancel hc hct, one_mul]

private theorem far_from_later {r D : ℝ} (hr : 0 < r) (hD : 4 ≤ D)
    {x y z : Plane} (hy : ‖y - z‖ ≤ r) (hx : (D - 1) * r < ‖x - z‖) :
    D / 2 * r < ‖y - x‖ := by
  have ht := norm_add_le (x - y) (y - z)
  rw [sub_add_sub_cancel, norm_sub_rev x y] at ht
  have h := mul_le_mul_of_nonneg_right (show D / 2 ≤ D - 2 by linarith) hr.le
  nlinarith only [ht, h, hx, hy]

private theorem one_le_power_ratio {z D p : ℝ} (hD : 0 < D) (h : D ≤ z) (hp : 0 < p) :
    1 ≤ z ^ p * D ^ (-p) := by
  rw [Real.rpow_neg hD.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hD _)]
  exact Real.rpow_le_rpow hD.le h hp.le

/-- Under the conditional density, a displacement from a later point inside the
disk is bounded using a perturbation uniform on that disk. -/
public theorem conditional_point_tail {h r A Z D p : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hrA : h * A ≤ r ^ 2)
    (hD : 0 < D) (hp : 0 < p) {y z : Plane} (hy : ‖y - z‖ ≤ r)
    {g : Plane → ℝ} (hg : Measurable g)
    (hbound : ∀ x, |g x| ≤ A * Z * (1 + ‖y - x‖ / r) ^ (9 / 10 : ℝ)) :
    let f := fun x => ENNReal.ofReal (heatKernel h (y - x) * Real.exp (g x))
    let L := (∫⁻ x, f x)⁻¹ • volume.withDensity f
    L {x | (D - 1) * r < ‖x - z‖} ≤
      ENNReal.ofReal ((2 * (32 * p) ^ p + (4096 * Z) ^ p) * D ^ (-p)) := by
  intro f L
  by_cases he : 4096 * Z ≤ D
  · have hb := perturbed_heat_tail hh hr hA hZ hrA
      (L := D / 2) (by linarith) y g hg hbound
    have hsub : {x : Plane | (D - 1) * r < ‖x - z‖} ⊆ {x | D / 2 * r < ‖y - x‖} :=
      fun x hx => far_from_later hr (by linarith) hy hx
    refine (measure_mono hsub).trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    have hg' := gaussian_power_bound (a := 1 / 32) (by norm_num) (M := D) (by linarith) hp
    rw [show p / (1 / 32) = 32 * p by ring] at hg'
    rw [show (D / 2) ^ 2 / 8 = 1 / 32 * D ^ 2 by ring]
    calc
      _ ≤ 2 * ((32 * p) ^ p * D ^ (-p)) := mul_le_mul_of_nonneg_left hg' (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hJ : L univ ≤ 1 := by
    change ((∫⁻ x, f x)⁻¹ • volume.withDensity f) univ ≤ 1
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_le_one _
  refine (measure_mono (subset_univ _)).trans (hJ.trans ?_)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    ((one_le_power_ratio hD (le_of_not_ge he) hp).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)))

/-- The box and stationary profiles bound the exponent seen from the later point. -/
public theorem combine_perturbations {a x k : ℝ} {r : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hk : 0 ≤ k) (hr : 0 < r) {w y z : Plane} (hy : ‖y - z‖ ≤ r)
    {f g : ℝ} (hf : |f| ≤ a * x * (1 + ‖w - z‖ / r) ^ (9 / 10 : ℝ))
    (hg : |g| ≤ a * k * (1 + (‖w - z‖ + ‖y - z‖) / r) ^ (9 / 10 : ℝ)) :
    |f + g| ≤ a * (1 + 3 * x + 3 * k) * (1 + ‖y - w‖ / r) ^ (9 / 10 : ℝ) := by
  let v := 1 + ‖y - w‖ / r
  have hv : 1 ≤ v := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hr.le)
  have ht := norm_add_le (w - y) (y - z)
  rw [sub_add_sub_cancel, norm_sub_rev w y] at ht
  have hw : 1 + (‖w - z‖ + ‖y - z‖) / r ≤ 3 * v := by
    have hh := (div_le_div_iff_of_pos_right hr).2
      (show ‖w - z‖ + ‖y - z‖ ≤ ‖y - w‖ + 2 * r by linarith)
    rw [add_div ‖y - w‖, mul_div_cancel_right₀ _ hr.ne'] at hh
    dsimp only [v]
    linarith only [hh, div_nonneg (norm_nonneg (y - w)) hr.le]
  have hp : (3 * v) ^ (9 / 10 : ℝ) ≤ 3 * v ^ (9 / 10 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hv)]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (9 / 10 : ℝ) ≤ 1))) (by positivity)
  have hg' := (Real.rpow_le_rpow (by positivity) hw (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hp
  have hw' : 1 + ‖w - z‖ / r ≤ 3 * v := by
    refine le_trans ?_ hw
    exact add_le_add_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg (y - z))) hr.le) 1
  have hf' := (Real.rpow_le_rpow (by positivity) hw' (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hp
  refine (abs_add_le ..).trans ((add_le_add
    (hf.trans (mul_le_mul_of_nonneg_left hf' (mul_nonneg ha hx)))
    (hg.trans (mul_le_mul_of_nonneg_left hg' (mul_nonneg ha hk)))).trans ?_)
  nlinarith only [mul_nonneg ha (show 0 ≤ v ^ (9 / 10 : ℝ) from Real.rpow_nonneg (by positivity) _)]

private theorem form_density {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {l : ℝ≥0∞}
    {d v a a' : ℝ} {ξ : NoiseSpace l → Ω → ℝ} {ω : Ω} {H : Height} {x y : Plane}
    (ht : a + 2 ≤ a')
    (hm : ∀ x y, twoEndedMass η d v ξ a a' x y ω =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ a a' x y ω)))
    (b : ℝ) :
    ENNReal.ofReal (Real.exp (smoothedHeight 1 H x)) *
        transitionKernel η d v ξ (Icc (a + 1) (a' - 1)) a a' x y ω =
      ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (heatKernel (a' - a) (y - x) *
        Real.exp (smoothedHeight 1 H x + twoEndedHeight η d v ξ a a' x y ω - b)) := by
  have he : transitionKernel η d v ξ (Icc (a + 1) (a' - 1)) a a' x y ω =
      ENNReal.ofReal (heatKernel (a' - a) (y - x)) * twoEndedMass η d v ξ a a' x y ω := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    rfl
  have hheat := resolvent_heatKernel_nonneg (show 0 ≤ a' - a by linarith) (y - x)
  rw [he, hm, ← ENNReal.ofReal_mul hheat, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [Real.exp_sub, Real.exp_add]
  field_simp [Real.exp_ne_zero b]

/-- Integrate the conditional power bound over the retained field. The first
marginal of the removed sampled law is unchanged by the path tilt. -/
public theorem conditional_removed_edge {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} (hlt : l < ⊤)
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {s a a' t b r A p D : ℝ} (hs : s < a - 1) (ha : a + 2 ≤ a') (hat : a' ≤ t) (hb : 0 < b)
    (hr : 0 < r) (hA : 1 ≤ A) (hrA : (a' - a) * A ≤ r ^ 2)
    (hp : 0 < p) (hD : 0 < D) (y z : Plane)
    {H : Ω → Height} (hH : Measurable H) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (t + b - s) (H ω) y).prod (Measure.dirac y))
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (hZ₀ : ∀ ω, 0 ≤ Z ω) {B : ℝ} (hB : 0 ≤ B)
    (hZmom : (∫⁻ ω, ENNReal.ofReal ((4096 * Z ω) ^ p) ∂P) ≤ ENNReal.ofReal B)
    (hbound : ∀ᵐ ω ∂P, 1 ≤ Z ω ∧ ∃ c : ℝ, ∀ x y' : Plane, ‖y' - z‖ ≤ r →
      |smoothedHeight 1 (flow η d v ξ s (a - 1) (H ω) ω) x +
        twoEndedHeight η d v ξ a a' x y' ω - c| ≤
          A * Z ω * (1 + ‖y' - x‖ / r) ^ (9 / 10 : ℝ)) :
    let J := Icc s (a - 1) ∪ Icc (a + 1) (a' - 1) ∪ Icc a' t
    let L := sampledLaw η d v P ξ J s (t + b) ν
    (∀ᵐ ω ∂P, mass η d v ξ J s (t + b) ν ω ≠ 0 ∧ mass η d v ξ J s (t + b) ν ω ≠ ⊤) →
    L {q | D * r < ‖q.2 a - q.2 a'‖ ∧ ‖q.2 a' - z‖ ≤ r} ≤
      ENNReal.ofReal ((2 * (32 * p) ^ p + B) * D ^ (-p)) := by
  intro J L hmass
  let V := fun ω => flow η d v ξ s (a - 1) (H ω) ω
  let later (q : Ω × Path) := (q.1, q.2 a')
  let ρ (q : Ω × Plane) (x : Plane) :=
    ENNReal.ofReal (Real.exp (smoothedHeight 1 (V q.1) x)) *
      transitionKernel η d v ξ (Icc (a + 1) (a' - 1)) a a' x q.2 q.1
  let M (q : Ω × Plane) := ∫⁻ x, ρ q x
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hJ : MeasurableSet J := (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hmarg : L.map Prod.fst = P := by
    unfold L
    rw [sampledLaw_eq_pathSampledLaw]
    exact (pathMassMeasurability η d v l hd hv hdl Ω P ξ hξ s (t + b) (by linarith)
      J hJ ν inferInstance 1 measurable_one).2 (by simpa only [← mass_eq_pathMass] using hmass) |>.2.1
  have hlater : Measurable later := measurable_fst.prodMk
    ((ContinuousMap.measurable_eval a').comp measurable_snd)
  obtain ⟨_, κ, _, _, _, hκeq, hae, hsplit⟩ :=
    sampledLawRemovedSplit η l hlt Ω P ξ hξ d v hd hv hdl s a a' t b hs ha hat hb y H hH hper
      ν inferInstance hν
  have hκae : ∀ᵐ q ∂L.map later, 0 < M q ∧ M q < ⊤ :=
    hae.mono fun _ h => ⟨h.1, h.2.1⟩
  have hκM : ∀ᵐ q ∂L, 0 < M (later q) ∧ M (later q) < ⊤ :=
    ae_of_ae_map (f := later) hlater.aemeasurable hκae
  obtain ⟨hmassExp, _, _, hcont⟩ := twoEndedConvex η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise a a' ha
  let U : Set Plane := {x | (D - 1) * r < ‖x - z‖}
  let E : Set (Ω × Plane) := Prod.snd ⁻¹' Metric.closedBall z r
  have hU : MeasurableSet U := measurableSet_lt measurable_const (by fun_prop)
  have hE : MeasurableSet E := measurable_snd Metric.isClosed_closedBall.measurableSet
  have hsub : {q : Ω × Path | D * r < ‖q.2 a - q.2 a'‖ ∧ ‖q.2 a' - z‖ ≤ r} ⊆
      {q | later q ∈ E ∧ q.2 a ∈ U} := by
    rintro q ⟨hqa, hqar⟩
    refine ⟨Metric.mem_closedBall.2 (by rwa [dist_eq_norm]), ?_⟩
    have hh := norm_add_le (q.2 a - z) (z - q.2 a')
    rw [sub_add_sub_cancel, norm_sub_rev z (q.2 a')] at hh
    change (D - 1) * r < ‖q.2 a - z‖
    nlinarith only [hqa, hqar, hh]
  refine (measure_mono hsub).trans ?_
  have hsplit' : L {q | later q ∈ E ∧ q.2 a ∈ U} =
      ∫⁻ q in later ⁻¹' E, κ (later q) U ∂L := hsplit U E hU hE
  rw [hsplit']
  let Bd (ω : Ω) := ENNReal.ofReal ((2 * (32 * p) ^ p + (4096 * Z ω) ^ p) * D ^ (-p))
  have hBm : AEMeasurable Bd P := by
    exact ((((hZ.const_mul 4096).pow_const p).const_add (2 * (32 * p) ^ p)).mul_const _).ennreal_ofReal
  have hAE : ∀ᵐ q ∂L, (1 ≤ Z q.1 ∧ ∃ c : ℝ, ∀ x y' : Plane, ‖y' - z‖ ≤ r →
      |smoothedHeight 1 (V q.1) x + twoEndedHeight η d v ξ a a' x y' q.1 - c| ≤
        A * Z q.1 * (1 + ‖y' - x‖ / r) ^ (9 / 10 : ℝ)) ∧
      (∀ x y', twoEndedMass η d v ξ a a' x y' q.1 =
        ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ a a' x y' q.1))) :=
    ae_of_ae_map measurable_fst.aemeasurable (hmarg ▸ hbound.and hmassExp)
  have hle : ∀ᵐ q ∂L.restrict (later ⁻¹' E), κ (later q) U ≤ Bd q.1 := by
    filter_upwards [ae_restrict_of_ae (hAE.and hκM), ae_restrict_mem (hlater hE)]
      with q ⟨⟨⟨hZq, c, hc⟩, hmq⟩, hpos, htop⟩ hq
    have hy' : ‖q.2 a' - z‖ ≤ r := by simpa only [E, later, mem_preimage, Metric.mem_closedBall,
      dist_eq_norm] using hq
    let g (x : Plane) := smoothedHeight 1 (V q.1) x + twoEndedHeight η d v ξ a a' x (q.2 a') q.1 - c
    have hg₁ : Measurable (fun x : Plane => smoothedHeight 1 (V q.1) x) :=
      maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    have hg : Measurable g := (hg₁.add ((hcont q.1).measurable.comp
      (measurable_id.prodMk measurable_const))).sub_const c
    let f (x : Plane) := ENNReal.ofReal (heatKernel (a' - a) (q.2 a' - x) * Real.exp (g x))
    have hf : Measurable f := by
      have hh : Measurable (fun x : Plane => heatKernel (a' - a) (q.2 a' - x)) := by
        unfold heatKernel
        fun_prop
      exact (hh.mul hg.exp).ennreal_ofReal
    have hform : ρ (later q) = fun x => ENNReal.ofReal (Real.exp c) * f x :=
      funext fun _ => form_density ha hmq c
    have hκ' : κ (later q) = (M (later q))⁻¹ • volume.withDensity (ρ (later q)) :=
      hκeq (later q) hpos htop
    rw [hκ']
    change ((∫⁻ x, ρ (later q) x)⁻¹ • volume.withDensity (ρ (later q))) U ≤ _
    rw [hform, normalized_density_congr hf (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' ENNReal.ofReal_ne_top]
    exact conditional_point_tail (by linarith) hr hA hZq hrA hD hp hy' hg (fun x => hc x _ hy')
  have hlin := lintegral_mono' (Measure.restrict_le_self (μ := L) (s := later ⁻¹' E))
    (f := fun q : Ω × Path => Bd q.1) le_rfl
  refine (lintegral_mono_ae hle).trans (hlin.trans ?_)
  rw [← lintegral_map' (hmarg ▸ hBm) measurable_fst.aemeasurable, hmarg]
  have hfn : AEMeasurable (fun ω => ENNReal.ofReal ((4096 * Z ω) ^ p)) P :=
    ((hZ.const_mul 4096).pow_const p).ennreal_ofReal
  have hBd (ω : Ω) : Bd ω = (ENNReal.ofReal (2 * (32 * p) ^ p) +
      ENNReal.ofReal ((4096 * Z ω) ^ p)) * ENNReal.ofReal (D ^ (-p)) := by
    dsimp only [Bd]
    rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_add (by positivity)
      (Real.rpow_nonneg (mul_nonneg (by norm_num) (hZ₀ ω)) _)]
  simp_rw [hBd]
  have hfadd : AEMeasurable (fun ω => ENNReal.ofReal (2 * (32 * p) ^ p) +
      ENNReal.ofReal ((4096 * Z ω) ^ p)) P := aemeasurable_const.add hfn
  rw [lintegral_mul_const'' _ hfadd,
    lintegral_add_left (measurable_const (a := ENNReal.ofReal (2 * (32 * p) ^ p))),
    lintegral_const, measure_univ, mul_one]
  refine (mul_le_mul_of_nonneg_right (add_le_add_right hZmom _) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) hB, ← ENNReal.ofReal_mul' (by positivity)]

end KPZ.LocalisationProof
