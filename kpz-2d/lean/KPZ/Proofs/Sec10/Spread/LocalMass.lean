module

public import KPZ.Statements.Sec10.Localisation
public import KPZ.Statements.Foundations.Products
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Sampled
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Sec09a.LocalTest.TorusPacking
import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Sanity
import Mathlib.Probability.Kernel.Composition.Prod
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Localised bridge masses in the spread argument, Section 10.5. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Spread

open Foundations.Measurability

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

@[expose] public noncomputable def confined (t R : ℝ) (y : Plane) : Set Path :=
  {X | ∀ r ∈ Icc 0 t, X r ∈ Metric.closedBall y R}

public theorem measurableSet_confined (t R : ℝ) (y : Plane) : MeasurableSet (confined t R y) := by
  have he : confined t R y = ⋂ q ∈ Icc 0 t,
      (fun X : Path => X q) ⁻¹' Metric.closedBall y R := by
    ext X
    simp only [confined, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact (isClosed_iInter fun q => isClosed_iInter fun _ =>
    Metric.isClosed_closedBall.preimage (continuous_eval.comp
      (continuous_id.prodMk continuous_const))).measurableSet

public theorem mass_as_exp (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {t : ℝ} (ht : 0 < t)
    {H : Ω → Height} (hH : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) (y : Plane)
    (ν : Kernel Ω (Plane × Plane))
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (t + 1) (H ω) y).prod (Measure.dirac y)) :
    ∀ᵐ ω ∂P, mass η d v ξ (Icc 0 t) 0 (t + 1) ν ω =
      ENNReal.ofReal (Real.exp (smoothedHeight 1 (flow η d v ξ 0 t (H ω) ω) y -
        smoothedHeight (t + 1) (H ω) y)) := by
  have h := Foundations.flowMass η d v l hd hv hdl hlt Ω P ξ hξ 0 t 1 ht one_pos y
  have hp := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).2.2.1
  filter_upwards [h, hH, hν, hp] with ω hω hHp hνp hper
  have h := hω (H ω) hHp (fun _ => 1) measurable_const
  have := (Foundations.smoothedHeightCalculus _ (KPZ.Foundations.Tools.bounded_of_periodic
    ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hlt (h := _) (hper _ hHp).1) _ one_pos).1 y
  simp only [sub_zero, one_mul, lintegral_const, measure_univ, mul_one] at h
  unfold mass
  rw [hνp, lintegral_prod _]
  · simp only [lintegral_dirac, inter_eq_left.mpr (Icc_subset_Icc_right (by linarith : t ≤ t + 1))]
    exact h.symm
  · have hm := (measurable_inner η (I := Icc 0 t) hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
        hξ.measurable_uncurry measurableSet_Icc (0 : ℝ) (t + 1) (G := 1) measurable_one).comp
        (measurable_id.prodMk (measurable_const (a := ω)))
    change Measurable (fun z : Plane × Plane => ∫⁻ X, (1 : Path → ℝ≥0∞) X *
      ENNReal.ofReal (weight η d v ξ (Icc 0 t ∩ Icc 0 (t + 1)) X ω) ∂bridge 0 (t + 1) z.1 z.2)
      at hm
    simpa only [Pi.one_apply, one_mul] using hm.aemeasurable

public theorem lostFraction (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) {t R : ℝ} (y : Plane)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    let M := mass η d v ξ (Icc 0 t) 0 (t + 1) ν
    let B := restrictedMass η d v ξ (Icc 0 t) 0 (t + 1) ν (Metric.closedBall y R)
    (∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤) →
    ∫⁻ ω, (1 - (M ω)⁻¹ * B ω) ∂P ≤
      sampledLaw η d v P ξ (Icc 0 t) 0 (t + 1) ν
        {q | ∃ s ∈ Icc 0 (t + 1), R < ‖q.2 s - y‖} := by
  dsimp only
  intro hM
  let W (p : Ω × Path) :=
    ENNReal.ofReal (weight η d v ξ (Icc 0 t ∩ Icc 0 (t + 1)) p.2 p.1)
  let M := mass η d v ξ (Icc 0 t) 0 (t + 1) ν
  let B := restrictedMass η d v ξ (Icc 0 t) 0 (t + 1) ν (Metric.closedBall y R)
  let K := bridgeKernel 0 (t + 1) ∘ₖ ν
  let S : Set (Ω × Path) := Prod.snd ⁻¹' (confined t R y)ᶜ
  have hS : MeasurableSet S := (measurableSet_confined t R y).compl.preimage measurable_snd
  have hW : Measurable W := by
    have hw := (measurable_factor η (I := Icc 0 t) hd hv hl hξ.measurable_uncurry measurableSet_Icc
      (0 : ℝ) (t + 1) (G := 1) measurable_one).comp (measurable_snd.prodMk measurable_fst :
        Measurable (fun p : Ω × Path => (p.2, p.1)))
    change Measurable (fun p : Ω × Path => (1 : Path → ℝ≥0∞) p.2 * W p) at hw
    simpa only [Pi.one_apply, one_mul] using hw
  have hρ : Measurable (fun p : Ω × Path => (M p.1)⁻¹ * W p) := by
    simpa only [M, W, mass_eq_pathMass, Pi.one_apply, one_mul] using
      measurable_density η hd hv hl hξ.measurable_uncurry measurableSet_Icc (0 : ℝ)
        (t + 1) ν (G := 1) measurable_one
  have hsub : S ⊆ {q | ∃ s ∈ Icc 0 (t + 1), R < ‖q.2 s - y‖} := by
    intro q hq
    have hq' : ¬ ∀ r ∈ Icc 0 t, q.2 r ∈ Metric.closedBall y R := hq
    push Not at hq'
    obtain ⟨r, hr, hy⟩ := hq'
    exact ⟨r, ⟨hr.1, by linarith [hr.2]⟩, lt_of_not_ge (fun hn => Metric.mem_closedBall.2 hn |> hy)⟩
  refine le_trans ?_ (measure_mono hsub)
  change _ ≤ ((P ⊗ₘ K).withDensity fun p => (M p.1)⁻¹ * W p) S
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, Measure.lintegral_compProd (hρ.indicator hS)]
  refine le_of_eq (lintegral_congr_ae (hM.mono fun ω hω => ?_))
  have hs : Icc 0 t ∩ Icc 0 (t + 1) = Icc 0 t :=
    inter_eq_left.2 (Icc_subset_Icc_right (by linarith))
  have hWω : Measurable (fun X => W (ω, X)) := hW.comp measurable_prodMk_left
  have hB : B ω = ∫⁻ X, (confined t R y).indicator (fun X => W (ω, X)) X ∂K ω := by
    unfold B restrictedMass
    simp only [hs]
    rw [show (fun X => (confined t R y).indicator (fun X => W (ω, X)) X) =
        (fun X : Path => {X : Path | ∀ r ∈ Icc 0 t, X r ∈ Metric.closedBall y R}.indicator
          (fun X => ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω)) X) by
        simp only [W, hs, confined]]
    unfold K
    have hm := hWω.indicator (measurableSet_confined t R y)
    simp only [W, hs, confined] at hm
    rw [Kernel.lintegral_comp _ _ ω hm]
    simp only [bridgeKernel_apply]
  have hM' : M ω = ∫⁻ X, W (ω, X) ∂K ω := by
    unfold M
    rw [mass_eq_pathMass]
    simpa only [W, one_mul, Pi.one_apply] using
      pathMass_eq_lintegral_comp η (d := d) (v := v) ξ (Icc 0 t) 0 (t + 1) ν
        (G := 1) (fun ω' => by
          simpa only [Pi.one_apply, one_mul] using (show Measurable (fun X => W (ω', X)) from
            hW.comp measurable_prodMk_left)) ω
  have hρ' : Measurable (fun X => (M ω)⁻¹ * W (ω, X)) := hWω.const_mul _
  have hfull : (∫⁻ X, (M ω)⁻¹ * W (ω, X) ∂K ω) = 1 := by
    rw [lintegral_const_mul _ hWω, ← hM', ENNReal.inv_mul_cancel hω.1 hω.2]
  have hconf : (∫⁻ X, (confined t R y).indicator (fun X => (M ω)⁻¹ * W (ω, X)) X ∂K ω)
      = (M ω)⁻¹ * B ω := by
    simp_rw [Set.indicator_const_mul]
    rw [lintegral_const_mul _ (hWω.indicator (measurableSet_confined t R y)), ← hB]
  change 1 - (M ω)⁻¹ * B ω =
    ∫⁻ X, (confined t R y)ᶜ.indicator (fun X => (M ω)⁻¹ * W (ω, X)) X ∂K ω
  rw [← hconf, ← hfull, lintegral_indicator (measurableSet_confined t R y).compl,
    lintegral_indicator (measurableSet_confined t R y)]
  rw [← lintegral_add_compl _ (measurableSet_confined t R y).compl, compl_compl]
  apply ENNReal.add_sub_cancel_right
  exact ((setLIntegral_le_lintegral _ _).trans_eq hfull).trans_lt ENNReal.one_lt_top |>.ne

@[expose] public noncomputable def region (l : ℝ≥0∞) (d t R : ℝ) (y : Plane) :
    Set (ℝ × Plane) :=
  {p | p.1 ∈ Icc 0 t ∧ torusNorm l (p.2 - y) ≤ R + d / 8}

public theorem region_disjoint {d t R : ℝ} {y z : Plane}
    (hsep : 2 * (R + d / 8) < torusNorm l (z - y)) :
    Disjoint (region l d t R y) (region l d t R z) := by
  refine disjoint_left.2 fun p hp hq => ?_
  have h := LocalTest.local_torusNorm_add_le l (z - p.2) (p.2 - y)
  rw [sub_add_sub_cancel, show z - p.2 = -(p.2 - z) by abel,
    resolvent_torusNorm_neg] at h
  exact hsep.not_ge (h.trans (by linarith [hq.2, hp.2]))

public theorem regional_restricted (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) {t : ℝ} (ht : 0 < t) (R : ℝ) (y : Plane)
    (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ] :
    ∃ B : Height × Ω → ℝ≥0∞,
      Measurable[(inferInstance : MeasurableSpace Height).prod (noiseSigma ξ (region l d t R y))] B ∧
        ∀ h : Height, ∀ᵐ ω ∂P,
          B (h, ω) = restrictedMass η d v ξ (Icc 0 t) 0 (t + 1)
            (Kernel.const Ω (κ h)) (Metric.closedBall y R) ω := by
  obtain ⟨g, hg, he⟩ := Foundations.locality η d v l hd hv hdl Ω P ξ hξ (Icc 0 t)
    measurableSet_Icc 0 (t + 1) (by linarith) (fun _ => Metric.closedBall y R)
    (fun _ => Metric.isClosed_closedBall)
  have hsub :
      {p : ℝ × Plane | p.1 ∈ Icc 0 t ∩ Icc 0 (t + 1) ∧
        ∃ b ∈ Metric.closedBall y R, torusNorm l (p.2 - b) ≤ d / 8} ⊆ region l d t R y := by
    rintro p ⟨hp, b, hb, hdist⟩
    refine ⟨hp.1, ?_⟩
    have H := Metric.infDist_le_infDist_add_dist (x := p.2 - y) (y := p.2 - b)
      (s := lattice l)
    have hdist' : dist (p.2 - y) (p.2 - b) = dist b y := by
      simp only [dist_eq_norm]
      congr 1
      abel
    rw [hdist'] at H
    exact H.trans (by
      change torusNorm l (p.2 - b) + dist b y ≤ _
      linarith [Metric.mem_closedBall.1 hb])
  have hg' := hg.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
    (Foundations.Regional.noiseSigma_mono hsub))) le_rfl
  refine ⟨fun q => ∫⁻ z, g (z, q.2) ∂κ q.1, ?_, ?_⟩
  · let : MeasurableSpace Ω := noiseSigma ξ (region l d t R y)
    let κ' : Kernel (Height × Ω) (Plane × Plane) := κ.comap Prod.fst measurable_fst
    exact (hg'.comp (measurable_snd.prodMk measurable_fst.snd)).lintegral_kernel_prod_right'
      (κ := κ')
  · intro h
    have hEq := he (Kernel.const Ω (κ h)) inferInstance
    filter_upwards [hEq] with ω hω
    simpa only [tubeMass_const, Kernel.const_apply] using hω.symm

end KPZ.Spread
