module

public import KPZ.Proofs.Sec05.Comparison.Approximation
public import KPZ.Proofs.Sec05.Comparison.Event
public import KPZ.Proofs.Sec05.Comparison.TailAverage
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import Mathlib.Probability.Kernel.Integral

/-!
# Stationary average of the localized comparison bound

Tonelli interchanges the bump center and the flow variables on the good
energy event. On the complementary event only the absolute mass enters.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Comparison

variable {η : Mollifier} {d v D s : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

public theorem aestronglyMeasurable_defect {μ : Measure Height}
    (hμ : ∀ᵐ h : Height ∂μ, IsPeriodic l h)
    (hl : 0 < l) (hlt : l < ⊤) (hs : 0 < s) {n : ℕ}
    (hW : Measurable (weight η d v D l)) {M : ℝ} (hM : ∀ x, |weight η d v D l x| ≤ M) :
    AEStronglyMeasurable (fun h : Height => comparisonDefect η d v l D n (maximiser s h 0)) μ := by
  obtain ⟨κ,hκ,he⟩ := Foundations.maximiserMeasurable.2.2.2 s hs l hl hlt 0
  refine (measurable_defect_kernel hl hlt n κ hW hM).aestronglyMeasurable.congr ?_
  filter_upwards [hμ] with h hh
  rw [he h hh]

public theorem defect_lp_le_mass {μ : Measure Height}
    (hμ : ∀ᵐ h : Height ∂μ, IsPeriodic l h)
    (hl : 0 < l) (hlt : l < ⊤) (hs : 0 < s) (n : ℕ) {p : ℝ≥0∞}
    (hW : Measurable (weight η d v D l)) {M : ℝ} (hM : ∀ x, |weight η d v D l x| ≤ M) :
    eLpNorm (fun h : Height => comparisonDefect η d v l D n (maximiser s h 0)) p μ ≤
      eLpNorm (fun h : Height => absoluteMass (weight η d v D l) (maximiser s h 0)) p μ := by
  apply eLpNorm_mono_enorm_ae (aestronglyMeasurable_defect hμ hl hlt hs hW hM)
  filter_upwards [hμ] with h hh
  obtain ⟨κ,hκ,he⟩ := Foundations.maximiserMeasurable.2.2.2 s hs l hl hlt 0
  let _ : IsProbabilityMeasure (maximiser s h 0) := he h hh ▸ inferInstanceAs (IsProbabilityMeasure (κ h))
  simpa only [enorm_eq_self] using comparisonDefect_le_absoluteMass hW n (maximiser s h 0)

private theorem measurable_spatialTail_kernel {W : Plane → ℝ} (hW : Measurable W)
    (κ : Kernel Height Plane) [IsMarkovKernel κ] (l : ℝ≥0∞) (n : ℕ) (R : ℝ) :
    Measurable (fun h => spatialTail l n R W (κ h)) := by
  let N := n + 2
  let f (X : Fin N → Plane) := (torusBox l N R)ᶜ.indicator
    (fun X => ENNReal.ofReal ‖W (X 0 - X 1)‖) X
  have hπ (i : Fin N) : Measurable (fun X : Fin N → Plane => X i) := measurable_pi_apply i
  have hf : Measurable f := ((hW.comp ((hπ 0).sub (hπ 1))).norm.ennreal_ofReal).indicator
    (measurableSet_torusBox l N R).compl
  let K : Kernel Height (Fin N → Plane) :=
    ⟨fun h => Measure.pi (fun _ => κ h), measurable_probability_pi κ N⟩
  have he (h : Height) : spatialTail l n R W (κ h) = ∫⁻ X, f X ∂K h := by
    change _ = ∫⁻ X, f X ∂Measure.pi fun _ => κ h
    dsimp only [f]
    rw [lintegral_indicator (measurableSet_torusBox l N R).compl]
    rfl
  simp_rw [he]
  exact hf.lintegral_kernel

/-- Average the deterministic approximation over the stationary flow. -/
public theorem defect_mean_le [IsProbabilityMeasure P] {μ : Measure Height}
    (hμ : IsStationaryLaw η d v l μ) (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hD : 0 < D) (hs : 0 < s) {T r R b : ℝ} (hT : 0 < T)
    (hr : 0 < r) (hrl : 2 * r < l.toReal) (hR : 0 ≤ R) (n : ℕ)
    {U V J bad : ℝ≥0∞} :
    let k := n + 2
    let W := weight η d v D l
    let E := {p : Height × Ω | integratedEnergy η d v ξ s T p.1 p.2 < b}
    let ρ := centerMeasure l k (R + r)
    let e := k * (1 + k * (R + r)) * r
    let m := ENNReal.ofReal (productBumpMass k r)
    eLpNorm (fun h : Height => absoluteMass W (maximiser s h 0)) 2 μ ≤ U →
    (∫⁻ h : Height, spatialTail l n R W (maximiser s h 0) ∂μ) ≤ V →
    (μ.prod P) Eᶜ ≤ bad →
    (∀ᵐ Y ∂ρ, (∫⁻ h : Height, ∫⁻ ω in {ω | integratedEnergy η d v ξ s T h ω < b},
        ENNReal.ofReal |∫ X, multiplierChange η d v l D (bumpProduct l r Y) X
          ∂Measure.pi fun _ => maximiser s (flow η d v ξ 0 T h ω) 0| ∂P ∂μ) ≤ J) →
    m * (∫⁻ h : Height, comparisonDefect η d v l D n (maximiser s h 0) ∂μ) ≤
      J * ρ univ + m * (ENNReal.ofReal e * U + 2 * V + U * bad ^ (1 / 2 : ℝ)) := by
  intro k W E ρ e m hU hV hbad hJ
  let _ : IsProbabilityMeasure μ := hμ.1
  let ν := μ.prod P
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let H (p : Height × Ω) := flow η d v ξ 0 T p.1 p.2
  have hflow := Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT.le
  have hH : Measurable H := hflow.1
  obtain ⟨κ,hκ,hκeq⟩ := Foundations.maximiserMeasurable.2.2.2 s hs l hl hlt 0
  let A (p : Height × Ω) := κ (H p)
  let F (A : Measure Plane) := comparisonDefect η d v l D n A
  let B (A : Measure Plane) := absoluteMass W A
  let C (A : Measure Plane) := spatialTail l n R W A
  have hW : Measurable W := (continuous_weight η hd hD hl hlt).measurable
  obtain ⟨M,hM⟩ := bounded_weight (v := v) η hd hv hD hl hlt hdl
  have hFm : Measurable (fun h => F (κ h)) := measurable_defect_kernel hl hlt n κ hW hM
  have hBm : Measurable (fun h => B (κ h)) := measurable_absoluteMass_kernel hW κ
  have hCm : Measurable (fun h => C (κ h)) := measurable_spatialTail_kernel hW κ l n R
  have hstat (G : Measure Plane → ℝ≥0∞) (hG : Measurable (fun h => G (κ h))) :
      (∫⁻ p, G (A p) ∂ν) = ∫⁻ h : Height, G (maximiser s h 0) ∂μ := by
    have hm : Measurable (fun p => G (A p)) := hG.comp hH
    rw [lintegral_prod (μ := μ) (ν := P) _ hm.aemeasurable]
    calc
      _ = ∫⁻ h : Height, G (κ h) ∂μ :=
        Energy.lintegral_stationary_observable Foundations.stationaryKernel
          hd hv hdl hlt hμ hξ hT.le hG (fun h hh c => by
            rw [hκeq _ (by
              intro b hb x
              simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, hh b hb x]),
              hκeq h hh, Energy.maximiser_add_const hl hlt hs hh c])
      _ = _ := lintegral_congr_ae (hμ.2.1.mono fun h hh => congrArg G (hκeq h hh.1))
  have hBnorm : eLpNorm (fun p => B (A p)) 2 ν ≤ U := by
    have H := hstat (fun A => B A ^ (2 : ℝ)) (hBm.pow_const 2)
    have hm : Measurable (fun p => B (A p)) := hBm.comp hH
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by simp)
      hm.aestronglyMeasurable]
    simp only [enorm_eq_self, ENNReal.toReal_ofNat]
    rw [H]
    have hmass := aestronglyMeasurable_absoluteMass hl hlt (hμ.2.1.mono fun _ hh => hh.1) hs hW
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hmass] at hU
    simpa only [enorm_eq_self, ENNReal.toReal_ofNat] using hU
  have hE : MeasurableSet E := measurableSet_lt (measurable_integratedEnergy (η := η) hd hv hdl hξ s hT.le)
    measurable_const
  let K : Kernel (Height × Ω) (Fin k → Plane) :=
    ⟨fun p => Measure.pi fun _ => A p, (measurable_probability_pi κ k).comp hH⟩
  let L (Y : Fin k → Plane) (p : Height × Ω) :=
    ENNReal.ofReal |∫ X, multiplierChange η d v l D (bumpProduct l r Y) X ∂K p|
  have hL : Measurable (Function.uncurry L) := by
    have hπ (i : Fin k) : Measurable (fun X : Fin k → Plane => X i) := measurable_pi_apply i
    let R₁ (p : ((Fin k → Plane) × (Height × Ω)) × (Fin k → Plane)) := (p.1.1, p.2)
    have hR₁ : Measurable R₁ := measurable_fst.fst.prodMk measurable_snd
    have h := (bumpProduct_joint_measurable hl hr k).comp hR₁
    have hm : Measurable (fun X : Fin k → Plane => W (X 0 - X 1)) :=
      hW.comp ((hπ 0).sub (hπ 1))
    have hweight : Measurable (fun p : ((Fin k → Plane) × (Height × Ω)) × (Fin k → Plane) =>
      W (p.2 0 - p.2 1)) := hm.comp measurable_snd
    have hg : Measurable (fun p : ((Fin k → Plane) × (Height × Ω)) × (Fin k → Plane) =>
        multiplierChange η d v l D (bumpProduct l r p.1.1) p.2) := h.mul hweight
    let K' : Kernel ((Fin k → Plane) × (Height × Ω)) (Fin k → Plane) :=
      ⟨fun p => K p.2, K.measurable.comp measurable_snd⟩
    let _ : IsMarkovKernel K' :=
      ⟨fun p => inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin k => κ (H p.2)))⟩
    have hh := hg.stronglyMeasurable.integral_kernel_prod_right' (κ := K')
    exact hh.measurable.norm.ennreal_ofReal
  have hloc : ∀ᵐ Y ∂ρ, (∫⁻ p in E, L Y p ∂ν) ≤ J := by
    filter_upwards [hJ] with Y hY
    have hsec : Measurable (L Y) := by
      have hh := hL.comp (show Measurable (fun p : Height × Ω => (Y, p)) from
        measurable_const.prodMk measurable_id)
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hh
    rw [← lintegral_indicator hE, lintegral_prod (μ := μ) (ν := P) _ (hsec.indicator hE).aemeasurable]
    refine le_trans (lintegral_mono_ae ?_) hY
    filter_upwards [hμ.2.1] with h hh
    have hsecE : MeasurableSet {ω | integratedEnergy η d v ξ s T h ω < b} := by
      have hh := (measurable_integratedEnergy (η := η) hd hv hdl hξ s hT.le).comp
        (show Measurable (fun ω : Ω => (h, ω)) from measurable_const.prodMk measurable_id)
      exact measurableSet_lt hh measurable_const
    rw [← lintegral_indicator hsecE]
    apply lintegral_mono_ae
    filter_upwards [hflow.2.2.1] with ω hω
    have he := hκeq _ (hω h hh.1).1
    apply le_of_eq
    by_cases hgood : integratedEnergy η d v ξ s T h ω < b
    · rw [indicator_of_mem (show (h,ω) ∈ E from hgood), indicator_of_mem (show ω ∈ _ from hgood)]
      change ENNReal.ofReal |∫ X, multiplierChange η d v l D (bumpProduct l r Y) X
        ∂Measure.pi fun _ => κ (H (h,ω))| = _
      rw [he]
    · rw [indicator_of_notMem (show (h,ω) ∉ E from hgood),
        indicator_of_notMem (show ω ∉ _ from hgood)]
  have havg : (∫⁻ p in E, ∫⁻ Y, L Y p ∂ρ ∂ν) ≤ J * ρ univ := by
    have hm : AEMeasurable (Function.uncurry L) (ρ.prod (ν.restrict E)) := hL.aemeasurable
    rw [← lintegral_lintegral_swap hm]
    exact (lintegral_mono_ae hloc).trans_eq (lintegral_const _)
  have hpoint (p : Height × Ω) :
      m * F (A p) ≤ (∫⁻ Y, L Y p ∂ρ) + m * (ENNReal.ofReal e * B (A p) + 2 * C (A p)) := by
    let _ : IsProbabilityMeasure (A p) := inferInstanceAs (IsProbabilityMeasure (κ (H p)))
    exact defect_le_local_average hl hlt hr hrl hR n hW hM
  have hbad' : (∫⁻ p in Eᶜ, F (A p) ∂ν) ≤ U * bad ^ (1 / 2 : ℝ) := by
    refine (lintegral_mono fun p => ?_).trans
      ((lintegral_restrict_le_secondMoment (hBm.comp hH).aestronglyMeasurable hE.compl).trans
        (mul_le_mul' hBnorm (ENNReal.rpow_le_rpow hbad (by norm_num))))
    let _ : IsProbabilityMeasure (A p) := inferInstanceAs (IsProbabilityMeasure (κ (H p)))
    exact comparisonDefect_le_absoluteMass hW n (A p)
  have hgood' : m * (∫⁻ p in E, F (A p) ∂ν) ≤
      J * ρ univ + m * (ENNReal.ofReal e * U + 2 * V) := by
    have hmF : Measurable (fun p => F (A p)) := hFm.comp hH
    have hmB : Measurable (fun p => B (A p)) := hBm.comp hH
    have hmC : Measurable (fun p => C (A p)) := hCm.comp hH
    have hmerr : Measurable (fun p => m * (ENNReal.ofReal e * B (A p) + 2 * C (A p))) :=
      measurable_const.mul ((measurable_const.mul hmB).add (measurable_const.mul hmC))
    rw [← lintegral_const_mul _ hmF]
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_add_right _ hmerr]
    refine add_le_add havg ?_
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    have hmC₂ : Measurable (fun p => 2 * C (A p)) := measurable_const.mul hmC
    have hmB₂ : Measurable (fun p => ENNReal.ofReal e * B (A p)) := measurable_const.mul hmB
    have hmSum : Measurable (fun p => ENNReal.ofReal e * B (A p) + 2 * C (A p)) :=
      hmB₂.add hmC₂
    rw [lintegral_const_mul _ hmSum, lintegral_add_right _ hmC₂, lintegral_const_mul _ hmB,
      lintegral_const_mul _ hmC, hstat C hCm]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ((lintegral_le_secondMoment hmB.aestronglyMeasurable).trans hBnorm) bot_le)
      (mul_le_mul_of_nonneg_left hV bot_le)) bot_le
  rw [← hstat F hFm, ← lintegral_add_compl (fun p => F (A p)) hE, mul_add]
  exact (add_le_add hgood' (mul_le_mul_of_nonneg_left hbad' bot_le)).trans_eq (by ring)

end KPZ.Comparison
