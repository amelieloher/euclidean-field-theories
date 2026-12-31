module

import KPZ.Proofs.Common.NoiseRegions
public import KPZ.Proofs.Sec09a.LocalTest.FrozenBridge
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Covariance with an assigned share

Freezing transfers the fixed-end matching covariance to the linear term for a
share of the random endpoint law (Step 5 of the proof of Lemma 9.10).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- Integrating a regional observable against a share commutes with freezing the exterior. -/
public theorem frozenShare_integral {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    (κ : Kernel[H] Ω (Plane × Plane)) [IsSFiniteKernel κ]
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ)
    (hind : Indep H (noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)) P)
    {f : Ω → ℝ≥0∞} (hf : Measurable[noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)] f)
    {A : Set Ω} (hA : MeasurableSet[H] A) :
    (∫⁻ ω in A, f ω * (∫⁻ y, middleBridgeMass η d v ξ t y.1 y.2 ω ∂κ ω) ∂P) =
      ∫⁻ ω in A, (∫⁻ y, (∫⁻ ω', f ω' * middleBridgeMass η d v ξ t y.1 y.2 ω' ∂P) ∂κ ω) ∂P := by
  let N : MeasurableSpace Ω := noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)
  let : MeasurableSpace Ω := mΩ
  have hN : N ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  obtain ⟨F, hF, hFae⟩ := exists_frozenBridgeMixture hξ κ η hd hv hdl t
  have hId : @Measurable Ω Ω mΩ H id := measurable_id.mono hH le_rfl
  have hdiag := hFae id hId
  have hSnd : Measurable[H.prod N, N] (Prod.snd : Ω × Ω → Ω) := @measurable_snd Ω Ω H N
  have hφ : Measurable[H.prod N] (fun p : Ω × Ω => f p.2 * F p) := (hf.comp hSnd).mul hF
  have hbridge := measurable_middleBridge hξ η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl) t
  have hfm : Measurable f := hf.mono hN le_rfl
  calc
    _ = ∫⁻ ω in A, f ω * F (ω, ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hdiag] with ω hω
      exact congrArg (f ω * ·) hω.symm
    _ = ∫⁻ ω in A, (∫⁻ ω', f ω' * F (ω, ω') ∂P) ∂P := KPZ.lintegral_diagonal_of_indep hH hN hind hφ
      hA
    _ = _ := by
      apply lintegral_congr
      intro ω
      let g (y : Plane × Plane) (ω' : Ω) := f ω' * middleBridgeMass η d v ξ t y.1 y.2 ω'
      have hg : Measurable (Function.uncurry g) :=
        (hfm.comp measurable_snd).mul hbridge
      have hsec := hFae (fun _ => ω) measurable_const
      let _ : SFinite (κ ω) := inferInstance
      calc
        _ = ∫⁻ ω', f ω' * (∫⁻ y, middleBridgeMass η d v ξ t y.1 y.2 ω' ∂κ ω) ∂P := by
          apply lintegral_congr_ae
          exact hsec.mono fun ω' hω' => congrArg (f ω' * ·) hω'
        _ = ∫⁻ ω', ∫⁻ y, g y ω' ∂κ ω ∂P := by
          apply lintegral_congr
          intro ω'
          exact (lintegral_const_mul _ (hbridge.comp measurable_prodMk_right)).symm
        _ = _ := lintegral_lintegral_swap (hg.comp measurable_swap).aemeasurable

private theorem lintegral_share_mean {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    (κ : Kernel[H] Ω (Plane × Plane)) [IsSFiniteKernel κ]
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ)
    (hind : Indep H (noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)) P)
    {A : Set Ω} (hA : MeasurableSet[H] A) :
    (∫⁻ ω in A, (∫⁻ y, middleBridgeMass η d v ξ t y.1 y.2 ω ∂κ ω) ∂P) =
      ∫⁻ ω in A, κ ω univ ∂P := by
  let : MeasurableSpace Ω := mΩ
  have hm (y : Plane × Plane) : (∫⁻ ω, middleBridgeMass η d v ξ t y.1 y.2 ω ∂P) = 1 :=
    middleBridge_mean hξ η hd hv hdl t y
  have h := frozenShare_integral hξ hH κ η hd hv hdl t hind (f := fun _ => 1) measurable_const hA
  simp only [one_mul] at h
  refine h.trans (lintegral_congr fun ω => ?_)
  exact (lintegral_congr hm).trans lintegral_one

private theorem real_mixed_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hf₀ : ∀ ω, 0 ≤ f ω)
    {U : Ω → ℝ≥0∞} (hU : Measurable U) (hUp : (∫⁻ ω, U ω ∂P) < ⊤)
    {B : ℝ} (hfB : ∀ ω, f ω ≤ B) :
    Integrable (fun ω => f ω * (U ω).toReal) P ∧
    (∫ ω, f ω * (U ω).toReal ∂P) = (∫⁻ ω, ENNReal.ofReal (f ω) * U ω ∂P).toReal ∧
      (∫⁻ ω, ENNReal.ofReal (f ω) * U ω ∂P) < ⊤ := by
  let F (ω : Ω) := ENNReal.ofReal (f ω) * U ω
  have hF : Measurable F := hf.ennreal_ofReal.mul hU
  have hfin : (∫⁻ ω, F ω ∂P) < ⊤ := by
    refine (lintegral_mono fun ω => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfB ω)) _).trans_lt ?_
    rw [lintegral_const_mul _ hU]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUp
  have he (ω : Ω) : (F ω).toReal = f ω * (U ω).toReal := by
    dsimp only [F]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf₀ ω)]
  simp_rw [← he]
  exact ⟨integrable_toReal_of_lintegral_ne_top hF.aemeasurable hfin.ne,
    integral_toReal hF.aemeasurable (ae_lt_top hF hfin.ne), hfin⟩

/-- The linear covariance bound on an exterior event, for a share supported on
matching endpoints. The fixed-end input is the covariance after truncation. -/
public theorem share_covariance {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    (κ : Kernel[H] Ω (Plane × Plane)) [IsSFiniteKernel κ] (hκ : ∀ ω, κ ω univ ≤ 1)
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ)
    (hind : Indep H (noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)) P)
    {f : Ω → ℝ} (hf : Measurable[noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)] f)
    {B a : ℝ} (hfB : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) (ha : 0 ≤ a)
    (hpoint : ∀ ω, ∀ᵐ y ∂κ ω, a ≤
      (∫ ω', f ω' * (middleBridgeMass η d v ξ t y.1 y.2 ω').toReal ∂P) - ∫ ω', f ω' ∂P)
    {D : Set Ω} (hD : MeasurableSet[H] D) :
    let U := fun ω => (∫⁻ y, middleBridgeMass η d v ξ t y.1 y.2 ω ∂κ ω).toReal
    a * (∫ ω in D, (κ ω).real univ ∂P) ≤
      ∫ ω in D, (f ω - (∫ ω', f ω' ∂P)) * U ω ∂P := by
  let : MeasurableSpace Ω := mΩ
  let m := ∫ ω', f ω' ∂P
  let U (ω : Ω) := ∫⁻ y, middleBridgeMass η d v ξ t y.1 y.2 ω ∂κ ω
  let V (ω : Ω) := κ ω univ
  have hN : noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ (univ : Set Plane)) ≤ mΩ :=
    Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hfm : Measurable f := hf.mono hN le_rfl
  have hm : 0 ≤ m := integral_nonneg fun ω => (hfB ω).1
  obtain ⟨F, hF, hFa⟩ := exists_frozenBridgeMixture hξ κ η hd hv hdl t
  have hId : @Measurable Ω Ω mΩ H id := measurable_id.mono hH le_rfl
  have hFp : Measurable (fun ω => F (ω, ω)) :=
    hF.comp ((measurable_id.mono hH le_rfl).prodMk (measurable_id.mono hN le_rfl))
  have hUm : AEMeasurable U P := hFp.aemeasurable.congr (hFa id hId)
  have hVm : Measurable V := (κ.measurable_coe MeasurableSet.univ).mono hH le_rfl
  have hVfin (A : Set Ω) : (∫⁻ ω in A, V ω ∂P) < ⊤ :=
    (lintegral_mono hκ).trans_lt (by rw [lintegral_one]; exact measure_lt_top _ _)
  have hUD : (∫⁻ ω in D, U ω ∂P) = ∫⁻ ω in D, V ω ∂P :=
    lintegral_share_mean hξ hH κ η hd hv hdl t hind hD
  have hUfin : (∫⁻ ω, U ω ∂P) < ⊤ := by
    have huniv : (∫⁻ ω in univ, U ω ∂P) = ∫⁻ ω in univ, V ω ∂P :=
      lintegral_share_mean hξ hH κ η hd hv hdl t hind MeasurableSet.univ
    rw [← Measure.restrict_univ (μ := P), huniv]
    exact hVfin univ
  have hU' : Integrable (fun ω => (U ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hUm hUfin.ne
  have hmean : (∫ ω in D, (U ω).toReal ∂P) = ∫ ω in D, (V ω).toReal ∂P := by
    have hu := hUfin.ne
    rw [integral_toReal hUm.restrict (ae_restrict_of_ae (ae_lt_top' hUm hu)), hUD,
      ← integral_toReal hVm.aemeasurable (Eventually.of_forall fun ω => (hκ ω).trans_lt ENNReal.one_lt_top)]
  have he : (fun ω => F (ω, ω)) =ᵐ[P] U := hFa id hId
  let W (ω : Ω) := F (ω, ω)
  have hWfin : (∫⁻ ω, W ω ∂P) < ⊤ := (lintegral_congr_ae he).trans_lt hUfin
  have hWD : (∫⁻ ω in D, W ω ∂P) < ⊤ := (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hWfin
  have ⟨hfi, hfiEq, hfiFin⟩ := real_mixed_integral (P := P.restrict D) hfm (fun ω => (hfB ω).1)
    hFp hWD (fun ω => (hfB ω).2)
  have hreal : (∫ ω in D, f ω * (U ω).toReal ∂P) =
      (∫⁻ ω in D, ENNReal.ofReal (f ω) * U ω ∂P).toReal := by
    rw [← integral_congr_ae (ae_restrict_of_ae (he.mono fun ω hω =>
      congrArg (fun z => f ω * z.toReal) hω)), hfiEq]
    exact congrArg ENNReal.toReal (lintegral_congr_ae (ae_restrict_of_ae
      (he.mono fun ω hω => congrArg (ENNReal.ofReal (f ω) * ·) hω)))
  have hprodInt : Integrable (fun ω => f ω * (U ω).toReal) (P.restrict D) :=
    hfi.congr (ae_restrict_of_ae (he.mono fun ω hω => congrArg (fun z => f ω * z.toReal) hω))
  have hprodFin : (∫⁻ ω in D, ENNReal.ofReal (f ω) * U ω ∂P) < ⊤ :=
    (lintegral_congr_ae (ae_restrict_of_ae
      (he.mono fun ω hω => congrArg (ENNReal.ofReal (f ω) * ·) hω))).symm.trans_lt hfiFin
  have hbridge := measurable_middleBridge hξ η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl) t
  have hfixed (y : Plane × Plane) (hy : a ≤
      (∫ ω', f ω' * (middleBridgeMass η d v ξ t y.1 y.2 ω').toReal ∂P) - m) :
      ENNReal.ofReal (m + a) ≤ ∫⁻ ω', ENNReal.ofReal (f ω') *
        middleBridgeMass η d v ξ t y.1 y.2 ω' ∂P := by
    have hZ : Measurable (fun ω' => middleBridgeMass η d v ξ t y.1 y.2 ω') :=
      hbridge.comp measurable_prodMk_left
    have hZfin : (∫⁻ ω', middleBridgeMass η d v ξ t y.1 y.2 ω' ∂P) < ⊤ :=
      (middleBridge_mean hξ η hd hv hdl t y).trans_lt ENNReal.one_lt_top
    obtain ⟨_, heq, hfin⟩ := real_mixed_integral hfm (fun ω => (hfB ω).1) hZ hZfin (fun ω => (hfB ω).2)
    rw [← ENNReal.ofReal_toReal hfin.ne, ← heq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlower : (∫⁻ ω in D, ENNReal.ofReal (m + a) * V ω ∂P) ≤
      ∫⁻ ω in D, ENNReal.ofReal (f ω) * U ω ∂P := by
    have heq : (∫⁻ ω in D, ENNReal.ofReal (f ω) * U ω ∂P) =
        ∫⁻ ω in D, (∫⁻ y, (∫⁻ ω', ENNReal.ofReal (f ω') *
          middleBridgeMass η d v ξ t y.1 y.2 ω' ∂P) ∂κ ω) ∂P :=
      frozenShare_integral hξ hH κ η hd hv hdl t hind (ENNReal.measurable_ofReal.comp hf) hD
    rw [heq]
    apply lintegral_mono
    intro ω
    change ENNReal.ofReal (m + a) * κ ω univ ≤
      ∫⁻ y, (∫⁻ ω', ENNReal.ofReal (f ω') * middleBridgeMass η d v ξ t y.1 y.2 ω' ∂P) ∂κ ω
    rw [← lintegral_const (μ := κ ω)]
    exact lintegral_mono_ae ((hpoint ω).mono fun y hy => hfixed y hy)
  have hL := ENNReal.toReal_mono hprodFin.ne hlower
  rw [lintegral_const_mul _ hVm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg hm ha),
    ← integral_toReal hVm.aemeasurable (Eventually.of_forall fun ω => (hκ ω).trans_lt ENNReal.one_lt_top),
    ← hreal] at hL
  change a * (∫ ω in D, (V ω).toReal ∂P) ≤ ∫ ω in D, (f ω - m) * (U ω).toReal ∂P
  simp_rw [sub_mul]
  rw [integral_sub hprodInt (hU'.const_mul m).restrict, integral_const_mul, hmean]
  linarith

end KPZ.LocalTest
