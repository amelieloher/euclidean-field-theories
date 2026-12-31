module

import KPZ.Proofs.Common.TwoEndedHeight
public import KPZ.Statements.Sec09a.Deficit
import KPZ.Proofs.Sec09a.Concentration.Averages
import KPZ.Proofs.Sec09a.Concentration.Crossing
import KPZ.Proofs.Sec09a.Concentration.Regional
import KPZ.Proofs.Sec09a.Concentration.Selection
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Additivity.Weight
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Joining the confined crossings to the outer pieces

Jensen's inequality and the expectation estimates in the proof of Lemma 9.8.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

private theorem height_joint_comp (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {a b : ℝ} (hab : a + 2 ≤ b)
    {f g : (Fin 2 → Plane) → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p : (Fin 2 → Plane) × Ω => twoEndedHeight η d v ξ a b (f p.1) (g p.1) p.2) :=
  (KPZ.measurable_twoEndedHeight_endpoints η hξ hd hv _ _ hab).comp
    (f := fun p : (Fin 2 → Plane) × Ω => ((f p.1, g p.1), p.2))
    (((hf.comp measurable_fst).prodMk (hg.comp measurable_fst)).prodMk measurable_snd)

private theorem expectation_of_outer
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {a b : ℝ} (hab : a + 2 ≤ b) {J : Set ℝ}
    (hdis : Disjoint J (Icc (a + 1) (b - 1)))
    (f : (Fin 2 → Plane) → Fin 2 → Plane) (_hf : Measurable f)
    (D : (Fin 2 → Plane) × Ω → ℝ)
    (hDlog : Measurable[(inferInstance : MeasurableSpace (Fin 2 → Plane)).prod
      (noiseSigma ξ (J ×ˢ univ))] D)
    (hDInt : Integrable D (volume.prod P))
    (hDAInt : Integrable (fun p => D p *
      twoEndedHeight η d v ξ a b (f p.1 0) (f p.1 1) p.2) (volume.prod P))
    (hnorm : ∀ ω, (∫ z, D (z, ω)) = 1) :
    (∫ ω, (∫ z, D (z, ω) * twoEndedHeight η d v ξ a b (f z 0) (f z 1) ω) ∂P) =
      meanHeight η d v P ξ (b - a) := by
  obtain ⟨G, hG, hEq⟩ := concentration_local_height (η := η) hξ hd hv hab
  let R : Bool → Set (ℝ × Plane) := fun i =>
    if i then Icc (a + 1) (b - 1) ×ˢ univ else J ×ˢ univ
  have hind := Foundations.noiseIndependence ⊤ Ω P ξ hξ.toIsWhiteNoise R (by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · rw [show R false ∩ R true = ∅ by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ h => Set.disjoint_left.mp hdis h.1.1 h.2.1, measure_empty]
    · rw [inter_comm, show R false ∩ R true = ∅ by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ h => Set.disjoint_left.mp hdis h.1.1 h.2.1, measure_empty]
    · exact (hij rfl).elim)
  have hi := hind.indep (i := false) (j := true) (by decide)
  have hD : Measurable D :=
    hDlog.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (concentration_regional_le hξ.toIsWhiteNoise))) le_rfl
  have hb : 2 ≤ b - a := by linarith
  have htime : a + (b - a) = b := by ring
  refine concentration_outer_average hD hDInt hDAInt
    (fun z => (Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      a b hab (f z 0) (f z 1) 1 ENNReal.one_ne_top).integrable le_rfl) ?_ ?_ hnorm
  · intro z
    have hh := concentration_height_law (η := η) (u := a) hξ.toIsWhiteNoise hd hv hb (f z 0) (f z 1)
    rw [htime] at hh
    have hm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      a b hab).2.1 (f z 0) (f z 1)
    have hm₀ := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      0 (b - a) (by simpa only [zero_add] using hb)).2.1 0 0
    calc
      _ = ∫ y, y ∂P.map (twoEndedHeight η d v ξ a b (f z 0) (f z 1)) :=
        (integral_map hm.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = _ := by
        rw [hh]
        exact integral_map (f := fun y : ℝ => y) hm₀.aemeasurable measurable_id.aestronglyMeasurable
  · intro z
    have hDsec : Measurable[noiseSigma ξ (J ×ˢ univ)] (fun ω => D (z, ω)) :=
      @Measurable.of_uncurry_left (Fin 2 → Plane) Ω ℝ inferInstance
        (noiseSigma ξ (J ×ˢ univ)) inferInstance (fun z ω => D (z, ω)) hDlog z
    have hGsec : Measurable[noiseSigma ξ (Icc (a + 1) (b - 1) ×ˢ univ)] (fun ω => G (f z, ω)) :=
      @Measurable.of_uncurry_left (Fin 2 → Plane) Ω ℝ inferInstance
        (noiseSigma ξ (Icc (a + 1) (b - 1) ×ˢ univ)) inferInstance (fun z ω => G (z, ω)) hG (f z)
    have hi' : (fun ω => D (z, ω)) ⟂ᵢ[P] (fun ω => G (f z, ω)) := by
      refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun U V hU hV => ?_
      exact (Indep_iff _ _ _).mp hi _ _ (hDsec hU) (hGsec hV)
    exact hi'.congr (Filter.EventuallyEq.rfl) (hEq (f z))

private theorem weighted_middle (D A : (Fin 2 → Plane) × Ω → ℝ)
    (hAI : ∀ z, MemLp (fun ω => A (z, ω)) 2 P)
    (hDAI : Integrable (fun p => D p * A p) (volume.prod P))
    (F : Set Ω) (hF : MeasurableSet F) {B : Set (Fin 2 → Plane)} (hB : MeasurableSet B)
    {V M : ℝ} (hV : 0 < V) (hvol : volume.real B = V)
    (hDF : ∀ z ω, ω ∈ F → D (z, ω) = B.indicator (fun _ => V⁻¹) z)
    (hgood : ∀ᵐ ω ∂P, ∀ᵐ z ∂volume, ω ∉ F → 0 ≤ D (z, ω) * A (z, ω))
    (hM : ∀ z, Real.sqrt (∫ ω, A (z, ω) ^ 2 ∂P) ≤ M) :
    -(Real.sqrt (P.real F) * M) ≤ ∫ ω, (∫ z, D (z, ω) * A (z, ω)) ∂P := by
  let Bint := F.indicator (fun ω => ∫ z in B, V⁻¹ * |A (z, ω)|)
  have hBDA : Integrable (fun p : (Fin 2 → Plane) × Ω => D p * A p) ((volume.restrict B).prod (P.restrict F)) := by
    rw [Measure.prod_restrict B F]
    exact hDAI.integrableOn
  have hAbs : Integrable (fun p : (Fin 2 → Plane) × Ω => V⁻¹ * |A p|)
      ((volume.restrict B).prod (P.restrict F)) := by
    refine hBDA.norm.congr ?_
    rw [Measure.prod_restrict B F]
    filter_upwards [ae_restrict_mem (hB.prod hF)] with p hp
    change ‖D p * A p‖ = _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hDF p.1 p.2 hp.2,
      indicator_of_mem hp.1, abs_of_nonneg (by positivity : 0 ≤ V⁻¹)]
  have hBInt : Integrable Bint P := (integrable_indicator_iff hF).mpr hAbs.integral_prod_right
  have hle : -(∫ ω, Bint ω ∂P) ≤ ∫ ω, (∫ z, D (z, ω) * A (z, ω)) ∂P := by
    rw [← integral_neg]
    apply integral_mono_ae hBInt.neg hDAI.integral_prod_right
    filter_upwards [hgood, hDAI.prod_left_ae] with ω hg hDA
    by_cases hw : ω ∈ F
    · change -(Bint ω) ≤ _
      rw [show Bint ω = ∫ z in B, V⁻¹ * |A (z, ω)| from indicator_of_mem hw _, ← integral_neg]
      have hDA' : Integrable (fun z => D (z, ω) * A (z, ω)) (volume.restrict B) :=
        hDA.integrableOn
      have hEq : (fun z => D (z, ω) * A (z, ω)) =
          B.indicator (fun z => V⁻¹ * A (z, ω)) := by
        funext z
        rw [hDF z ω hw, indicator_mul_left]
      rw [hEq, integral_indicator hB]
      have hIA : Integrable (fun z => ‖D (z, ω) * A (z, ω)‖) (volume.restrict B) := hDA'.norm
      have hI₁ : Integrable (fun z => -(V⁻¹ * |A (z, ω)|)) (volume.restrict B) := by
        apply hIA.neg.congr
        filter_upwards [ae_restrict_mem hB] with z hz
        change -‖D (z, ω) * A (z, ω)‖ = _
        rw [norm_mul, hDF z ω hw, indicator_of_mem hz, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ V⁻¹), Real.norm_eq_abs]
      have hI₂ : Integrable (fun z => V⁻¹ * A (z, ω)) (volume.restrict B) := by
        apply hDA'.congr
        filter_upwards [ae_restrict_mem hB] with z hz
        rw [hDF z ω hw, indicator_of_mem hz]
      apply integral_mono hI₁ hI₂
      intro z
      change -(V⁻¹ * |A (z, ω)|) ≤ V⁻¹ * A (z, ω)
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (by positivity)
    · change -(Bint ω) ≤ _
      rw [show Bint ω = 0 from indicator_of_notMem hw _, neg_zero]
      exact integral_nonneg_of_ae (hg.mono fun _ hz => hz hw)
  have hup : (∫ ω, Bint ω ∂P) ≤ Real.sqrt (P.real F) * M := by
    rw [show Bint = F.indicator (fun ω => ∫ z in B, V⁻¹ * |A (z, ω)|) from rfl,
      integral_indicator hF, ← integral_prod_symm _ hAbs, integral_prod _ hAbs]
    simp_rw [integral_const_mul]
    have hV0 : 0 ≤ V⁻¹ := by positivity
    have hvc : V⁻¹ * (V * (Real.sqrt (P.real F) * M)) = Real.sqrt (P.real F) * M := by
      rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
    rw [← hvc]
    apply mul_le_mul_of_nonneg_left _ hV0
    have hcs (z : Fin 2 → Plane) := concentration_failure_cs (hAI z) hF
    calc
      _ ≤ ∫ _ in B, Real.sqrt (P.real F) * M := by
        apply integral_mono_ae ?_ ?_ (.of_forall fun z =>
          (hcs z).trans (mul_le_mul_of_nonneg_left (hM z) (Real.sqrt_nonneg _)))
        · exact (hAbs.integral_prod_left.const_mul V).congr (.of_forall fun z => by
            change V * (∫ ω in F, V⁻¹ * |A (z, ω)| ∂P) = _
            rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul])
        · exact (integrable_const_iff (μ := volume.restrict B)).mpr
            (Or.inr ⟨by rw [Measure.restrict_apply_univ, lt_top_iff_ne_top]
                        intro he; simp [measureReal_def, he] at hvol; linarith⟩)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, hvol]
  exact (neg_le_neg hup).trans hle

theorem concentration_height_expectation (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {a b : ℝ} (hab : a + 2 ≤ b) (x y : Plane)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ ω, f (twoEndedHeight η d v ξ a b x y ω) ∂P) =
      ∫ ω, f (twoEndedHeight η d v ξ 0 (b - a) 0 0 ω) ∂P := by
  have hb : 2 ≤ b - a := by linarith
  have htime : a + (b - a) = b := by ring
  have hh := concentration_height_law (η := η) (u := a) hξ hd hv hb x y
  rw [htime] at hh
  have hm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.1 x y
  have hm₀ := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ
    0 (b - a) (by simpa only [zero_add] using hb)).2.1 0 0
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, hh,
    integral_map hm₀.aemeasurable hf.aestronglyMeasurable]

private theorem weighted_jensen_integrand {T K : Set (Fin 2 → Plane)}
    (hT : MeasurableSet T) (hK : IsCompact K) (hTK : T ⊆ K)
    {D Y q₀ : (Fin 2 → Plane) → ℝ} (hY : Continuous Y) (hq₀ : Continuous q₀)
    (hq₀pos : ∀ z, 0 < q₀ z)
    {τ κ V : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hV : τ ≤ V)
    (hD : D = T.indicator (fun _ => V⁻¹)) (hκ' : ∀ z ∈ T, κ ≤ q₀ z) :
    let Wj := fun z => D z * (Y z + Real.log (q₀ z / D z))
    Integrable Wj ∧ ∀ z, D z * (Y z + Real.log (τ * κ)) ≤ Wj z := by
  dsimp only
  have hVp : 0 < V := hτ.trans_le hV
  let W := fun z => V⁻¹ * (Y z + Real.log (q₀ z / V⁻¹))
  have hW : Continuous W := continuous_const.mul (hY.add
    ((hq₀.div_const _).log fun z => (div_pos (hq₀pos z) (inv_pos.mpr hVp)).ne'))
  have hWj : (fun z => D z * (Y z + Real.log (q₀ z / D z))) = T.indicator W := by
    funext z
    by_cases hz : z ∈ T
    · simp only [hD, W, indicator_of_mem hz]
    · simp only [hD, indicator_of_notMem hz, zero_mul]
  refine ⟨hWj ▸ (integrable_indicator_iff hT).mpr
    ((hW.continuousOn.integrableOn_compact hK).mono_set hTK), ?_⟩
  intro z
  by_cases hz : z ∈ T
  · rw [hD, indicator_of_mem hz, div_inv_eq_mul]
    apply mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (inv_nonneg.mpr hVp.le)
    apply Real.log_le_log (mul_pos hτ hκ)
    exact mul_le_mul hV (hκ' z hz) hκ.le hVp.le |>.trans_eq (mul_comm _ _)
  · simp only [hD, indicator_of_notMem hz, zero_mul, le_rfl]

private theorem continuous_cut_density (u s : ℝ) :
    Continuous (bridgeCutDensity ![0, u, u + s, 2 * u + s] 0 0) := by
  have he (z : Fin 2 → Plane) : bridgeCutDensity ![0, u, u + s, 2 * u + s] 0 0 z =
      heatKernel (u - 0) (z 0 - 0) * heatKernel (u + s - u) (z 1 - z 0) *
        heatKernel (2 * u + s - (u + s)) (0 - z 1) / heatKernel (2 * u + s - 0) (0 - 0) := by
    rw [bridgeCutDensity, Fin.prod_univ_three]
    rfl
  change Continuous (fun z => bridgeCutDensity ![0, u, u + s, 2 * u + s] 0 0 z)
  simp_rw [he, heatKernel]
  have h₀ : Continuous fun z : Fin 2 → Plane => z 0 := continuous_apply 0
  have h₁ : Continuous fun z : Fin 2 → Plane => z 1 := continuous_apply 1
  fun_prop

omit [IsProbabilityMeasure P] P in
private theorem cut_height_sum (u s : ℝ) (z : Fin 2 → Plane) (ω : Ω) :
    let r : Fin 4 → ℝ := ![0, u, u + s, 2 * u + s]
    (∑ j : Fin 3, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
      (cutPositions 0 0 z j.castSucc) (cutPositions 0 0 z j.succ) ω) =
    twoEndedHeight η d v ξ 0 u 0 (z 0) ω +
      twoEndedHeight η d v ξ u (u + s) (z 0) (z 1) ω +
      twoEndedHeight η d v ξ (u + s) (2 * u + s) (z 1) 0 ω := by
  dsimp only
  rw [Fin.sum_univ_three]
  rfl

private theorem height_continuous_comp (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {a b : ℝ} (hab : a + 2 ≤ b) (ω : Ω)
    {f g : (Fin 2 → Plane) → Plane} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z : Fin 2 → Plane => twoEndedHeight η d v ξ a b (f z) (g z) ω) := by
  let F : Plane × Plane → ℝ := fun z => twoEndedHeight η d v ξ a b z.1 z.2 ω
  have hF : Continuous F :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.2.2 ω
  change Continuous (F ∘ (fun z => (f z, g z)))
  exact hF.comp (hf.prodMk hg)

private theorem join_ae_lower (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {u s H τ κ : ℝ} (hu : 2 ≤ u) (hs : 2 ≤ s)
    (hτ : 0 < τ) (hκ : 0 < κ)
    (S : Set ((Fin 2 → Plane) × Ω)) (K : Set (Fin 2 → Plane))
    (hcK : IsCompact K) (hSambient : MeasurableSet S)
    (hSK : ∀ z ω, (z, ω) ∈ S → z ∈ K)
    (hmass : ∀ ω, τ ≤ volume.real {z | (z, ω) ∈ S})
    (hdensity : ∀ z ω, (z, ω) ∈ S → κ ≤ bridgeCutDensity ![0, u, u + s, 2 * u + s] 0 0 z)
    (D : (Fin 2 → Plane) × Ω → ℝ)
    (hD : D = S.indicator (fun p => (volume.real {z | (z, p.2) ∈ S})⁻¹))
    (hDm : Measurable D) (hD0 : ∀ p, 0 ≤ D p) (hDslice : ∀ ω, (∫ z, D (z, ω)) = 1)
    (Ξ : Ω → ℝ)
    (hJ : let r : Fin 4 → ℝ := ![0, u, u + s, 2 * u + s]
      ∀ᵐ ω ∂P, ∀ q : (Fin 2 → Plane) → ℝ, Measurable q → (∀ z, 0 ≤ q z) →
        (∫ z, q z) = 1 →
        Integrable (fun z => q z *
          ((∑ j : Fin 3, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
            (cutPositions 0 0 z j.castSucc) (cutPositions 0 0 z j.succ) ω) +
              Real.log (bridgeCutDensity r 0 0 z / q z))) →
        (∫ z, q z *
          ((∑ j : Fin 3, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
            (cutPositions 0 0 z j.castSucc) (cutPositions 0 0 z j.succ) ω) +
              Real.log (bridgeCutDensity r 0 0 z / q z))) + Real.log (Ξ ω) ≤
          twoEndedHeight η d v ξ 0 (2 * u + s) 0 0 ω) :
    let L : (Fin 2 → Plane) × Ω → ℝ := fun p => twoEndedHeight η d v ξ 0 u 0 (p.1 0) p.2
    let A : (Fin 2 → Plane) × Ω → ℝ := fun p =>
      twoEndedHeight η d v ξ u (u + s) (p.1 0) (p.1 1) p.2 - H
    let U : (Fin 2 → Plane) × Ω → ℝ := fun p =>
      twoEndedHeight η d v ξ (u + s) (2 * u + s) (p.1 1) 0 p.2
    let c := H + Real.log (τ * κ)
    let W := fun p => D p * L p + D p * A p + D p * U p + D p * c
    Integrable W (volume.prod P) → ∀ᵐ ω ∂P,
      (∫ z, W (z, ω)) + Real.log (Ξ ω) ≤ twoEndedHeight η d v ξ 0 (2 * u + s) 0 0 ω := by
  intro L A U c W hW
  let Z := Fin 2 → Plane
  let mass : Ω → ℝ := fun ω => volume.real {z | (z, ω) ∈ S}
  have htL : (0 : ℝ) + 2 ≤ u := by linarith only [hu]
  have htA : u + 2 ≤ u + s := by linarith only [hs]
  have htU : u + s + 2 ≤ 2 * u + s := by linarith only [hu]
  let r : Fin 4 → ℝ := ![0, u, u + s, 2 * u + s]
  let q₀ := bridgeCutDensity r 0 0
  have hr (j : Fin 3) : r j.castSucc + 2 ≤ r j.succ := by
    fin_cases j
    · exact htL
    · exact htA
    · exact htU
  have hq₀pos z : 0 < q₀ z := by
    unfold q₀ bridgeCutDensity
    apply div_pos (Finset.prod_pos fun i _ =>
      KPZ.Foundations.HeightHeat.kernel_pos (by linarith only [hr i]) _)
    apply KPZ.Foundations.HeightHeat.kernel_pos
    change 0 < 2 * u + s - 0
    linarith only [hu, hs]
  have hcq : Continuous q₀ := continuous_cut_density u s
  filter_upwards [hJ, hW.prod_left_ae] with ω hJω hw
  let T : Set Z := {z | (z, ω) ∈ S}
  have hT : MeasurableSet T := measurable_prodMk_right hSambient
  have hDK : (fun z => D (z, ω)) = T.indicator (fun _ => (mass ω)⁻¹) := by
    funext z
    by_cases hz : (z, ω) ∈ S
    · rw [indicator_of_mem (show z ∈ T from hz)]
      rw [hD, indicator_of_mem hz]
    · rw [indicator_of_notMem (show z ∉ T from hz)]
      rw [hD, indicator_of_notMem hz]
  have hL : Continuous (fun z : Z => L (z, ω)) :=
    height_continuous_comp hξ.toIsWhiteNoise hd hv htL ω (f := fun _ => 0)
      (g := fun z => z 0) continuous_const (continuous_apply 0)
  have hU : Continuous (fun z : Z => U (z, ω)) :=
    height_continuous_comp hξ.toIsWhiteNoise hd hv htU ω (f := fun z => z 1)
      (g := fun _ => 0) (continuous_apply 1) continuous_const
  have hA : Continuous (fun z : Z => A (z, ω) + H) := by
    simpa only [A, sub_add_cancel] using height_continuous_comp (η := η)
      hξ.toIsWhiteNoise hd hv htA ω (f := fun z => z 0) (g := fun z => z 1)
      (continuous_apply 0) (continuous_apply 1)
  let Y : Z → ℝ := fun z => L (z, ω) + (A (z, ω) + H) + U (z, ω)
  let Wj : Z → ℝ := fun z => D (z, ω) * (Y z + Real.log (q₀ z / D (z, ω)))
  obtain ⟨hWji, hwle⟩ := weighted_jensen_integrand hT hcK (fun z hz => hSK z ω hz)
    ((hL.add hA).add hU) hcq hq₀pos hτ hκ (hmass ω) hDK (fun z hz => hdensity z ω hz)
  change Integrable Wj at hWji
  change ∀ z, D (z, ω) * (Y z + Real.log (τ * κ)) ≤ Wj z at hwle
  have hj : (∫ z, Wj z) + Real.log (Ξ ω) ≤ twoEndedHeight η d v ξ 0 (2 * u + s) 0 0 ω := by
    have hfun : Wj = fun z => D (z, ω) *
        ((∑ j : Fin 3, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
          (cutPositions 0 0 z j.castSucc) (cutPositions 0 0 z j.succ) ω) +
            Real.log (bridgeCutDensity r 0 0 z / D (z, ω))) := by
      funext z
      rw [show (∑ j : Fin 3, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
        (cutPositions 0 0 z j.castSucc) (cutPositions 0 0 z j.succ) ω) = Y z by
          rw [cut_height_sum (η := η) (ξ := ξ) u s z ω]
          dsimp only [Y, L, A, U]
          rw [sub_add_cancel]]
    have hJ' := hJω (fun z => D (z, ω)) (hDm.comp measurable_prodMk_right)
      (fun z => hD0 _) (hDslice ω) (hfun ▸ hWji)
    rwa [← hfun] at hJ'
  refine (add_le_add_left (integral_mono hw hWji ?_) _).trans hj
  intro z
  have he : W (z, ω) = D (z, ω) * (Y z + Real.log (τ * κ)) := by
    dsimp only [W, c, Y]
    ring
  change W (z, ω) ≤ Wj z
  rw [he]
  exact hwle z

theorem concentration_join_disks (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {u s H τ κ C V M R : ℝ} (hu : 2 ≤ u) (hs : 2 ≤ s)
    (hτ : 0 < τ) (hκ : 0 < κ) (hV : 0 < V)
    (S : Set ((Fin 2 → Plane) × Ω)) (F : Set Ω) (B : Set (Fin 2 → Plane))
    (hS : MeasurableSet[(inferInstance : MeasurableSpace (Fin 2 → Plane)).prod
      (noiseSigma ξ (Icc (u + 1) (u + s - 1) ×ˢ univ))] S)
    (hF : MeasurableSet F) (hB : MeasurableSet B) (hvol : volume.real B = V)
    (hmass : ∀ ω, τ ≤ volume.real {z | (z, ω) ∈ S})
    (hoff : ∀ z ω, ω ∈ F → ((z, ω) ∈ S ↔ z ∈ B))
    (hsupp : ∀ z ω, (z, ω) ∈ S → ∀ i, ‖z i‖ ≤ R)
    (hdensity : ∀ z ω, (z, ω) ∈ S → κ ≤ bridgeCutDensity ![0, u, u + s, 2 * u + s] 0 0 z)
    (hgood : ∀ᵐ ω ∂P, ∀ᵐ z ∂volume, ω ∉ F → (z, ω) ∈ S →
      H ≤ twoEndedHeight η d v ξ u (u + s) (z 0) (z 1) ω)
    (hM : Real.sqrt (∫ ω, (twoEndedHeight η d v ξ 0 s 0 0 ω - H) ^ 2 ∂P) ≤ M)
    (Ξ : Ω → ℝ) (hΞ : Integrable (fun ω => Real.log (Ξ ω)) P)
    (hΞb : (∫ ω, |Real.log (Ξ ω)| ∂P) ≤ C)
    (hJ : let r : Fin 4 → ℝ := ![0, u, u + s, 2 * u + s]
      ∀ᵐ ω ∂P, ∀ q : (Fin 2 → Plane) → ℝ, Measurable q → (∀ z, 0 ≤ q z) →
        (∫ z, q z) = 1 →
        Integrable (fun z => q z *
          ((∑ j : Fin 3, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
            (cutPositions 0 0 z j.castSucc) (cutPositions 0 0 z j.succ) ω) +
              Real.log (bridgeCutDensity r 0 0 z / q z))) →
        (∫ z, q z *
          ((∑ j : Fin 3, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
            (cutPositions 0 0 z j.castSucc) (cutPositions 0 0 z j.succ) ω) +
              Real.log (bridgeCutDensity r 0 0 z / q z))) + Real.log (Ξ ω) ≤
          twoEndedHeight η d v ξ 0 (2 * u + s) 0 0 ω) :
    2 * meanHeight η d v P ξ u + H + Real.log (τ * κ) -
      Real.sqrt (P.real F) * M - C ≤ meanHeight η d v P ξ (2 * u + s) := by
  classical
  let Z := Fin 2 → Plane
  let J := Icc (u + 1) (u + s - 1)
  let K : Set Z := {z | ∀ i, z i ∈ Metric.closedBall (0 : Plane) R}
  have hcK : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have hK : MeasurableSet K := hcK.measurableSet
  have hKfin : volume K < ⊤ := hcK.measure_lt_top
  have hSK z ω (hz : (z, ω) ∈ S) : z ∈ K :=
    fun i => by simpa only [Metric.mem_closedBall, dist_zero_right] using hsupp z ω hz i
  have hSambient : MeasurableSet S := (sup_le_sup le_rfl (MeasurableSpace.comap_mono
    (concentration_regional_le hξ.toIsWhiteNoise))) _ hS
  let mass : Ω → ℝ := fun ω => volume.real {z | (z, ω) ∈ S}
  let D : Z × Ω → ℝ := S.indicator (fun p => (mass p.2)⁻¹)
  obtain ⟨hDm, hD0, hDslice, hDcap, hDoff⟩ :=
    concentration_uniform_density S K hSambient hSK hKfin.ne hτ hmass
  change Measurable D at hDm
  change ∀ p, 0 ≤ D p at hD0
  change ∀ ω, Integrable (fun z => D (z, ω)) ∧ (∫ z, D (z, ω)) = 1 at hDslice
  change ∀ p, D p ≤ τ⁻¹ at hDcap
  change ∀ p, p ∉ S → D p = 0 at hDoff
  have hDlog : Measurable[(inferInstance : MeasurableSpace Z).prod
      (noiseSigma ξ (J ×ˢ univ))] D := by
    let : MeasurableSpace Ω := noiseSigma ξ (J ×ˢ univ)
    exact (concentration_uniform_density S K hS hSK hKfin.ne hτ hmass).1
  have hDk z ω (hz : z ∉ K) : D (z, ω) = 0 := hDoff _ (fun h => hz (hSK z ω h))
  have hDInt : Integrable D (volume.prod P) := by
    have hh := concentration_weighted_integrable (P := P) hDm (A := fun _ => 1)
      measurable_const hK hKfin (inv_nonneg.mpr hτ.le) hD0 hDcap hDk
        (fun _ => integrable_const _) (M := 1) (fun _ => by simp)
    simpa only [mul_one] using hh
  let L : Z × Ω → ℝ := fun p => twoEndedHeight η d v ξ 0 u 0 (p.1 0) p.2
  let A : Z × Ω → ℝ := fun p => twoEndedHeight η d v ξ u (u + s) (p.1 0) (p.1 1) p.2 - H
  let U : Z × Ω → ℝ := fun p => twoEndedHeight η d v ξ (u + s) (2 * u + s) (p.1 1) 0 p.2
  have htL : (0 : ℝ) + 2 ≤ u := by linarith only [hu]
  have htA : u + 2 ≤ u + s := by linarith only [hs]
  have htU : u + s + 2 ≤ 2 * u + s := by linarith only [hu]
  have hmL : Measurable L :=
    height_joint_comp (η := η) hξ.toIsWhiteNoise hd hv htL
      (f := fun _ => 0) (g := fun z => z 0) measurable_const (measurable_pi_apply 0)
  have hmU : Measurable U :=
    height_joint_comp (η := η) hξ.toIsWhiteNoise hd hv htU
      (f := fun z => z 1) (g := fun _ => 0) (measurable_pi_apply 1) measurable_const
  have hmA : Measurable A :=
    (height_joint_comp (η := η) hξ.toIsWhiteNoise hd hv htA
      (f := fun z => z 0) (g := fun z => z 1) (measurable_pi_apply 0)
      (measurable_pi_apply 1)).sub_const H
  have hLp {a b : ℝ} (hab : a + 2 ≤ b) x y :=
    Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      a b hab x y 2 (by simp)
  have hIA z : MemLp (fun ω => A (z, ω)) 2 P := (hLp htA (z 0) (z 1)).sub (memLp_const H)
  have hM' z : Real.sqrt (∫ ω, A (z, ω) ^ 2 ∂P) ≤ M := by
    change Real.sqrt (∫ ω, (twoEndedHeight η d v ξ u (u + s) (z 0) (z 1) ω - H) ^ 2 ∂P) ≤ M
    have he := concentration_height_expectation (η := η) hξ.toIsWhiteNoise hd hv htA (z 0) (z 1)
      (f := fun t => (t - H) ^ 2) (by fun_prop)
    simp only [add_sub_cancel_left] at he
    rw [he]
    exact hM
  have hInt {W : Z × Ω → ℝ} (hW : Measurable W)
      (hp : ∀ z, MemLp (fun ω => W (z, ω)) 2 P)
      (hWmean : ∀ z, (∫ ω, |W (z, ω)| ∂P) = ∫ ω, |W (0, ω)| ∂P) :
      Integrable (fun p => D p * W p) (volume.prod P) :=
    concentration_weighted_integrable hDm hW hK hKfin (inv_nonneg.mpr hτ.le) hD0 hDcap hDk
      (fun z => (hp z).integrable (by norm_num)) (fun z => (hWmean z).le)
  have hmean {a b} (hab : a + 2 ≤ b) x y x' y' {f : ℝ → ℝ} (hf : Measurable f) :
      (∫ ω, f (twoEndedHeight η d v ξ a b x y ω) ∂P) =
        ∫ ω, f (twoEndedHeight η d v ξ a b x' y' ω) ∂P :=
    (concentration_height_expectation (η := η) hξ.toIsWhiteNoise hd hv hab x y hf).trans
      (concentration_height_expectation (η := η) hξ.toIsWhiteNoise hd hv hab x' y' hf).symm
  have hDL := hInt hmL (fun z => hLp htL 0 (z 0))
    (fun z => hmean htL 0 (z 0) 0 ((0 : Z) 0) (f := abs) (by fun_prop))
  have hDU := hInt hmU (fun z => hLp htU (z 1) 0)
    (fun z => hmean htU (z 1) 0 ((0 : Z) 1) 0 (f := abs) (by fun_prop))
  have hDA := hInt hmA hIA (fun z => hmean htA (z 0) (z 1) ((0 : Z) 0) ((0 : Z) 1)
    (f := fun t => |t - H|) (by fun_prop))
  have hDF z ω (hw : ω ∈ F) : D (z, ω) = B.indicator (fun _ => V⁻¹) z := by
    have he : {z | (z, ω) ∈ S} = B := Set.ext fun z => hoff z ω hw
    have hv' : mass ω = V := by dsimp [mass]; rw [he, hvol]
    by_cases hz : (z, ω) ∈ S
    · rw [show D (z, ω) = (mass ω)⁻¹ from indicator_of_mem hz _, hv',
        indicator_of_mem ((hoff z ω hw).mp hz)]
    · rw [hDoff _ hz, indicator_of_notMem (fun h => hz ((hoff z ω hw).mpr h))]
  have hmid := weighted_middle D A hIA hDA F hF hB hV hvol hDF
    (hgood.mono fun ω ho => ho.mono fun z hz hn => by
      by_cases hh : (z, ω) ∈ S
      · exact mul_nonneg (hD0 _) (sub_nonneg.mpr (hz hn hh))
      · rw [hDoff _ hh, zero_mul]) hM'
  have hiL := expectation_of_outer (η := η) hξ hd hv htL (J := J) (by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have h1 : u + 1 ≤ x := hx.1
    have h2 : x ≤ u - 1 := hx'.2
    linarith only [h1, h2])
    (fun z => ![0, z 0]) (by fun_prop) D hDlog hDInt hDL (fun ω => (hDslice ω).2)
  have hiU := expectation_of_outer (η := η) hξ hd hv htU (J := J) (by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have h1 : x ≤ u + s - 1 := hx.2
    have h2 : u + s + 1 ≤ x := hx'.1
    linarith only [h1, h2])
    (fun z => ![z 1, 0]) (by fun_prop) D hDlog hDInt hDU (fun ω => (hDslice ω).2)
  have hiL' : (∫ ω, (∫ z, D (z, ω) * L (z, ω)) ∂P) = meanHeight η d v P ξ u := by
    simpa only [L, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one] using hiL
  have hiU' : (∫ ω, (∫ z, D (z, ω) * U (z, ω)) ∂P) = meanHeight η d v P ξ u := by
    have ht : 2 * u + s - (u + s) = u := by ring
    simpa only [U, ht, Matrix.cons_val_zero, Matrix.cons_val_one] using hiU
  let c := H + Real.log (τ * κ)
  have hDc : Integrable (fun p => D p * c) (volume.prod P) := hDInt.mul_const c
  have hIc : (∫ ω, (∫ z, D (z, ω) * c) ∂P) = c := by
    have hh (ω : Ω) : (∫ z, D (z, ω) * c) = c := by
      rw [integral_mul_const, (hDslice ω).2, one_mul]
    simp only [hh, integral_const, probReal_univ, one_smul]
  let W := fun p : Z × Ω => D p * L p + D p * A p + D p * U p + D p * c
  have hW : Integrable W (volume.prod P) := ((hDL.add hDA).add hDU).add hDc
  have hpoint := join_ae_lower hξ hd hv hu hs hτ hκ S K hcK hSambient hSK hmass hdensity
    D rfl hDm hD0 (fun ω => (hDslice ω).2) Ξ hJ hW
  have hfin := integral_mono_ae (hW.integral_prod_right.add hΞ)
    ((hLp (a := 0) (b := 2 * u + s) (by linarith only [hu, hs]) 0 0).integrable (by norm_num)) hpoint
  simp only [Pi.add_apply] at hfin
  rw [integral_add hW.integral_prod_right hΞ] at hfin
  have hE : (∫ ω, (∫ z, W (z, ω)) ∂P) =
      (∫ ω, (∫ z, D (z, ω) * L (z, ω)) ∂P) +
      (∫ ω, (∫ z, D (z, ω) * A (z, ω)) ∂P) +
      (∫ ω, (∫ z, D (z, ω) * U (z, ω)) ∂P) + c := by
    rw [← integral_prod_symm _ hW]
    have he := integral_add ((hDL.add hDA).add hDU) hDc
    change (∫ p, W p ∂volume.prod P) = _ at he
    have hsum₁ := integral_add (hDL.add hDA) hDU
    have hsum₂ := integral_add hDL hDA
    simp only [Pi.add_apply] at he hsum₁
    rw [he, hsum₁, hsum₂, integral_prod_symm _ hDL, integral_prod_symm _ hDA,
      integral_prod_symm _ hDU, integral_prod_symm _ hDc, hIc]
  rw [hE, hiL', hiU'] at hfin
  have hlog : -C ≤ ∫ ω, Real.log (Ξ ω) ∂P := by
    have hh := integral_mono hΞ.norm.neg hΞ (fun ω => neg_abs_le (Real.log (Ξ ω)))
    change (∫ ω, -|Real.log (Ξ ω)| ∂P) ≤ _ at hh
    rw [integral_neg] at hh
    linarith only [hh, hΞb]
  change _ ≤ ∫ ω, twoEndedHeight η d v ξ 0 (2 * u + s) 0 0 ω ∂P
  dsimp [c] at hfin
  linarith only [hfin, hmid, hlog]

end KPZ
