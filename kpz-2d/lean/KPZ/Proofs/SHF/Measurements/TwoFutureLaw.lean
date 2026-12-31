module

public import KPZ.Defs.SHF.Stationary
import KPZ.Proofs.Closed.FoundationsFutureLaw
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Foundations.Probability.IndepJoin
import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-!
# The law of the two futures of the `k`-th equation

Source: `paper-shf/sections/05-coupling.tex:91` (Step 2 of the proof of Proposition 5.3,
`p.meas`: "given `ν_0` the pairs ... `i = 1, 2`, are independent with the same law"), for the
mollified equation (e.kappa.k), `05-coupling.tex:30-43`.

For the data of Corollary 4.2 at any length `R₀` and `T ≥ 0`, the two futures
`(flow^{ξ}_{0,T} H₀, flow^{ξ'}_{0,T} H₀)` of `H₀ = H^{(k)}_0` have the law of
`(flow^{ξ}_{0,T}(h, ω₁), flow^{ξ}_{0,T}(h, ω₂))` under `μ₀ ⊗ P ⊗ P`, `μ₀` the law of `H₀`
(`futures_law`). Ingredients: `H₀` is independent of both noises after time `0`
(`start_indep_futures`, from the past measurability of `H₀`, the independence of past and future
noise, the independence of the two noises and `indepJoin`); the freezing of `H₀`
(`futureLaw`, two noises); for a fixed periodic `h` the two flows are independent (functions of
independent noises, `flowBasic`) with the same law (`fixed_flow_law`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

open Foundations UniformBoundsProof

variable {η : Mollifier} {R₀ : ℝ}

/-- `A ⊥ B` and `C ⊥ (A ∨ B)` give `A ⊥ (B ∨ C)`. -/
theorem indep_left_join {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : MeasurableSpace Ω} (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (hC : C ≤ mΩ) (hAB : Indep A B P) (hCAB : Indep C (A ⊔ B) P) : Indep A (B ⊔ C) P := by
  let _ : MeasurableSpace Ω := mΩ
  have hall := indepJoin Ω P A B C hA hB hC hAB hCAB
  have hh := indep_iSup_of_disjoint
    (show ∀ i : Fin 3, (![A, B, C] : Fin 3 → MeasurableSpace Ω) i ≤ mΩ by
      intro i
      fin_cases i
      exacts [hA, hB, hC])
    hall (S := {0}) (T := {1, 2}) (by simp)
  simpa only [iSup_insert, iSup_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] using hh

/-- Independence of `σ(φ)` passes to an almost surely equal `Z`. -/
theorem indep_comap_congr {Ω E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Z φ : Ω → E} (he : Z =ᵐ[P] φ) {M : MeasurableSpace Ω}
    (h : Indep (MeasurableSpace.comap φ mE) M P) : Indep (MeasurableSpace.comap Z mE) M P := by
  have hid : MeasurableSpace.comap (id : Ω → Ω) M = M := MeasurableSpace.comap_id
  have hp : @IndepFun Ω E Ω mΩ mE M φ id P := by
    change Indep (MeasurableSpace.comap φ mE) (MeasurableSpace.comap (id : Ω → Ω) M) P
    rw [hid]
    exact h
  have hp' : @IndepFun Ω E Ω mΩ mE M Z id P := hp.congr he.symm EventuallyEq.rfl
  change Indep (MeasurableSpace.comap Z mE) (MeasurableSpace.comap (id : Ω → Ω) M) P at hp'
  rwa [hid] at hp'

/-- The start `H₀` is independent of both noises after time `0`. -/
theorem start_indep_futures (S : TwoFutureSequence η R₀) (k : ℕ) :
    Indep (MeasurableSpace.comap (S.H k 0) inferInstance)
      (⨆ i, noiseSigma (![S.ξ k, S.ξ' k] i) (Ici (0 : ℝ) ×ˢ (univ : Set Plane))) (S.P k) := by
  obtain ⟨φ₀, hm, he⟩ := (S.stationary k).past 0
  have hH : S.H k 0 =ᵐ[S.P k] φ₀ := (center_initial (S.stationary k)).symm.trans he
  have hw := (S.white k).toIsWhiteNoise
  have hw' := (S.white' k).toIsWhiteNoise
  have hA : MeasurableSpace.comap φ₀ inferInstance ≤ noiseSigma (S.ξ k) (Iic 0 ×ˢ univ) :=
    measurable_iff_comap_le.mp hm
  have hABC : Indep (MeasurableSpace.comap φ₀ inferInstance)
      (noiseSigma (S.ξ k) (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) ⊔
        noiseSigma (S.ξ' k) (Ici (0 : ℝ) ×ˢ (univ : Set Plane))) (S.P k) :=
    indep_left_join (hA.trans (Regional.noiseSigma_le hw)) (Regional.noiseSigma_le hw)
      (Regional.noiseSigma_le hw') (indep_of_indep_of_le_left (Pullback.time_indep hw 0) hA)
      (indep_of_indep_of_le_right (indep_of_indep_of_le_left (S.indep' k)
        (Regional.noiseSigma_mono (subset_univ _)))
        (sup_le (hA.trans (Regional.noiseSigma_mono (subset_univ _)))
          (Regional.noiseSigma_mono (subset_univ _))))
  have hsup : (⨆ i, noiseSigma (![S.ξ k, S.ξ' k] i) (Ici (0 : ℝ) ×ˢ (univ : Set Plane))) =
      noiseSigma (S.ξ k) (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) ⊔
        noiseSigma (S.ξ' k) (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      fin_cases i
      exacts [le_sup_left, le_sup_right]
    · exact sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl)
  rw [hsup]
  exact indep_comap_congr hH hABC

/-- From a fixed periodic height the two flows are independent with the same law. -/
theorem futures_fixed_law (S : TwoFutureSequence η R₀) {k : ℕ}
    (hdl : ENNReal.ofReal (S.eps k) ≤ ENNReal.ofReal (S.side k)) {T : ℝ} (hT : 0 ≤ T)
    {h : Height} (hh : IsPeriodic (ENNReal.ofReal (S.side k)) h) :
    (S.P k).map (fun ω => (flow η (S.eps k) (S.v k) (S.ξ k) 0 T h ω,
        flow η (S.eps k) (S.v k) (S.ξ' k) 0 T h ω)) =
      ((S.P k).map (flow η (S.eps k) (S.v k) (S.ξ k) 0 T h)).prod
        ((S.P k).map (flow η (S.eps k) (S.v k) (S.ξ k) 0 T h)) := by
  have hlt : ENNReal.ofReal (S.side k) < ⊤ := ENNReal.ofReal_lt_top
  have hb := flowBasic η (S.eps k) (S.v k) _ (S.eps_pos k) (S.v_pos k).le hdl hlt (S.Ω k)
    (S.P k) (S.ξ k) (S.white k) 0 T hT
  have hb' := flowBasic η (S.eps k) (S.v k) _ (S.eps_pos k) (S.v_pos k).le hdl hlt (S.Ω k)
    (S.P k) (S.ξ' k) (S.white' k) 0 T hT
  obtain ⟨Ψ, hΨm, hΨ⟩ := hb.2.1
  obtain ⟨Ψ', hΨm', hΨ'⟩ := hb'.2.1
  have hf : Measurable (fun ω => flow η (S.eps k) (S.v k) (S.ξ k) 0 T h ω) :=
    StationaryProof.measurable_random_flow (η := η) (S.eps_pos k) (S.v_pos k).le hdl (S.white k)
      hT (measurable_const (a := h))
  have hf' : Measurable (fun ω => flow η (S.eps k) (S.v k) (S.ξ' k) 0 T h ω) :=
    StationaryProof.measurable_random_flow (η := η) (S.eps_pos k) (S.v_pos k).le hdl
      (S.white' k) hT (measurable_const (a := h))
  have hg : Measurable[noiseSigma (S.ξ k) (Icc 0 T ×ˢ univ)] (fun ω => Ψ ((T, h), ω)) := by
    let : MeasurableSpace (S.Ω k) := noiseSigma (S.ξ k) (Icc 0 T ×ˢ univ)
    exact hΨm.comp measurable_prodMk_left
  have hg' : Measurable[noiseSigma (S.ξ' k) (Icc 0 T ×ˢ univ)] (fun ω => Ψ' ((T, h), ω)) := by
    let : MeasurableSpace (S.Ω k) := noiseSigma (S.ξ' k) (Icc 0 T ×ˢ univ)
    exact hΨm'.comp measurable_prodMk_left
  have he : flow η (S.eps k) (S.v k) (S.ξ k) 0 T h =ᵐ[S.P k] fun ω => Ψ ((T, h), ω) := by
    filter_upwards [hΨ T ⟨hT, le_rfl⟩] with ω hω
    exact hω h hh
  have he' : flow η (S.eps k) (S.v k) (S.ξ' k) 0 T h =ᵐ[S.P k] fun ω => Ψ' ((T, h), ω) := by
    filter_upwards [hΨ' T ⟨hT, le_rfl⟩] with ω hω
    exact hω h hh
  have hi : IndepFun (fun ω => Ψ ((T, h), ω)) (fun ω => Ψ' ((T, h), ω)) (S.P k) := by
    change Indep (MeasurableSpace.comap _ inferInstance) (MeasurableSpace.comap _ inferInstance)
      (S.P k)
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (S.indep' k).symm
      ((measurable_iff_comap_le.mp hg).trans (Regional.noiseSigma_mono (subset_univ _))))
      ((measurable_iff_comap_le.mp hg').trans (Regional.noiseSigma_mono (subset_univ _)))
  have hi' := hi.congr he.symm he'.symm
  rw [(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hf'.aemeasurable).1 hi',
    MeasurementReduction.fixed_flow_law (η := η) (S.eps_pos k) (S.v_pos k).le hdl hlt
      (S.white k) (S.white' k) hT hh]

/-- **The law of the two futures**: `(flow^{ξ}_{0,T} H₀, flow^{ξ'}_{0,T} H₀)` has the law of
`(flow^{ξ}_{0,T}(h, ω₁), flow^{ξ}_{0,T}(h, ω₂))` under `μ₀ ⊗ P ⊗ P`. -/
theorem futures_law (S : TwoFutureSequence η R₀) {k : ℕ}
    (hdl : ENNReal.ofReal (S.eps k) ≤ ENNReal.ofReal (S.side k)) {T : ℝ} (hT : 0 ≤ T) :
    (S.P k).map (fun ω => (flow η (S.eps k) (S.v k) (S.ξ k) 0 T (S.H k 0 ω) ω,
        flow η (S.eps k) (S.v k) (S.ξ' k) 0 T (S.H k 0 ω) ω)) =
      (((S.P k).map (S.H k 0)).prod ((S.P k).prod (S.P k))).map
        (fun z => (flow η (S.eps k) (S.v k) (S.ξ k) 0 T z.1 z.2.1,
          flow η (S.eps k) (S.v k) (S.ξ k) 0 T z.1 z.2.2)) := by
  set l := ENNReal.ofReal (S.side k)
  have hlt : l < ⊤ := ENNReal.ofReal_lt_top
  have hl0 : 0 < l := (ENNReal.ofReal_pos.2 (S.eps_pos k)).trans_le hdl
  have hfm := (flowBasic η (S.eps k) (S.v k) _ (S.eps_pos k) (S.v_pos k).le hdl hlt (S.Ω k)
    (S.P k) (S.ξ k) (S.white k) 0 T hT).1
  have hH := (S.stationary k).measurable 0
  have hLm : Measurable (fun ω => (flow η (S.eps k) (S.v k) (S.ξ k) 0 T (S.H k 0 ω) ω,
      flow η (S.eps k) (S.v k) (S.ξ' k) 0 T (S.H k 0 ω) ω)) :=
    (StationaryProof.measurable_random_flow (η := η) (S.eps_pos k) (S.v_pos k).le hdl
      (S.white k) hT hH).prodMk
      (StationaryProof.measurable_random_flow (η := η) (S.eps_pos k) (S.v_pos k).le hdl
        (S.white' k) hT hH)
  have hG1 : Measurable (fun z : Height × (S.Ω k × S.Ω k) =>
      flow η (S.eps k) (S.v k) (S.ξ k) 0 T z.1 z.2.1) :=
    hfm.comp (f := fun z : Height × (S.Ω k × S.Ω k) => (z.1, z.2.1))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hG2 : Measurable (fun z : Height × (S.Ω k × S.Ω k) =>
      flow η (S.eps k) (S.v k) (S.ξ k) 0 T z.1 z.2.2) :=
    hfm.comp (f := fun z : Height × (S.Ω k × S.Ω k) => (z.1, z.2.2))
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hGm : Measurable (fun z : Height × (S.Ω k × S.Ω k) =>
      (flow η (S.eps k) (S.v k) (S.ξ k) 0 T z.1 z.2.1,
        flow η (S.eps k) (S.v k) (S.ξ k) 0 T z.1 z.2.2)) := hG1.prodMk hG2
  ext s hs
  rw [Measure.map_apply hLm hs, Measure.map_apply hGm hs, Measure.prod_apply (hGm hs)]
  -- freeze the start (two noises)
  let Φ : Height × (Fin 2 → Fin 1 → Height) → ℝ≥0∞ := fun p => s.indicator 1 (p.2 0 0, p.2 1 0)
  have hΦ : Measurable Φ := by
    refine (measurable_one.indicator hs).comp (Measurable.prodMk ?_ ?_)
    · exact (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp measurable_snd)
    · exact (measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp measurable_snd)
  have hwh : ∀ i, IsRegularWhiteNoise l (![S.ξ k, S.ξ' k] i) (S.P k) := by
    intro i
    fin_cases i
    exacts [S.white k, S.white' k]
  have hfl := futureLaw η (S.eps k) (S.v k) l (S.eps_pos k) (S.v_pos k).le hdl hlt (S.Ω k)
    (S.P k) 2 ![S.ξ k, S.ξ' k] hwh 0 (S.H k 0) hH (periodic_ae hl0 hlt (S.stationary k) 0)
    (start_indep_futures S k) 1 (fun _ _ => T) (fun _ _ => hT) Φ hΦ
  simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one] at hfl
  have hL : (S.P k) ((fun ω => (flow η (S.eps k) (S.v k) (S.ξ k) 0 T (S.H k 0 ω) ω,
      flow η (S.eps k) (S.v k) (S.ξ' k) 0 T (S.H k 0 ω) ω)) ⁻¹' s) =
      ∫⁻ ω, s.indicator 1 (flow η (S.eps k) (S.v k) (S.ξ k) 0 T (S.H k 0 ω) ω,
        flow η (S.eps k) (S.v k) (S.ξ' k) 0 T (S.H k 0 ω) ω) ∂S.P k := by
    rw [← lintegral_indicator_one (hLm hs)]
    rfl
  rw [hL, hfl]
  -- the start is periodic for its law
  have hlaw : (S.P k).map (S.H k 0) = (S.P k).map (fun ω => center l (S.H k 0 ω)) :=
    Measure.map_congr (center_initial (S.stationary k)).symm
  have hper : ∀ᵐ h : Height ∂((S.P k).map (S.H k 0)), IsPeriodic l h := by
    rw [hlaw]
    filter_upwards [((S.stationary k).law 0).2.1] with h hh
    exact hh.1
  refine lintegral_congr_ae ?_
  filter_upwards [hper] with h hh
  have hf : Measurable (fun ω => flow η (S.eps k) (S.v k) (S.ξ k) 0 T h ω) :=
    StationaryProof.measurable_random_flow (η := η) (S.eps_pos k) (S.v_pos k).le hdl (S.white k)
      hT (measurable_const (a := h))
  have hf' : Measurable (fun ω => flow η (S.eps k) (S.v k) (S.ξ' k) 0 T h ω) :=
    StationaryProof.measurable_random_flow (η := η) (S.eps_pos k) (S.v_pos k).le hdl
      (S.white' k) hT (measurable_const (a := h))
  have hpm : Measurable (fun ω => (flow η (S.eps k) (S.v k) (S.ξ k) 0 T h ω,
      flow η (S.eps k) (S.v k) (S.ξ' k) 0 T h ω)) := hf.prodMk hf'
  have h1 : (∫⁻ ω, s.indicator 1 (flow η (S.eps k) (S.v k) (S.ξ k) 0 T h ω,
      flow η (S.eps k) (S.v k) (S.ξ' k) 0 T h ω) ∂S.P k) =
      (S.P k).map (fun ω => (flow η (S.eps k) (S.v k) (S.ξ k) 0 T h ω,
        flow η (S.eps k) (S.v k) (S.ξ' k) 0 T h ω)) s := by
    rw [Measure.map_apply hpm hs, ← lintegral_indicator_one (hpm hs)]
    rfl
  rw [h1, futures_fixed_law S hdl hT hh, Measure.map_prod_map _ _ hf hf,
    Measure.map_apply (hf.prodMap hf) hs]
  rfl

end KPZ.SHF.MeasurementsProof
