module

public import KPZ.Defs.Observation.Measurements
public import KPZ.Statements.Sec06.Covariance
import KPZ.Proofs.Observation.Law
import KPZ.Proofs.Observation.Normalization
import KPZ.Proofs.Observation.Integrals
import KPZ.Proofs.Sec06.Measurements.CovarianceBounds
import KPZ.Proofs.Sec06.Measurements.Cell
import KPZ.Proofs.Sec06.Measurements.Integration
import KPZ.Proofs.Sec06.Measurements.LinearMass
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The variance and noise expansions at a general law of observation times

Steps 1 and 2 of the proof of Proposition 6.11 of the original paper (Proposition 6.14 of paper 1,
`paper-weak/sections/06-expansion.tex:617-626`), copied from
`KPZ.MeasurementExpansion.variance_expansion` with β replaced by a law ν of observation times in
(0, 1]. The per-time expansion of the mean covariance κ_t(y) (Lemma 6.10 of the original paper, Lemma 6.13
of paper 1) is integrated against ν at y = 0 and against ν × (cell) for the noise. The
normalisations are b_ν ≥ a c_ν > 0 and c_ν > 0. For ν = δ₁ this is the paper-1 proof: κ at
the one time 1, V = κ(0)/K_1(0) and Q = ∫ κ.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Observation.Expansion

open Foundations MeasurementExpansion

private theorem readout_coefficients {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w : X → ℝ} (hw : Integrable w ν) {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    {D e : ℝ} (h : ∀ᵐ x ∂ν, |a x| ≤ D * w x ∧ |b x| ≤ D * w x ∧
      |a x - b x| ≤ D * w x * e) :
    Integrable a ν ∧ Integrable b ν ∧
    |∫ x, a x ∂ν| ≤ D * (∫ x, w x ∂ν) ∧ |∫ x, b x ∂ν| ≤ D * (∫ x, w x ∂ν) ∧
    |(∫ x, a x ∂ν) - (∫ x, b x ∂ν)| ≤ D * (∫ x, w x ∂ν) * e := by
  obtain ⟨hi, hI⟩ := integrate_bound ha.aestronglyMeasurable (hw.const_mul D) (h.mono fun _ hx => hx.1)
  obtain ⟨hj, hJ⟩ := integrate_bound hb.aestronglyMeasurable (hw.const_mul D) (h.mono fun _ hx => hx.2.1)
  have hK := (integrate_bound (ha.sub hb).aestronglyMeasurable
    ((hw.const_mul D).mul_const e) (h.mono fun _ hx => hx.2.2)).2
  rw [integral_const_mul] at hI hJ
  rw [integral_sub' hi hj, integral_mul_const, integral_const_mul] at hK
  exact ⟨hi, hj, hI, hJ, hK⟩

private theorem readout_envelope {ν : Measure ℝ} (hν : IsObservationLaw 1 ν) :
    Integrable (fun z : ℝ × Plane => envelope z.2) (ν.prod volume) := by
  let := hν.isProbabilityMeasure
  have he : Integrable envelope := integrable_one_add_norm (by norm_num [Plane])
  exact he.comp_snd ν

private theorem zero_time_pair {ν : Measure ℝ} (hν : IsObservationLaw 1 ν) :
    ∀ᵐ z : ℝ × Plane ∂ν.prod volume, z.1 ∈ Icc (0 : ℝ) 1 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
    (hν.ae_mem_Icc.mono fun _ ht => ae_of_all _ fun _ => ht)

public theorem variance_expansion (H : SmoothedCovarianceExpansion.Stmt) {ν : Measure ℝ}
    (hν : IsObservationLaw 1 ν) (η : Mollifier) (k : ℕ) :
    ∃ U σ D : ℝ, 0 < U ∧ 0 < σ ∧ 0 < D ∧
    ∃ (Aᵥ Aₙ : ℝ → ℝ≥0∞ → ℕ → ℝ) (Bᵥ Bₙ : ℕ → ℝ),
      Bᵥ 0 = 1 ∧ Bₙ 0 = 1 ∧
      (∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        Aᵥ d l 0 = 1 ∧ Aₙ d l 0 = 1 ∧
        ExpansionCoefficients (fun x => ‖x‖ₑ) k D σ d l.toReal (Aᵥ d l) Bᵥ ∧
        ExpansionCoefficients (fun x => ‖x‖ₑ) k D σ d l.toReal (Aₙ d l) Bₙ) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v, WeakCoupling η U d v →
        ∀ μ, IsStationaryLaw η d v l μ →
        let u := referenceCoupling η d v
        ExpansionError (fun x => ‖x‖ₑ) k D u (Observation.pointVariance ν η d v μ P ξ / u) (Aᵥ d l) ∧
        ExpansionError (fun x => ‖x‖ₑ) k D u (Observation.measuredNoise ν η d v μ P ξ / u) (Aₙ d l) := by
  obtain ⟨U, σ, C, hU, hσ, hC, A, B, hSupp, hM, hA, hErr⟩ := covariance_envelope H η k
  obtain ⟨a₀, _, ha₀, hNorm₀⟩ := Normalization.pointVarianceNormalization_bounds η
  have hMean : 0 < meanTime ν := hν.meanTime_pos
  let b := a₀ * meanTime ν
  have hb : 0 < b := mul_pos ha₀ hMean
  have hNorm (d : ℝ) (l : ℝ≥0∞) (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (_ : l < ⊤) :=
    hNorm₀ ν hν d l hd hd₁ hl
  let := hν.isProbabilityMeasure
  have hβae : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1 := hν.ae_mem_Icc
  let ν' := ν.prod (volume : Measure Plane)
  let V (d : ℝ) (l : ℝ≥0∞) (j : ℕ) := ∫ t, A d l j (t, 0) ∂ν
  let Vlim (j : ℕ) := ∫ t, B j (t, 0) ∂ν
  let N (d : ℝ) (l : ℝ≥0∞) (j : ℕ) := ∫ p, A d l j p ∂ν'
  let Nlim (j : ℕ) := ∫ p, B j p ∂ν'
  let w (p : ℝ × Plane) := envelope p.2
  have hw : Integrable w ν' := readout_envelope hν
  have hw₀ : Integrable (fun _ : ℝ => envelope 0) ν := integrable_const _
  have hw₁ : envelope 0 = 1 := by simp [envelope]
  have hwInt : 0 ≤ ∫ p, w p ∂ν' :=
    integral_nonneg fun p => Real.rpow_nonneg (by positivity) _
  let M := C * (1 + ∫ p, w p ∂ν')
  have hM₀ : 0 < M := mul_pos hC (by linarith)
  have hMᵥ : C ≤ M := by dsimp [M]; nlinarith only [mul_nonneg hC.le hwInt]
  have hMₙ : C * (∫ p, w p ∂ν') ≤ M := by dsimp [M]; linarith
  have hVm {d : ℝ} {l : ℝ≥0∞} {j : ℕ} (hj : j ≤ k) :
      Measurable (fun t => A d l j (t, 0)) :=
    ((hM j hj).2 d l).comp (measurable_id.prodMk measurable_const)
  have hV {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
      (j : ℕ) (hj : j ≤ k) :
      Integrable (fun t => A d l j (t,0)) ν ∧
      |V d l j| ≤ M ∧ |Vlim j| ≤ M ∧
      |V d l j - Vlim j| ≤ M * (d ^ σ + l.toReal ^ (-σ)) := by
    obtain ⟨hi, _, ha, hb', hδ⟩ := readout_coefficients hw₀ (hVm hj)
      (((hM j hj).1).comp (measurable_id.prodMk measurable_const))
      (hβae.mono fun t ht => (hA d hd l hl hlt t ht 0).2 j hj)
    simp only [hw₁, integral_const, probReal_univ, smul_eq_mul, mul_one] at ha hb' hδ
    have he : 0 ≤ d ^ σ + l.toReal ^ (-σ) :=
      add_nonneg (Real.rpow_nonneg hd.1.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    exact ⟨hi, ha.trans hMᵥ, hb'.trans hMᵥ, hδ.trans (mul_le_mul_of_nonneg_right hMᵥ he)⟩
  have hN {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
      (j : ℕ) (hj : j ≤ k) :
      Integrable (A d l j) ν' ∧ |N d l j| ≤ M ∧ |Nlim j| ≤ M ∧
      |N d l j - Nlim j| ≤ M * (d ^ σ + l.toReal ^ (-σ)) := by
    obtain ⟨hi, _, ha, hb', hδ⟩ := readout_coefficients hw ((hM j hj).2 d l) (hM j hj).1
      ((zero_time_pair hν).mono fun p hp => (hA d hd l hl hlt p.1 hp p.2).2 j hj)
    have he : 0 ≤ d ^ σ + l.toReal ^ (-σ) :=
      add_nonneg (Real.rpow_nonneg hd.1.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    exact ⟨hi, ha.trans hMₙ, hb'.trans hMₙ, hδ.trans (mul_le_mul_of_nonneg_right hMₙ he)⟩
  have hV₀ {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
      V d l 0 = pointVarianceNormalization ν η d l :=
    integral_congr_ae (hβae.mono fun t ht => (hA d hd l hl hlt t ht 0).1 (cell_origin hl))
  let s (l : ℝ≥0∞) := {p : ℝ × Plane | p.2 ∈ cell l}
  have hs (l : ℝ≥0∞) : MeasurableSet (s l) := (Maps.measurableSet_cell l).preimage measurable_snd
  have hrestrict (l : ℝ≥0∞) : ν'.restrict (s l) =
      ν.prod (volume.restrict (cell l)) := by
    have he : s l = univ ×ˢ cell l := by ext p; simp [s]
    rw [he, show ν' = ν.prod volume from rfl, ← Measure.prod_restrict, Measure.restrict_univ]
  have hsupp (d : ℝ) (l : ℝ≥0∞) (j : ℕ) (p : ℝ × Plane) (hp : p ∉ s l) :
      A d l j p = 0 :=
    hSupp d l j p hp
  have hN₀ {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
      N d l 0 = meanTime ν := by
    have hi := (hN hd hl hlt 0 (Nat.zero_le _)).1.restrict (s := s l)
    rw [hrestrict] at hi
    calc
      _ = ∫ p in s l, A d l 0 p ∂ν' := by
        rw [← integral_indicator (hs l)]
        exact integral_congr_ae (ae_of_all _ fun p => by
          by_cases hp : p ∈ s l
          · rw [indicator_of_mem hp]
          · rw [indicator_of_notMem hp, hsupp d l 0 p hp])
      _ = ∫ t, (∫ y in cell l, A d l 0 (t,y)) ∂ν := by
        rw [hrestrict, integral_prod _ hi]
      _ = _ := integral_congr_ae (hβae.mono fun t ht => by
        have hmass := (linear_covariance_cell_mass η hd.1 (zero_lt_one.trans_le hl) hlt ht.1).2
        exact (setIntegral_congr_fun (Maps.measurableSet_cell l) fun y hy =>
          (hA d hd l hl hlt t ht y).1 hy).trans hmass)
  let c := min b (meanTime ν)
  have hc : 0 < c := lt_min hb hMean
  have hVlb (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) (l : ℝ≥0∞) (hl : 1 ≤ l) (hlt : l < ⊤) : c ≤ V d l 0 :=
    (min_le_left _ _).trans ((hNorm d l hd.1 hd.2 hl hlt).2.1.trans_eq (hV₀ hd hl hlt).symm)
  have hNlb (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) (l : ℝ≥0∞) (hl : 1 ≤ l) (hlt : l < ⊤) : c ≤ N d l 0 :=
    (min_le_right _ _).trans_eq (hN₀ hd hl hlt).symm
  obtain ⟨hVfree, hVc⟩ := normalize_coefficients (X := V) (Y := Vlim) (σ := σ) hM₀ hc k
    (fun _ hd _ hl hlt j hj => (hV hd hl hlt j hj).2) hVlb
  obtain ⟨hNfree, hNc⟩ := normalize_coefficients (X := N) (Y := Nlim) (σ := σ) hM₀ hc k
    (fun _ hd _ hl hlt j hj => (hN hd hl hlt j hj).2) hNlb
  let D := 1 + M / c + M ^ 2 / c ^ 2
  have hMdiv : 0 ≤ M / c := div_nonneg hM₀.le hc.le
  have hMsq : 0 ≤ M ^ 2 / c ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD : 0 < D := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos hMdiv) hMsq
  have hDc : M / c ≤ D := le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) hMsq
  refine ⟨U, σ, D, hU, hσ, hD, (fun d l j => V d l j / V d l 0),
    (fun d l j => N d l j / N d l 0), (fun j => if j = 0 then 1 else Vlim j / max c (Vlim 0)),
    (fun j => if j = 0 then 1 else Nlim j / max c (Nlim 0)), hVfree, hNfree, ?_, ?_⟩
  · intro d hd l hl hlt
    exact ⟨(hVc d hd l hl hlt).1, (hNc d hd l hl hlt).1,
      (hVc d hd l hl hlt).2, (hNc d hd l hl hlt).2⟩
  · intro Ω _ P _ l ξ hξ hl hlt d v hweak μ hμ u
    have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨hweak.d_pos, hweak.d_le_one⟩
    have hu : 0 < u := hweak.coupling_pos
    obtain ⟨_, _, _, hiV, hiN, eV, eN⟩ := Integrals.variance_integrals hξ hl hlt hd hweak.v_pos hμ hν
    let κ (t : ℝ) (y : Plane) := stationaryMeanCovariance η d v μ P ξ t 1 0 y
    have hVerr := integrate_expansion (s := univ) MeasurableSet.univ k hu hw₀
      (show IntegrableOn (fun t => κ t 0) univ ν from hiV.integrableOn)
      (fun j hj => (hV hd hl hlt j hj).1) (by simp) (D := C) (by
        rw [Measure.restrict_univ]
        exact hβae.mono fun t ht => hErr Ω P l ξ hξ hl hlt d v hweak μ hμ t ht 0 (cell_origin hl))
    simp only [Measure.restrict_univ, hw₁, integral_const, probReal_univ, smul_eq_mul,
      mul_one] at hVerr
    have hNerr := integrate_expansion (hs l) k hu hw
      (show IntegrableOn (fun p => κ p.1 p.2) (s l) ν' from by
        unfold IntegrableOn
        rw [hrestrict]
        exact hiN)
      (fun j hj => (hN hd hl hlt j hj).1) (fun j _ => hsupp d l j) (D := C) (by
        rw [hrestrict]
        have hae : ∀ᵐ p : ℝ × Plane ∂ν.prod (volume.restrict (cell l)),
            p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ cell l :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (Maps.measurableSet_cell l))).mpr
            (hβae.mono fun t ht => (ae_restrict_mem (Maps.measurableSet_cell l)).mono fun _ hy => ⟨ht,hy⟩)
        exact hae.mono fun p hp => hErr Ω P l ξ hξ hl hlt d v hweak μ hμ p.1 hp.1 p.2 hp.2)
    have hRest : C * (∫ p in s l, w p ∂ν') ≤ M :=
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hw (ae_of_all _ fun p =>
        Real.rpow_nonneg (by positivity) _)) hC.le).trans hMₙ

    have rV := normalize_remainder k hu hc (hVlb d hd l hl hlt)
      (hVerr.trans (mul_le_mul_of_nonneg_right hMᵥ (pow_nonneg hu.le _)))
    have rN := normalize_remainder k hu hc (hNlb d hd l hl hlt)
      (hNerr.trans (mul_le_mul_of_nonneg_right hRest (pow_nonneg hu.le _)))
    unfold ExpansionError at rN
    rw [hrestrict] at rN
    have eqV : Observation.pointVariance ν η d v μ P ξ / u =
        ((∫ t, κ t 0 ∂ν) / u) / V d l 0 := by
      rw [eV, hV₀ hd hl hlt]
      exact div_right_comm _ _ _
    have eqN : Observation.measuredNoise ν η d v μ P ξ / u =
        ((∫ p, κ p.1 p.2 ∂ν.prod (volume.restrict (cell l))) / u) / N d l 0 := by
      rw [eN, hN₀ hd hl hlt]
      exact div_right_comm _ _ _
    rw [eqV, eqN]
    exact ⟨rV.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDc (pow_nonneg hu.le _))),
      rN.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDc (pow_nonneg hu.le _)))⟩

end KPZ.Observation.Expansion
