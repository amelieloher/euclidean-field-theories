module

public import KPZ.Statements.Sec06.ObservationExpansion
public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.Futures.Variation
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-! The zero-position observation with one height factor, used in
Step 3 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

open Futures

public theorem variation_readout {n : ℕ} (ν : PositionMeasures n) {f : (Fin n → Plane) → ℝ}
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hf : ∀ X, |f X| ≤ M)
    (hν : weightedVariation 1 ν ≤ ENNReal.ofReal K) :
    |integrateSigned ν f| ≤ M * K := by
  refine (signedIntegral_abs_bound ν hf).trans (mul_le_mul_of_nonneg_left ?_ hM)
  rw [variation_one] at hν
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hν).trans_eq (ENNReal.toReal_ofReal hK)

public theorem expansion_readout {n k : ℕ} {u C M : ℝ}
    (hu : 0 ≤ u) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {ν : PositionMeasures n} {a : ℕ → PositionMeasures n} {f : (Fin n → Plane) → ℝ}
    (hf : Measurable f) (hb : ∀ X, |f X| ≤ M)
    (h : ExpansionError (weightedVariation 1) k C u ν a) :
    |integrateSigned ν f - expansionPolynomial k u (fun j => integrateSigned (a j) f)| ≤
      M * C * u ^ (k + 1) := by
  have he : integrateSigned (ν - expansionPolynomial k u a) f =
      integrateSigned ν f - expansionPolynomial k u (fun j => integrateSigned (a j) f) := by
    unfold expansionPolynomial integrateSigned
    rw [VectorMeasure.integral_sub_vectorMeasure (signedIntegrable_bounded _ hf hb)
      (signedIntegrable_bounded _ hf hb),
      VectorMeasure.integral_finsetSum_vectorMeasure
        (fun j _ => signedIntegrable_bounded (u ^ j • a j) hf hb)]
    simp only [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  rw [← he, mul_assoc]
  exact variation_readout _ hM (mul_nonneg hC (pow_nonneg hu _)) hb h

private theorem variation_le_exponential {n : ℕ} {l : ℝ≥0∞}
    (ν : PositionMeasures n) {C : ℝ} (hC : 0 < C)
    (h : (∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i : Fin n, torusNorm l (X i)) ^ 2 / C))
          ∂ν.totalVariation) ≤ ENNReal.ofReal C) :
    weightedVariation 1 ν ≤ ENNReal.ofReal C := by
  refine (lintegral_mono ?_).trans h
  intro X
  simp only [Pi.one_apply]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (div_nonneg (sq_nonneg _) hC.le))

private def heightShape : ObservationShape := ⟨0, 0, 0, 0, 1, 0⟩

private theorem first_noise_marginal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure Height} [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Height × (Ω × Ω) => (z.1, z.2.1))
      (observationInputLaw μ P) (μ.prod P) := by
  refine ⟨measurable_fst.prodMk measurable_snd.fst, ?_⟩
  have he := Measure.map_prod_map μ (P.prod P) (f := id) (g := Prod.fst)
    measurable_id measurable_fst
  rw [Measure.map_id, (measurePreserving_fst (μ := P) (ν := P)).map_eq] at he
  exact he.symm

public theorem height_observation_expansion (H : ObservationExpansion.Stmt)
    (η : Mollifier) (k : ℕ) :
    ∃ U σ D : ℝ, 0 < U ∧ 0 < σ ∧ 0 < D ∧
    ∃ (A : ℝ → ℝ≥0∞ → ℕ → ℝ) (B : ℕ → ℝ),
      B 0 = 0 ∧
      (∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        A d l 0 = 0 ∧ ExpansionCoefficients (fun x => ‖x‖ₑ) k D σ d l.toReal (A d l) B) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v, WeakCoupling η U d v →
        ∀ μ, IsStationaryLaw η d v l μ →
        let Y := fun p : Height × Ω => valueAlong η d v ξ 2 1 p.1 0 p.2
        Integrable Y (μ.prod P) ∧
        ExpansionError (fun x => ‖x‖ₑ) k D (referenceCoupling η d v)
          (∫ p, Y p ∂μ.prod P) (A d l) := by
  obtain ⟨U, σ, C, hU, hσ, hC, h⟩ := H η k 1
  obtain ⟨A, B, _, hFree, hCoeff, hExp⟩ := h heightShape (by decide)
  let f : (Fin heightShape.positions → Plane) → ℝ := fun _ => 1
  have hfm : Measurable f := measurable_const
  have hfp (l : ℝ≥0∞) : IsPeriodicTest l f := fun _ _ _ => rfl
  have hfb (X : Fin heightShape.positions → Plane) : |f X| ≤ 1 := by simp [f]
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let a d l j := integrateSigned (A d l 1 j) f
  let b j := integrateSigned (B 1 j) f
  have hz {l : ℝ≥0∞} (hl : 1 ≤ l) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) :
      integrateSigned ((if l = ⊤ then B 1 else A d l 1) 0) f = 0 := by
    have hh := (hFree 1 ht l hl d hd.1 hd.2).2.1 f hfm (hfp l) hfb
    simpa [observationFreeIntegral, heightShape] using hh
  refine ⟨U, σ, C, hU, hσ, hC, a, b, ?_, ?_, ?_⟩
  · have hh := hz (l := ⊤) le_top (d := 1) ⟨zero_lt_one, le_rfl⟩
    simpa [b] using hh
  · intro d hd l hl hlt
    refine ⟨?_, fun j hj => ?_⟩
    · simpa only [a, ite_eq_right hlt.ne] using hz hl hd
    · have hA := (hFree 1 ht l hl d hd.1 hd.2).1 j hj
      rw [ite_eq_right hlt.ne] at hA
      obtain ⟨_, hCj⟩ := hCoeff 1 ht d hd.1 hd.2 l hl hlt
      have hδ := (hCj j hj).2
      have hi := variation_readout _ zero_le_one hC.le hfb (variation_le_exponential _ hC hA)
      have hd' := hd.1
      have hδ' := variation_readout _ zero_le_one
        (show 0 ≤ C * (d ^ σ + l.toReal ^ (-σ)) by positivity) hfb hδ
      have he : integrateSigned (A d l 1 j - (B 1 j).map (projectPositions l)) f =
          a d l j - b j := by
        unfold integrateSigned a b
        rw [VectorMeasure.integral_sub_vectorMeasure (signedIntegrable_bounded _ hfm hfb)
          (signedIntegrable_bounded _ hfm hfb)]
        change integrateSigned (A d l 1 j) f -
          integrateSigned ((B 1 j).map (projectPositions l)) f = _
        rw [integrateSigned_map_bounded _ (measurable_project l _) hfm hfb, periodic_comp_project (hfp l)]
      rw [he, one_mul] at hδ'
      exact ⟨by simpa only [Real.enorm_eq_ofReal_abs, one_mul] using ENNReal.ofReal_le_ofReal hi,
        by simpa only [Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hδ'⟩
  · intro Ω _ P _ l ξ hξ hl hlt d v hweak μ hμ Y
    let : IsProbabilityMeasure μ := hμ.1
    obtain ⟨ν, hν, hνexp⟩ := hExp Ω P l ξ hξ hl hlt d v hweak μ hμ 1 ht
    obtain ⟨hi, he⟩ := hν.2 f hfm (hfp l) hfb
    let F (z : Height × (Ω × Ω)) := (z.1, z.2.1)
    have hS (z : Height × (Ω × Ω)) :
        observationSampleIntegral η d v ξ 1 heightShape f z = Y (F z) := by
      have hprob : IsProbabilityMeasure
          (Measure.pi (fun i : Fin heightShape.positions =>
            observationMaximiser η d v ξ 1 z (heightShape.group i))) := by
        have (i : Fin heightShape.positions) : IsProbabilityMeasure
            (observationMaximiser η d v ξ 1 z (heightShape.group i)) := Fin.elim0 i
        infer_instance
      have hI : (∫ X, f X ∂Measure.pi (fun i : Fin heightShape.positions =>
            observationMaximiser η d v ξ 1 z (heightShape.group i))) = 1 := by
        change (∫ _, (1 : ℝ) ∂_) = 1
        simp
      unfold observationSampleIntegral
      rw [hI]
      simp only [heightShape, pow_one, pow_zero, mul_one, Y, F, valueAlong]
      norm_num
    rw [funext hS] at hi
    simp_rw [hS] at he
    have hF : MeasurePreserving F (observationInputLaw μ P) (μ.prod P) := first_noise_marginal
    have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hweak.d_le_one).trans hl
    have hflow := Foundations.StationaryProof.measurable_flow (η := η) hweak.d_pos hweak.v_pos.le hdl hξ
      (t := 1) zero_le_one
    have hs (r : ℝ) : Measurable (fun h : Height => smoothedHeight r h 0) :=
      Foundations.maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have hYm : Measurable Y := by
      simp only [Y, valueAlong, show (2 - 1 : ℝ) = 1 by norm_num]
      exact ((hs 1).comp hflow).sub ((hs 2).comp measurable_fst)
    have hy : Integrable Y (μ.prod P) := (hF.integrable_comp hYm.aestronglyMeasurable).mp hi
    have hyint : integrateSigned ν f = ∫ p, Y p ∂μ.prod P :=
      he.trans (by
        rw [← hF.map_eq]
        exact (integral_map hF.measurable.aemeasurable hYm.aestronglyMeasurable).symm)
    refine ⟨hy, ?_⟩
    have herr := expansion_readout hweak.coupling_pos.le hC.le zero_le_one hfm hfb hνexp
    rw [hyint, one_mul] at herr
    simpa only [ExpansionError, Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal herr

end KPZ.MeasurementExpansion
