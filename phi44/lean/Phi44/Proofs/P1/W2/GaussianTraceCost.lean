module

public import Phi44.Proofs.P1.W2.SharedGaussian
public import Phi44.Proofs.P1.GFF.Fourier
public import Phi44.Defs.P1.Continuum
import Phi44.Proofs.P1.W2.CountableCost
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Quadratic transport cost of two readouts of one Gaussian series
(paper lines 3397–3403). -/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Phi44.Proofs.W2

open Phi44.Proofs.GFF

local instance instGaussianTraceCost1 : MeasurableSpace Frequency := borel Frequency
local instance instGaussianTraceCost2 : BorelSpace Frequency := ⟨rfl⟩
private def dualReadout {s : ℝ} {Q : Set (Fin 4 → ℝ)}
    (T : TestFn Q →ₗ[ℝ] Frequency) (hT : ∀ u, ‖T u‖ₑ = sobolevNorm s u)
    (h : Frequency) : SobolevDual s Q :=
  ⟨fun u => ⟪T u, h⟫,
    ⟨⟨fun u v => by rw [map_add, inner_add_left],
      fun c u => by rw [map_smul, real_inner_smul_left]; rfl⟩,
      ‖h‖₊, fun u => by
        rw [← hT]
        change _ ≤ ‖h‖ₑ * ‖T u‖ₑ
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg h)]
        exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact abs_real_inner_le_norm (T u) h)⟩⟩

private theorem measurable_dualReadout {s : ℝ} {Q : Set (Fin 4 → ℝ)}
    (T : TestFn Q →ₗ[ℝ] Frequency) (hT : ∀ u, ‖T u‖ₑ = sobolevNorm s u) :
    Measurable (dualReadout T hT) := by
  change Measurable[_, MeasurableSpace.comap evalDual inferInstance] (dualReadout T hT)
  rw [measurable_comap_iff]
  exact Measurable.of_eval fun u => (innerSL ℝ (T u)).measurable

private def readoutSeries {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    (A : Frequency →L[ℝ] Frequency) (h : Summable fun i => ‖A.adjoint (e i)‖ ^ 2) :
    Lp Frequency 2 (stdGaussianSeq ι) :=
  seriesLp (fun i => A.adjoint (e i)) h

private theorem readoutSeries_eval {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    (A : Frequency →L[ℝ] Frequency) (hA : Summable fun i => ‖A.adjoint (e i)‖ ^ 2) (u : Frequency) :
    (fun ω => ⟪u, readoutSeries e A hA ω⟫) =ᵐ[stdGaussianSeq ι] ⇑(sharedNoise e (A u)) := by
  have he : (innerSL ℝ u).compLp (readoutSeries e A hA) = sharedNoise e (A u) :=
    sharedNoise_adjointSeries e A hA u
  rw [← he]
  exact ((innerSL ℝ u).coeFn_compLp' (readoutSeries e A hA)).symm

private theorem ennreal_ofReal_normSq {H : Type*} [SeminormedAddCommGroup H] (v : H) :
    ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ 2 :=
  (ENNReal.ofReal_pow (norm_nonneg v) 2).trans (congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℕ)) (ofReal_norm v))

private theorem readoutSeries_cost {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    (A : Frequency →L[ℝ] Frequency) (hA : Summable fun i => ‖A.adjoint (e i)‖ ^ 2) :
    (∫⁻ ω, ‖readoutSeries e A hA ω‖ₑ ^ 2 ∂(stdGaussianSeq ι)) =
      ∑' i, ‖A.adjoint (e i)‖ₑ ^ 2 := by
  let V := readoutSeries e A hA
  have h : ‖V‖ₑ ^ 2 = ∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂(stdGaussianSeq ι) := by
    rw [Lp.enorm_def]
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable V)
    norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
    change _ ^ ((2 : ℕ) : ℝ) = ∫⁻ ω, ‖V ω‖ₑ ^ ((2 : ℕ) : ℝ) ∂(stdGaussianSeq ι) at h
    simpa only [ENNReal.rpow_natCast] using h
  change (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂(stdGaussianSeq ι)) = _
  calc
    _ = ‖V‖ₑ ^ 2 := h.symm
    _ = ENNReal.ofReal (‖V‖ ^ 2) := (ennreal_ofReal_normSq V).symm
    _ = ENNReal.ofReal (∑' i, ‖A.adjoint (e i)‖ ^ 2) := congrArg ENNReal.ofReal (norm_sq_seriesLp _ hA)
    _ = _ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hA]
      exact tsum_congr fun i => ennreal_ofReal_normSq (A.adjoint (e i))

private theorem inner_bounded_cost (x y : Frequency) :
    ENNReal.ofReal (⟪x, y⟫ ^ 2) / ‖x‖ₑ ^ 2 ≤ ‖y‖ₑ ^ 2 := by
  apply ENNReal.div_le_of_le_mul
  rw [← ennreal_ofReal_normSq y, ← ennreal_ofReal_normSq x,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_comm ‖y‖]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2)

private theorem measurable_pullPair {X Y V : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
    (f : X → Y) (c : Y × Y → V) (hf : Measurable f) (hc : Measurable c) :
    Measurable (fun z : X × Y => c (f z.1, z.2)) :=
  hc.comp ((hf.comp measurable_fst).prodMk measurable_snd)

private theorem measurable_pullCost {s R : ℝ} {Q : Set (Fin 4 → ℝ)}
    (hU : Measurable (rescaledDual s R Q)) :
    Measurable (fun z : Field × SobolevDual s Q => sobolevDualDistSq (rescaledDual s R Q z.1) z.2) :=
  measurable_pullPair (rescaledDual s R Q)
    (fun z : SobolevDual s Q × SobolevDual s Q => sobolevDualDistSq z.1 z.2) hU
    (CountableCost.measurable_sobolevDualDistSq (s := s) (Q := Q))

private theorem cost_from_ae {ι : Type*} {s R : ℝ} {Q : Set (Fin 4 → ℝ)}
    (T : TestFn Q →ₗ[ℝ] Frequency) (hT : ∀ u, ‖T u‖ₑ = sobolevNorm s u)
    (Ψ : (ι → ℝ) → Field) (U : (ι → ℝ) → SobolevDual s Q) (W : (ι → ℝ) → Frequency)
    (hpair : ∀ u : TestFn Q,
      (fun ω => evalDual (rescaledDual s R Q (Ψ ω)) u - evalDual (U ω) u)
        =ᵐ[stdGaussianSeq ι] fun ω => ⟪T u, W ω⟫) :
    ∀ᵐ ω ∂(stdGaussianSeq ι), sobolevDualDistSq (rescaledDual s R Q (Ψ ω)) (U ω) ≤ ‖W ω‖ₑ ^ 2 := by
  obtain ⟨S, hS, hcost⟩ := CountableCost.exists_countable_cost_tests s Q
  have : Countable S := hS.to_subtype
  have halmost := (ae_all_iff.2 (fun u : S => hpair u.1))
  filter_upwards [halmost] with ω hω
  rw [hcost]
  refine iSup_le fun u => ?_
  change ENNReal.ofReal ((evalDual (rescaledDual s R Q (Ψ ω)) u.1 - evalDual (U ω) u.1) ^ 2) /
    sobolevNorm s u.1 ^ 2 ≤ ‖W ω‖ₑ ^ 2
  rw [hω u, ← hT]
  exact inner_bounded_cost (T u.1) (W ω)

private theorem push_cost {ι : Type*} {s R : ℝ} {Q : Set (Fin 4 → ℝ)}
    (hU : Measurable (rescaledDual s R Q))
    {Z : (ι → ℝ) → Field × SobolevDual s Q} (hmZ : AEMeasurable Z (stdGaussianSeq ι))
    (W : (ι → ℝ) → Frequency)
    (h : ∀ᵐ ω ∂(stdGaussianSeq ι),
      sobolevDualDistSq (rescaledDual s R Q (Z ω).1) (Z ω).2 ≤ ‖W ω‖ₑ ^ 2) :
    (∫⁻ z, sobolevDualDistSq (rescaledDual s R Q z.1) z.2 ∂(stdGaussianSeq ι).map Z) ≤
      ∫⁻ ω, ‖W ω‖ₑ ^ 2 ∂(stdGaussianSeq ι) := by
  let c (z : Field × SobolevDual s Q) := sobolevDualDistSq (rescaledDual s R Q z.1) z.2
  have hm : Measurable c := measurable_pullCost hU
  change (∫⁻ z, c z ∂(stdGaussianSeq ι).map Z) ≤ _
  rw [lintegral_map' hm.aemeasurable hmZ]
  exact lintegral_mono_ae h

/-- Joint Gaussian readouts with exact continuum covariance and a cost
bounded by the trace of the difference covariance. -/
theorem gaussianTraceCoupling {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    {s R ν : ℝ} {Q : Set (Fin 4 → ℝ)}
    (T : TestFn Q →ₗ[ℝ] Frequency) (hT : ∀ u, ‖T u‖ₑ = sobolevNorm s u)
    (k : Site → Frequency) (A D : Frequency →L[ℝ] Frequency)
    (hA : Summable fun i => ‖A.adjoint (e i)‖ ^ 2) (hD : Summable fun i => ‖D.adjoint (e i)‖ ^ 2)
    (hν : ∀ u, ‖A (T u)‖ₑ ^ 2 = gffVariance ν u)
    (hU : Measurable (rescaledDual s R Q))
    (hTest : ∀ u : TestFn Q, ∃ v : Site →₀ ℝ,
      (∀ φ : Field, evalDual (rescaledDual s R Q φ) u = finsuppPairing v φ) ∧
        v.sum (fun x c => c • k x) = A (T u) + D (T u)) :
    ∃ P : Measure (Field × SobolevDual s Q), IsProbabilityMeasure P ∧
      IsCenteredGaussianField (P.map Prod.fst) (fun x y => ⟪k x, k y⟫) ∧
      IsContinuumGFFLaw ν (P.map Prod.snd) ∧
      (∫⁻ z, sobolevDualDistSq (rescaledDual s R Q z.1) z.2 ∂P) ≤
        ∑' i, ‖D.adjoint (e i)‖ₑ ^ 2 := by
  let Ψ := sharedGaussianField e k
  let U (ω : ι → ℝ) := dualReadout T hT (readoutSeries e A hA ω)
  let W := readoutSeries e D hD
  have hmΨ : AEMeasurable Ψ (stdGaussianSeq ι) := aemeasurable_sharedGaussianField e k
  have hmU : AEMeasurable U (stdGaussianSeq ι) :=
    (measurable_dualReadout T hT).comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable
  let Z (ω : ι → ℝ) := (Ψ ω, U ω)
  have hmZ : AEMeasurable Z (stdGaussianSeq ι) := hmΨ.prodMk hmU
  let P := (stdGaussianSeq ι).map Z
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hmZ).2 inferInstance
  have hfst : P.map Prod.fst = (stdGaussianSeq ι).map Ψ :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmZ
  have hsnd : P.map Prod.snd = (stdGaussianSeq ι).map U :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hmZ
  refine ⟨P, hP, hfst.symm ▸ sharedGaussianField_law e k, ?_, ?_⟩
  · rw [hsnd]
    refine ⟨(Measure.isProbabilityMeasure_map_iff hmU).2 inferInstance, fun u => ?_⟩
    have hu : Measurable (fun z : SobolevDual s Q => evalDual z u) :=
      (measurable_pi_apply u).comp measurable_evalDual
    change (_ : Measure (SobolevDual s Q)).map (fun z => evalDual z u) = _
    rw [AEMeasurable.map_map_of_aemeasurable hu.aemeasurable hmU]
    have he : (fun z : SobolevDual s Q => evalDual z u) ∘ U =
        fun ω => ⟪T u, readoutSeries e A hA ω⟫ := rfl
    rw [he, Measure.map_congr (readoutSeries_eval e A hA (T u)), sharedNoise_map,
      ← hν, ENNReal.toNNReal_pow]
    simp only [enorm, ENNReal.toNNReal_coe]
  · have hpair (u : TestFn Q) :
        (fun ω => evalDual (rescaledDual s R Q (Ψ ω)) u - evalDual (U ω) u) =ᵐ[stdGaussianSeq ι]
          fun ω => ⟪T u, W ω⟫ := by
      obtain ⟨v, hv, hk⟩ := hTest u
      have h := sharedGaussianField_pairing e k v
      rw [hk, map_add] at h
      filter_upwards [h, Lp.coeFn_add (sharedNoise e (A (T u))) (sharedNoise e (D (T u))),
        readoutSeries_eval e A hA (T u), readoutSeries_eval e D hD (T u)] with ω h₁ h₂ h₃ h₄
      change evalDual (rescaledDual s R Q (Ψ ω)) u - ⟪T u, readoutSeries e A hA ω⟫ = _
      rw [hv, show finsuppPairing v (Ψ ω) = _ from h₁, h₂, Pi.add_apply, h₃, h₄]
      ring
    exact (push_cost hU hmZ W (cost_from_ae T hT Ψ U W hpair)).trans_eq (readoutSeries_cost e D hD)

end Phi44.Proofs.W2
