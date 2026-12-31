module

public import KPZ.Proofs.SHF.TheoremA.Sequence
public import KPZ.Proofs.SHF.TheoremA.TransferRest
import KPZ.Proofs.SHF.Units.Pathwise
import KPZ.Proofs.Closed.FoundationsFlowTransform

/-!
# Corollary 4.2: two-future data in the unit `R_*(θ)` (`04-stationary.tex:7-12`)

As for Theorem A (`KPZ.SHF.theoremA_of`): a tail of two-future data is read in the unit
`R = R_*(θ)`, where it is two-future data at `θ_*` with (e.seq).
* `tailTwo S N`: the tail `k ↦ S_{k+N}`; `conclusions_of_tailTwo` (definitional).
* `rescaleTwo S hR hdl`: the rescaled data; the first part is `TheoremAProof.rescaleSeq`, the second
  noises are the image noises `unitNoiseTo` (regular white noises: `white_unitNoiseTo`; still
  independent of the first noises: `noiseSigma_unitNoiseTo_le`).
* `measure2_rescale`, `kernels2_rescale`: the measures and the kernels of the second future are
  those of the rescaled data, dilated (`ν^{(k),2}_t = D_R ν'^{(k),2}_{t/R²}` almost surely, by the
  flow in another unit, `Foundations.flowTransform`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TwoFuturesProof

open TheoremAProof

variable {η : Mollifier}

section Noise

variable {l l' : ℝ≥0∞} {Ω : Type}

/-- The image noise is a function of the noise. -/
public theorem noiseSigma_unitNoiseTo_le (l' : ℝ≥0∞) (R : ℝ) (ξ : NoiseSpace l → Ω → ℝ) :
    noiseSigma (unitNoiseTo l' R ξ) univ ≤ noiseSigma ξ univ :=
  iSup₂_le fun h _ => le_iSup₂_of_le (f := fun (h : NoiseSpace l)
      (_ : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ univ → h p = 0) =>
        MeasurableSpace.comap (ξ h) inferInstance)
    (noisePullback l l' (spaceTimeUnitChange R) (R⁻¹ ^ 2) h)
    (ae_of_all _ fun p hp => absurd (mem_univ p) hp) le_rfl

/-- The kernels in another unit (`Units.kernelFlow_eq_dilate`). -/
public theorem kernelFlow_unitNoiseTo [MeasurableSpace Ω] {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ξ : NoiseSpace l → Ω → ℝ) {R : ℝ} (hR : 0 < R) (hl' : l' = l / ENNReal.ofReal R) :
    kernelFlow η d v ξ = dilate R (kernelFlow η (d / R) v (unitNoiseTo l' R ξ)) := by
  subst hl'
  funext s t ω
  exact Units.kernelFlow_eq_dilate η hd hv ξ hR s t ω

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
  {R : ℝ}

/-- The image noise is a regular white noise. -/
public theorem white_unitNoiseTo (hl : 0 < l) (hξ : IsRegularWhiteNoise l ξ P) (hR : 0 < R)
    (hl' : l' = l / ENNReal.ofReal R) : IsRegularWhiteNoise l' (unitNoiseTo l' R ξ) P := by
  subst hl'
  exact isRegularWhiteNoise_unit hl hξ hR

/-- The flow in another unit (`Foundations.flowTransform`, part 3). -/
public theorem flow_unitNoiseTo {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hR : 0 < R)
    (hl' : l' = l / ENNReal.ofReal R) {s t : ℝ} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flow η (d / R) v (unitNoiseTo l' R ξ) (s / R ^ 2) (t / R ^ 2) (dilateHeight R h) ω =
        dilateHeight R (flow η d v ξ s t h ω) := by
  subst hl'
  exact (Foundations.flowTransform η d v l hd hv hdl hlt Ω P ξ hξ s t hst).2.2 R hR

end Noise

/-- The tail `k ↦ S_{k+N}` of two-future data. -/
@[expose] public def tailTwo {R : ℝ} (S : TwoFutureSequence η R) (N : ℕ) :
    TwoFutureSequence η R where
  toStationarySequence := tailSeq S.toStationarySequence N
  ξ' k := S.ξ' (k + N)
  white' k := S.white' (k + N)
  indep' k := S.indep' (k + N)

public theorem conclusions_of_tailTwo {θ : ℝ} {S : TwoFutureSequence η (unitLength η θ)}
    {N : ℕ} {φ : ℕ → ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν1 ν2 : ℝ≥0 → Ω → Measure Plane} {Z1 Z2 : Flow Ω}
    {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (h : TwoFutureConclusions η θ (tailTwo S N) φ P ν1 ν2 Z1 Z2 Ψ) :
    TwoFutureConclusions η θ S (fun k => φ k + N) P ν1 ν2 Z1 Z2 Ψ := h

/-- Two-future data in the unit of length `R`. -/
@[expose] public noncomputable def rescaleTwo {R : ℝ} (S : TwoFutureSequence η R) (hR : 0 < R)
    (hdl : ∀ k, S.eps k ≤ S.side k) : TwoFutureSequence η (unitLength η (thetaStar η)) where
  toStationarySequence := rescaleSeq S.toStationarySequence hR hdl
  ξ' k := unitNoiseTo (ENNReal.ofReal (S.side k / R)) R (S.ξ' k)
  white' k := white_unitNoiseTo (ENNReal.ofReal_pos.2 ((S.eps_pos k).trans_le (hdl k)))
    (S.white' k) hR (ENNReal.ofReal_div_of_pos hR)
  indep' k := indep_of_indep_of_le_right (indep_of_indep_of_le_left (S.indep' k)
    (noiseSigma_unitNoiseTo_le _ R _)) (noiseSigma_unitNoiseTo_le _ R _)

/-- `ν_t = D_R ν'_{t/R²}` for the measures of any heights. -/
public theorem heightMeasure_dilate {R : ℝ} (hR : 0 < R) {Ω : Type*} (G : ℝ → Ω → Height)
    (t : ℝ≥0) (ω : Ω) :
    heightMeasure G R t ω = dilateMeasure R
      (heightMeasure (fun t ω => dilateHeight R (G (R ^ 2 * t) ω)) 1 (tdiv R t) ω) := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  rw [heightMeasure, heightMeasure, dilateMeasure_withDensity hR]
  congr 1
  funext x
  rw [one_pow, mul_zero, smoothedHeight_dilate hR, dilateHeight_apply, coe_tdiv,
    mul_div_cancel₀ _ h2, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

variable {R : ℝ} (S : TwoFutureSequence η R) (hR : 0 < R) (hdl : ∀ k, S.eps k ≤ S.side k)
  (k : ℕ)

/-- The kernels of the second noises are those of the rescaled data, dilated. -/
public theorem kernels2_rescale :
    kernelFlow η (S.eps k) (S.v k) (S.ξ' k) =
      dilate R (kernelFlow η ((rescaleTwo S hR hdl).eps k) ((rescaleTwo S hR hdl).v k)
        ((rescaleTwo S hR hdl).ξ' k)) :=
  kernelFlow_unitNoiseTo (S.eps_pos k) (S.v_pos k).le (S.ξ' k) hR (ENNReal.ofReal_div_of_pos hR)

/-- The second future in the unit `R`: `H'^{(k),2}_t(x) = H^{(k),2}_{R² t}(R x)`, almost surely. -/
public theorem height2_rescale (t : ℝ) :
    ∀ᵐ ω ∂S.P k, (rescaleTwo S hR hdl).H2 k t ω = dilateHeight R (S.H2 k (R ^ 2 * t) ω) := by
  have h2 : 0 < R ^ 2 := pow_pos hR 2
  have := S.prob k
  rcases le_or_gt t 0 with ht | ht
  · have ht' : R ^ 2 * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le ht
    refine ae_of_all _ fun ω => ?_
    simp only [TwoFutureSequence.H2, ht, ht', ↓reduceIte]
    rfl
  · have ht' : ¬ R ^ 2 * t ≤ 0 := not_le.2 (mul_pos h2 ht)
    filter_upwards [flow_unitNoiseTo (η := η) (S.eps_pos k) (S.v_pos k).le
      (ENNReal.ofReal_le_ofReal (hdl k)) ENNReal.ofReal_lt_top (S.white' k) hR
      (ENNReal.ofReal_div_of_pos hR) (mul_pos h2 ht).le,
      ae_isPeriodic (S.stationary k) 0] with ω hω hp
    have e := hω _ hp
    rw [zero_div, mul_div_cancel_left₀ _ h2.ne'] at e
    simp only [TwoFutureSequence.H2, not_le.2 ht, ht', ↓reduceIte]
    change flow η (S.eps k / R) (S.v k) (unitNoiseTo (ENNReal.ofReal (S.side k / R)) R (S.ξ' k))
      0 t (dilateHeight R (S.H k (R ^ 2 * 0) ω)) ω = _
    rw [mul_zero]
    exact e

/-- The measures of the second future are those of the rescaled data, dilated, almost surely. -/
public theorem measure2_rescale (t : ℝ≥0) :
    (fun ω => heightMeasure (S.H2 k) R t ω) =ᵐ[S.P k] fun ω => dilateMeasure R
      (heightMeasure ((rescaleTwo S hR hdl).H2 k) (unitLength η (thetaStar η)) (tdiv R t) ω) := by
  filter_upwards [height2_rescale S hR hdl k (tdiv R t), height2_rescale S hR hdl k 0] with ω h1 h0
  have h1' : (rescaleTwo S hR hdl).H2 k (tdiv R t) ω =
      dilateHeight R (S.H2 k (R ^ 2 * (tdiv R t)) ω) := h1
  have h0' : (rescaleTwo S hR hdl).H2 k 0 ω = dilateHeight R (S.H2 k (R ^ 2 * 0) ω) := h0
  rw [heightMeasure_dilate hR]
  simp only [heightMeasure, h1', h0', unitLength_thetaStar']

end KPZ.SHF.TwoFuturesProof
