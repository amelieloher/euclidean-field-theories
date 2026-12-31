module

public import KPZ.Statements.SHF.Stationary
public import KPZ.Proofs.SHF.TheoremA.StationaryUnits
public import KPZ.Proofs.SHF.TheoremA.Obs
import KPZ.Proofs.SHF.Units.Pathwise
import KPZ.Proofs.SHF.Scaling
import KPZ.Proofs.SHF.Measurements.SeqFacts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The data of Theorem A in the unit `R_*(θ)` (`04-stationary.tex:7-12`)

* `tailSeq S N`: the sequence `k ↦ S_{k+N}`; its conclusions along `φ` are those of `S` along
  `k ↦ φ k + N` (`conclusions_of_tail`, definitional).
* `rescaleSeq S hR hdl`: for `S` of length `R = R_*(θ)`, the sequence in the unit of length `R`:
  `ε_k/R`, `v_k`, `L_k/R`, the image noises, and `H'_t(x) = H_{R² t}(R x)`, a stationary
  sequence of length `1 = R_*(θ_*)` (`04-stationary.tex:7`: "in the unit of length `R` the
  equation has the parameters `(ε_k/R, v_k)` on the torus of side `L_k/R`, and
  `ε_k/R = e^{-2π/v_k}`").
* `measure_rescale`, `kernels_rescale`: `ν^{(k)}_t = D_R ν'^{(k)}_{t/R²}` and
  `𝒵^{(k)} = dilate R 𝒵'^{(k)}`, at every sample point.
* `exists_tail_seq`: a tail satisfies (e.seq) in the new unit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremAProof

variable {η : Mollifier}

theorem unitLength_thetaStar' (η : Mollifier) : unitLength η (thetaStar η) = 1 := by
  simp [unitLength]

/-- The tail `k ↦ S_{k+N}`. -/
@[expose] def tailSeq {R : ℝ} (S : StationarySequence η R) (N : ℕ) : StationarySequence η R where
  eps k := S.eps (k + N)
  v k := S.v (k + N)
  side k := S.side (k + N)
  eps_pos _ := S.eps_pos _
  v_pos _ := S.v_pos _
  tendsto_eps := S.tendsto_eps.comp (tendsto_add_atTop_nat N)
  tendsto_side := S.tendsto_side.comp (tendsto_add_atTop_nat N)
  length_eq _ := S.length_eq _
  Ω k := S.Ω (k + N)
  m k := S.m (k + N)
  P k := S.P (k + N)
  prob k := S.prob (k + N)
  ξ k := S.ξ (k + N)
  white _ := S.white _
  H k := S.H (k + N)
  stationary _ := S.stationary _

theorem conclusions_of_tail {θ : ℝ} {S : StationarySequence η (unitLength η θ)} {N : ℕ}
    {φ : ℕ → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}
    {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (h : StationaryConclusions η θ (tailSeq S N) φ P ν Z Ψ) :
    StationaryConclusions η θ S (fun k => φ k + N) P ν Z Ψ := h

/-- The image noise with the side written `l'`. -/
@[expose] noncomputable def unitNoiseTo {l : ℝ≥0∞} {Ω : Type*} (l' : ℝ≥0∞) (R : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) : NoiseSpace l' → Ω → ℝ :=
  mapNoise (l' := l') (spaceTimeUnitChange R) (R⁻¹ ^ 2) ξ

theorem unitNoiseTo_facts {d v : ℝ} {l l' : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}
    {R : ℝ} (hR : 0 < R) (hl' : l' = l / ENNReal.ofReal R) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H) :
    IsRegularWhiteNoise l' (unitNoiseTo l' R ξ) P ∧
    IsStationarySolution η (d / R) v (unitNoiseTo l' R ξ) P
      (fun t ω => dilateHeight R (H (R ^ 2 * t) ω)) ∧
    kernelFlow η (d / R) v (unitNoiseTo l' R ξ) = kernelFlow η (d / R) v (unitNoiseOf R ξ) := by
  subst hl'
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  exact ⟨isRegularWhiteNoise_unit hl hξ hR, isStationarySolution_unit hd hv hdl hlt hξ hR hH, rfl⟩

/-- The data of Theorem A in the unit of length `R`. -/
@[expose] noncomputable def rescaleSeq {R : ℝ} (S : StationarySequence η R) (hR : 0 < R)
    (hdl : ∀ k, S.eps k ≤ S.side k) : StationarySequence η (unitLength η (thetaStar η)) where
  eps k := S.eps k / R
  v := S.v
  side k := S.side k / R
  eps_pos k := div_pos (S.eps_pos k) hR
  v_pos := S.v_pos
  tendsto_eps := by simpa using S.tendsto_eps.div_const R
  tendsto_side := S.tendsto_side.atTop_div_const hR
  length_eq k := by
    rw [unitLength_thetaStar']
    have h := S.length_eq k
    unfold lengthOf at h ⊢
    rw [div_mul_eq_mul_div, h, div_self hR.ne']
  Ω := S.Ω
  m := S.m
  P := S.P
  prob := S.prob
  ξ k := unitNoiseTo (ENNReal.ofReal (S.side k / R)) R (S.ξ k)
  white k := (unitNoiseTo_facts hR (ENNReal.ofReal_div_of_pos hR) (S.eps_pos k) (S.v_pos k).le
    (ENNReal.ofReal_le_ofReal (hdl k)) ENNReal.ofReal_lt_top (S.white k) (S.stationary k)).1
  H k t ω := dilateHeight R (S.H k (R ^ 2 * t) ω)
  stationary k := (unitNoiseTo_facts hR (ENNReal.ofReal_div_of_pos hR) (S.eps_pos k)
    (S.v_pos k).le (ENNReal.ofReal_le_ofReal (hdl k)) ENNReal.ofReal_lt_top (S.white k)
    (S.stationary k)).2.1

theorem kernels_rescale {R : ℝ} (S : StationarySequence η R) (hR : 0 < R)
    (hdl : ∀ k, S.eps k ≤ S.side k) (k : ℕ) :
    S.kernels k = dilate R ((rescaleSeq S hR hdl).kernels k) := by
  have he := (unitNoiseTo_facts hR (ENNReal.ofReal_div_of_pos hR) (S.eps_pos k) (S.v_pos k).le
    (ENNReal.ofReal_le_ofReal (hdl k)) ENNReal.ofReal_lt_top (S.white k) (S.stationary k)).2.2
  funext s t ω
  change kernelFlow η (S.eps k) (S.v k) (S.ξ k) s t ω = dilate R (kernelFlow η (S.eps k / R)
    (S.v k) (unitNoiseTo (ENNReal.ofReal (S.side k / R)) R (S.ξ k))) s t ω
  rw [he]
  exact Units.kernelFlow_eq_dilate η (S.eps_pos k) (S.v_pos k).le (S.ξ k) hR s t ω

/-- `F_1(h(R ·), 0) = F_{R²}(h, 0)`. -/
theorem smoothedHeight_dilate {R : ℝ} (hR : 0 < R) (h : Height) :
    smoothedHeight 1 (dilateHeight R h) 0 = smoothedHeight (R ^ 2) h 0 := by
  let g (z : Plane) := heatKernel (R ^ 2) (-z) * Real.exp (h z)
  have he (z : Plane) : heatKernel 1 (0 - z) * Real.exp (dilateHeight R h z) = R ^ 2 * g (R • z) := by
    have hk : heatKernel 1 (0 - z) = R ^ 2 * heatKernel (R ^ 2) (-(R • z)) := by
      have hk2 := heatKernel_sq_mul_smul hR.ne' 1 (-z)
      rw [mul_one] at hk2
      rw [← smul_neg, hk2, zero_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'),
        one_mul]
    rw [hk, dilateHeight_apply, mul_assoc]
  unfold smoothedHeight
  rw [funext he, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g R (hR := hR.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  · congr 1
    rw [show R ^ 2 * (R ^ 2)⁻¹ = 1 from mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul]
    simp only [g, zero_sub]

theorem measure_rescale {R : ℝ} (S : StationarySequence η R) (hR : 0 < R)
    (hdl : ∀ k, S.eps k ≤ S.side k) (k : ℕ) (t : ℝ≥0) (ω : S.Ω k) :
    S.measure k t ω = dilateMeasure R ((rescaleSeq S hR hdl).measure k (tdiv R t) ω) := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  change heightMeasure (S.H k) R t ω = dilateMeasure R (heightMeasure
    (fun t ω => dilateHeight R (S.H k (R ^ 2 * t) ω)) (unitLength η (thetaStar η)) (tdiv R t) ω)
  rw [unitLength_thetaStar', heightMeasure, heightMeasure, dilateMeasure_withDensity hR]
  congr 1
  funext x
  rw [one_pow, mul_zero, smoothedHeight_dilate hR, dilateHeight_apply, coe_tdiv,
    mul_div_cancel₀ _ h2, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- A tail of the data satisfies `ε_k ≤ L_k`, and (e.seq) in the unit of length `R`. -/
theorem exists_tail_seq {R : ℝ} (S : StationarySequence η R) : ∃ N : ℕ, ∀ k, N ≤ k →
    S.eps k ≤ S.side k ∧ S.v k ≤ 1 ∧ 8 ≤ S.side k / R := by
  have hR := MeasurementsProof.length_pos S
  have h1 := MeasurementsProof.eventually_v_le_one S
  have h2 := S.tendsto_side.eventually_ge_atTop (8 * R)
  have h3 := S.tendsto_side.eventually_ge_atTop 1
  have h4 := (tendsto_order.1 S.tendsto_eps).2 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and h4)))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hv, hs, hs1, he⟩ := hN k hk
  refine ⟨he.le.trans hs1, hv, ?_⟩
  rw [le_div_iff₀ hR]
  exact hs

end KPZ.SHF.TheoremAProof
