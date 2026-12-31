module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.Parts
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Units
import KPZ.Proofs.SHF.Transfer
import KPZ.Proofs.SHF.KernelLimit.All

/-!
# Theorem C(a), (b) of the SHF paper

Source: `paper-shf/sections/06-fluctuations.tex:25-29` (proof of Theorem C(a), (b)); statement
`01-introduction.tex:194-202`.

"(a) By (e.dict.theta) this is Proposition 2.4(iii) at the times `T/R_*² ≥ S/R_*² ≥ 1`. At the
time one, `A_θ(1) = A_*(e^{θ-θ_*})` ... (b) By (e.reduce), `G^{θ,b}_{0,T}(x,y)` has the law of a
gain of the reference flow with another smoothing time, over other times and between other
points, and the three statements on its law are Proposition 2.4(iv). The bound on the supremum is
Proposition 2.4(vi) at the time `T/R_*²`, by (e.dict.theta)."

Lean form. A θ-limit point is `dilate R_* Z₀` of a reference limit point `Z₀`, and the dictionary
holds pathwise (`KPZ.SHF.TheoremCProof.flowGain_dilate` etc.), so the parts are Proposition 2.4
(`KPZ.SHF.transfer_partBounds_of` with Lemma 2.3(c), (d)) for `Z₀`. The second sentence of (a) is
stated for the dilations of one reference limit point (`TheoremC.Stmt`); there
`A_θ(1) = A_*(e^{θ-θ_*})` is (iii) at the times `e^{θ-θ_*} ≥ e^{θ'-θ_*} ≥ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

variable {Ω : Type} [MeasurableSpace Ω]

/-- Proposition 2.4(iii) for one reference limit point, with the constants `δ, C`. -/
def GrowthBound (P : Measure Ω) (Z₀ : Flow Ω) (δ C : ℝ) : Prop :=
  ∀ S T : ℝ, 1 ≤ S → S ≤ T →
    C⁻¹ * (T / S) ^ δ ≤ flowSize P Z₀ 1 T / flowSize P Z₀ 1 S ∧
      flowSize P Z₀ 1 T / flowSize P Z₀ 1 S ≤ C * (T / S) ^ (1 / 2 - δ)

/-- **(a), first sentence**, for `dilate R Z₀`. -/
theorem growth_dilate {P : Measure Ω} {Z₀ : Flow Ω} {δ C R : ℝ} (hR : 0 < R)
    (h : GrowthBound P Z₀ δ C) (S T : ℝ) (hS : R ^ 2 ≤ S) (hST : S ≤ T) :
    C⁻¹ * (T / S) ^ δ ≤
        flowSize P (dilate R Z₀) (R ^ 2) T / flowSize P (dilate R Z₀) (R ^ 2) S ∧
      flowSize P (dilate R Z₀) (R ^ 2) T / flowSize P (dilate R Z₀) (R ^ 2) S ≤
        C * (T / S) ^ (1 / 2 - δ) := by
  have hR2 : 0 < R ^ 2 := by positivity
  rw [flowSize_dilate_one P Z₀ hR, flowSize_dilate_one P Z₀ hR]
  rw [← div_div_div_cancel_right₀ hR2.ne' T S]
  exact h _ _ ((one_le_div hR2).2 hS) (div_le_div_of_nonneg_right hST hR2.le)

/-- `A_θ(1) = A_*(e^{θ-θ_*})` for `dilate R_*(θ) Z₀`. -/
theorem flowSize_unit (η : Mollifier) (P : Measure Ω) (Z₀ : Flow Ω) (θ : ℝ) :
    flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 1 =
      flowSize P Z₀ 1 (Real.exp (θ - thetaStar η)) := by
  rw [flowSize_dilate_one P Z₀ (unitLength_pos η θ), unitLength_sq, one_div, ← Real.exp_neg,
    neg_sub]

/-- **(a), second sentence.** -/
theorem partA2_of {η : Mollifier} {δ C : ℝ}
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ → GrowthBound P Z₀ δ C) : PartA2 η δ C := by
  intro Ω _ P _ Z₀ hZ₀ θ θ' h₁ h₂ A1
  show C⁻¹ * Real.exp (δ * (θ - θ')) ≤
      flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 1 /
        flowSize P (dilate (unitLength η θ') Z₀) (unitLength η θ' ^ 2) 1 ∧
    flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 1 /
        flowSize P (dilate (unitLength η θ') Z₀) (unitLength η θ' ^ 2) 1 ≤
      C * Real.exp ((1 / 2 - δ) * (θ - θ'))
  rw [flowSize_unit, flowSize_unit]
  have hq : Real.exp (θ - thetaStar η) / Real.exp (θ' - thetaStar η) = Real.exp (θ - θ') := by
    rw [← Real.exp_sub]
    ring_nf
  have h3 := h Ω P Z₀ hZ₀ (Real.exp (θ' - thetaStar η)) (Real.exp (θ - thetaStar η))
    (Real.one_le_exp (by linarith)) (Real.exp_le_exp.2 (by linarith))
  rw [hq, ← Real.exp_mul, ← Real.exp_mul] at h3
  rwa [mul_comm δ, mul_comm (1 / 2 - δ)]

/-- **(a), first sentence.** -/
theorem partA1_of {η : Mollifier} {δ C : ℝ}
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ → GrowthBound P Z₀ δ C) : PartA1 η δ C := by
  intro θ Ω _ P _ Z hZ
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  exact growth_dilate (unitLength_pos η θ) (h Ω P Z₀ hZ₀)

/-- Proposition 2.4(iv) for one reference limit point, with the constants `C₁, c₁`. -/
def TailBound (P : Measure Ω) (Z₀ : Flow Ω) (C₁ c₁ : ℝ) : Prop :=
  ∀ q : SmoothingTriple, ∀ x y : Plane,
    let G := flowGain Z₀ q.1.1 q.1.2.1 q.1.2.2 x y
    let A := 1 + Real.sqrt (variance G P)
    ConcaveOn ℝ Set.univ
        (fun z => Real.log ((P.prod (expMeasure 1)) {p | z ≤ G p.1 + p.2}).toReal) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c₁ * |G ω - ∫ ω', G ω' ∂P| / A)) ∂P) ≤
        ENNReal.ofReal C₁ ∧
      ∀ a b : ℝ, P {ω | G ω ∈ Set.Icc a b} ≤ ENNReal.ofReal (C₁ * (1 + (b - a)) / A)

/-- **(b), the tails.** -/
theorem partBTails_of {η : Mollifier} {C₁ c₁ : ℝ}
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ → TailBound P Z₀ C₁ c₁) :
    PartBTails η C₁ c₁ := by
  intro θ Ω _ P _ Z hZ b T x y hb hT
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  set R := unitLength η θ
  have hR : 0 < R := unitLength_pos η θ
  have hR2 : 0 < R ^ 2 := by positivity
  have hq : 0 + 2 * (b / R ^ 2) < T / R ^ 2 := by
    rw [zero_add, ← mul_div_assoc, div_lt_div_iff_of_pos_right hR2]
    exact hT
  have h1 := h Ω P Z₀ hZ₀ ⟨(b / R ^ 2, 0, T / R ^ 2), div_pos hb hR2, hq⟩ (R⁻¹ • x) (R⁻¹ • y)
  dsimp only at h1 ⊢
  rw [flowGain_dilate Z₀ hR hb, zero_div]
  exact ⟨h1.2.1, h1.2.2, h1.1⟩

/-- Proposition 2.4(ii), the limit, and (vi), for one reference limit point. -/
def SupBound (P : Measure Ω) (Z₀ : Flow Ω) (Cpα : ℝ → ℝ → ℝ) : Prop :=
  Tendsto (fun T : ℝ => (∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P) / T) atTop
      (𝓝 (flowFreeEnergy P Z₀ 1)) ∧
    ∀ T α p : ℝ, 2 ≤ T → 0 < α → 1 ≤ p →
      ∃ M : Ω → ℝ,
        (∀ᵐ ω ∂P, ∀ x y : Plane,
          |flowGain Z₀ 1 0 T (flowRadius P Z₀ 1 T • x) (flowRadius P Z₀ 1 T • y) ω -
            flowFreeEnergy P Z₀ 1 * T| ≤ M ω * (1 + ‖x‖ + ‖y‖) ^ α) ∧
        eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpα p α * flowSize P Z₀ 1 T)

/-- **(b), the supremum.** -/
theorem partBSup_of {η : Mollifier} {Cpα : ℝ → ℝ → ℝ}
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ → SupBound P Z₀ Cpα) : PartBSup η Cpα := by
  intro θ Ω _ P _ Z hZ R2 A T α p hT hα hp
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  obtain ⟨hlim, hsup⟩ := h Ω P Z₀ hZ₀
  set R := unitLength η θ
  have hR : 0 < R := unitLength_pos η θ
  have hR2 : 0 < R ^ 2 := by positivity
  have hT' : 2 ≤ T / R ^ 2 := by
    rw [le_div_iff₀ hR2]
    exact le_of_lt hT
  obtain ⟨M, hM, hMp⟩ := hsup (T / R ^ 2) α p hT' hα hp
  refine ⟨M, ?_, ?_⟩
  · filter_upwards [hM] with ω hω x y
    have hγ := gammaZero_dilate η θ P Z₀ hlim T
    rw [hγ, flowGain_dilate_one Z₀ hR, flowRadius_dilate_one P Z₀ hR, smul_smul, smul_smul,
      ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul, zero_div]
    exact hω x y
  · show _ ≤ ENNReal.ofReal (Cpα p α * flowSize P (dilate R Z₀) (R ^ 2) T)
    rwa [flowSize_dilate_one P Z₀ hR]

/-- **Theorem C(a), (b)**, with the constants of Proposition 2.4. -/
theorem partsAB : ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
    ∀ η : Mollifier, ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 0 < C ∧
    ∃ Cpα : ℝ → ℝ → ℝ, (∀ p α, 0 < Cpα p α) ∧
      PartA2 η δ C ∧ PartA1 η δ C ∧ PartBTails η C₁ c₁ ∧ PartBSup η Cpα := by
  obtain ⟨⟨C₁, c₁, hC₁, hc₁, htails⟩, hrest⟩ :=
    transfer_partBounds_of kernelLimit_partFunctions kernelLimit_partMoments
  refine ⟨C₁, c₁, hC₁, hc₁, fun η => ?_⟩
  obtain ⟨δ, T₀, C, c, hδ, hδ4, -, hC, -, Cpα, hCpα, hb⟩ := hrest η
  have hgrowth : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ → GrowthBound P Z₀ δ C :=
    fun Ω _ P _ Z₀ hZ₀ => (hb Ω P Z₀ hZ₀).2.2.2.2.1
  refine ⟨δ, C, hδ, hδ4, hC, Cpα, hCpα, partA2_of hgrowth, partA1_of hgrowth,
    partBTails_of fun Ω _ P _ Z₀ hZ₀ => htails η Ω P Z₀ hZ₀,
    partBSup_of fun Ω _ P _ Z₀ hZ₀ => ?_⟩
  obtain ⟨hlim, -, -, -, -, -, hvi⟩ := hb Ω P Z₀ hZ₀
  exact ⟨hlim, hvi⟩

end KPZ.SHF.TheoremCProof
