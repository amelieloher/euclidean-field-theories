module

public import KPZ.Statements.SHF.Fluctuations

/-!
# Theorem C of the SHF paper: the parts, and their assembly

Source: `paper-shf/sections/01-introduction.tex:191-219` (Theorem C `t.C`), proofs in
`paper-shf/sections/06-fluctuations.tex:25-178`.

The conjuncts of `KPZ.SHF.TheoremC.Stmt`, for a fixed mollifier and fixed constants, as separate
propositions (their bodies are copied from the statement, so that the assembly
`theoremC_of_parts` is a matter of choosing constants):

* `PartA2` ((a), second sentence), `PartD` ((d)), `PartE` ((e));
* `PartA1` ((a), first sentence), `PartBTails` ((b), tails), `PartBSup` ((b), the supremum),
  `PartC` ((c)), each for every θ-limit point.

The constants `C, c` are shared by (a) and (e) in the statement; the parts are monotone in them
(`PartA2.mono`, `PartA1.mono`, `PartE.mono`), so the assembly takes the larger `C` and the smaller
`c`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

/-- Theorem C(a), second sentence: one scaling class. -/
def PartA2 (η : Mollifier) (δ C : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
    IsRefLimitPoint η P Z₀ → ∀ θ θ' : ℝ, thetaStar η ≤ θ' → θ' ≤ θ →
      let A1 : ℝ → ℝ := fun θ => flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 1
      C⁻¹ * Real.exp (δ * (θ - θ')) ≤ A1 θ / A1 θ' ∧
        A1 θ / A1 θ' ≤ C * Real.exp ((1 / 2 - δ) * (θ - θ'))

/-- Theorem C(d). -/
def PartD (η : Mollifier) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ θ₀ Cb : ℝ, 0 < Cb ∧ ∃ Cpb : ℝ → ℝ, (∀ p, 0 < Cpb p) ∧
    ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsLimitPoint η θ P Z → θ₀ ≤ θ →
      let A := flowSize P Z (unitLength η θ ^ 2) 1
      let G := flowGain Z b 0 1 0 0
      Cb⁻¹ * A ≤ 1 + Real.sqrt (variance G P) ∧ 1 + Real.sqrt (variance G P) ≤ Cb * A ∧
      ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => G ω - gammaZero η θ P Z * (1 - 2 * b) * Real.exp θ)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpb p * A)

/-- Theorem C(e). -/
def PartE (η : Mollifier) (C c : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ θ₀ Cd : ℝ, 0 < Cd ∧ ∃ Cpd : ℝ → ℝ, (∀ p, 0 < Cpd p) ∧
    ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsLimitPoint η θ P Z →
      let D : Ω → ℝ := fun ω =>
        Real.log (Z 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ Set.univ)).toReal
      let γ := gammaZero η θ P Z * Real.exp θ
      let A := flowSize P Z (unitLength η θ ^ 2) 1
      P.map D = P.map (fun ω =>
        Real.log (Z 0 1 ω (Set.univ ×ˢ Metric.closedBall (0 : Plane) d)).toReal) ∧
      (θ₀ ≤ θ →
        (∀ p : ℝ, 1 ≤ p →
          eLpNorm (fun ω => D ω - γ) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpd p * A)) ∧
        Cd⁻¹ * A ≤ 1 + Real.sqrt (variance D P) ∧ 1 + Real.sqrt (variance D P) ≤ Cd * A ∧
        (∀ x : ℝ, 0 ≤ x → P {ω | D ω ≤ γ - x * A} ≤
          ENNReal.ofReal (Cd * Real.exp (-x ^ 2 / Cd))) ∧
        (∀ x : ℝ, 0 ≤ x → x ≤ c * A → ENNReal.ofReal (c * Real.exp (-C * x ^ 2)) ≤
          P {ω | γ + x * A ≤ D ω}))

/-- Theorem C(a), first sentence. -/
def PartA1 (η : Mollifier) (δ C : ℝ) : Prop :=
  ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsLimitPoint η θ P Z →
    let R2 := unitLength η θ ^ 2
    let A := flowSize P Z R2
    ∀ S T : ℝ, R2 ≤ S → S ≤ T →
      C⁻¹ * (T / S) ^ δ ≤ A T / A S ∧ A T / A S ≤ C * (T / S) ^ (1 / 2 - δ)

/-- Theorem C(b), the tails, with the constants `C₁, c₁`. -/
def PartBTails (η : Mollifier) (C₁ c₁ : ℝ) : Prop :=
  ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsLimitPoint η θ P Z →
    ∀ (b T : ℝ) (x y : Plane), 0 < b → 2 * b < T →
      let G := flowGain Z b 0 T x y
      let sd := 1 + Real.sqrt (variance G P)
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c₁ * |G ω - ∫ ω', G ω' ∂P| / sd)) ∂P) ≤
        ENNReal.ofReal C₁ ∧
      (∀ a a' : ℝ, P {ω | G ω ∈ Set.Icc a a'} ≤ ENNReal.ofReal (C₁ * (1 + (a' - a)) / sd)) ∧
      ConcaveOn ℝ Set.univ
        (fun z => Real.log ((P.prod (expMeasure 1)) {q | z ≤ G q.1 + q.2}).toReal)

/-- Theorem C(b), the supremum. -/
def PartBSup (η : Mollifier) (Cpα : ℝ → ℝ → ℝ) : Prop :=
  ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsLimitPoint η θ P Z →
    let R2 := unitLength η θ ^ 2
    let A := flowSize P Z R2
    ∀ T α p : ℝ, 2 * R2 < T → 0 < α → 1 ≤ p →
      ∃ M : Ω → ℝ,
        (∀ᵐ ω ∂P, ∀ x y : Plane,
          |flowGain Z R2 0 T (flowRadius P Z R2 T • x) (flowRadius P Z R2 T • y) ω -
            gammaZero η θ P Z * Real.exp θ * T| ≤ M ω * (1 + ‖x‖ + ‖y‖) ^ α) ∧
        eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpα p α * A T)

/-- Theorem C(c). -/
def PartC (η : Mollifier) (Cp : ℝ → ℝ) : Prop :=
  ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsLimitPoint η θ P Z →
    let R2 := unitLength η θ ^ 2
    ∀ b T p : ℝ, 0 < b → 2 * max b R2 < T → 1 ≤ p →
      eLpNorm (fun ω => flowGain Z b 0 T 0 0 ω - flowGain Z R2 0 T 0 0 ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cp p * (1 + max (Real.log (R2 / b)) 0 + if R2 < b then b / R2 else 0))

theorem inv_mul_le_inv_mul {C C' a : ℝ} (hC : 0 < C) (hCC : C ≤ C') (ha : 0 ≤ a) :
    C'⁻¹ * a ≤ C⁻¹ * a :=
  mul_le_mul_of_nonneg_right (inv_anti₀ hC hCC) ha

theorem PartA2.mono {η : Mollifier} {δ C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C')
    (h : PartA2 η δ C) : PartA2 η δ C' := by
  intro Ω _ P _ Z₀ hZ₀ θ θ' h₁ h₂
  obtain ⟨h₃, h₄⟩ := h Ω P Z₀ hZ₀ θ θ' h₁ h₂
  exact ⟨(inv_mul_le_inv_mul hC hCC (Real.exp_pos _).le).trans h₃,
    h₄.trans (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)⟩

theorem PartA1.mono {η : Mollifier} {δ C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C')
    (h : PartA1 η δ C) : PartA1 η δ C' := by
  intro θ Ω _ P _ Z hZ R2 A S T h₁ h₂
  have hR : 0 < unitLength η θ := Real.exp_pos _
  have hS : 0 < S := lt_of_lt_of_le (by positivity) h₁
  have hTS : 0 ≤ T / S := div_nonneg (hS.le.trans h₂) hS.le
  obtain ⟨h₃, h₄⟩ := h θ Ω P Z hZ S T h₁ h₂
  exact ⟨(inv_mul_le_inv_mul hC hCC (Real.rpow_nonneg hTS _)).trans h₃,
    h₄.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg hTS _))⟩

theorem PartE.mono {η : Mollifier} {C c C' c' : ℝ} (hc' : 0 < c') (hcc : c' ≤ c) (hCC : C ≤ C')
    (h : PartE η C c) : PartE η C' c' := by
  intro d hd
  obtain ⟨θ₀, Cd, hCd, Cpd, hCpd, h⟩ := h d hd
  refine ⟨θ₀, Cd, hCd, Cpd, hCpd, fun θ Ω _ P _ Z hZ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h θ Ω P Z hZ
  refine ⟨h₁, fun hθ => ?_⟩
  obtain ⟨h₃, h₄, h₅, h₆, h₇⟩ := h₂ hθ
  refine ⟨h₃, h₄, h₅, h₆, fun x hx hxA => ?_⟩
  have hA : 0 ≤ flowSize P Z (unitLength η θ ^ 2) 1 := by
    unfold flowSize; split_ifs <;> positivity
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h₇ x hx (hxA.trans
    (mul_le_mul_of_nonneg_right hcc hA)))
  refine mul_le_mul hcc (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hc'.le.trans hcc)
  nlinarith [sq_nonneg x]

/-- **Assembly of Theorem C from its parts.** -/
theorem theoremC_of_parts (C₁ c₁ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (h : ∀ η : Mollifier, ∃ δ C c : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 0 < C ∧ 0 < c ∧
      ∃ (Cp : ℝ → ℝ) (Cpα : ℝ → ℝ → ℝ), (∀ p, 0 < Cp p) ∧ (∀ p α, 0 < Cpα p α) ∧
      PartA2 η δ C ∧ PartD η ∧ PartE η C c ∧ PartA1 η δ C ∧ PartBTails η C₁ c₁ ∧
        PartBSup η Cpα ∧ PartC η Cp) :
    TheoremC.Stmt := by
  refine ⟨C₁, c₁, hC₁, hc₁, fun η => ?_⟩
  obtain ⟨δ, C, c, hδ, hδ4, hC, hc, Cp, Cpα, hCp, hCpα, hA2, hD, hE, hA1, hBT, hBS, hPC⟩ := h η
  refine ⟨δ, C, c, hδ, hδ4, hC, hc, Cp, Cpα, hCp, hCpα, hA2, hD, hE,
    fun θ Ω _ P _ Z hZ => ⟨hA1 θ Ω P Z hZ, hBT θ Ω P Z hZ, hBS θ Ω P Z hZ, hPC θ Ω P Z hZ⟩⟩

end KPZ.SHF.TheoremCProof
