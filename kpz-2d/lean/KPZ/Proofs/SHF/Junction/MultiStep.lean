module

public import KPZ.Statements.Window
public import KPZ.Defs.SHF.Junction
public import KPZ.Proofs.SHF.Junction.MultiMoment
import KPZ.Proofs.SHF.JunctionTested
import KPZ.Proofs.SHF.Junction.Profile
import KPZ.Proofs.SHF.JunctionStarts
import KPZ.Proofs.Common.NoiseRegions
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Mass

/-!
# Corollary 3.5 of the SHF paper: one removal

`paper-shf/sections/03-junction.tex:236–243`: removing one interval `[t_j, t_j + ς]`, the middle
half of `J = [t_j - ς/2, t_j + 3ς/2]`, from the active set changes the tested path measure by
`E[(β𝐌^I(Φ) - β𝐌^{I∖J₀}(Φ))²] ≤ C ‖Φ‖²_∞ (1 + log(2/ς))⁻¹ E[Λ_J (β e^{G^{I∖J₀}})²]` (Proposition
3.4 with the law of ends `β⁻¹ multiEnds A B`, which is deterministic), and
`E[Λ_J Y²] ≤ ‖A‖² ‖B‖² (E[Λ_J³] + ‖A‖⁻³ ‖B‖⁻³ E[Y³])` by `x y² ≤ N² x³ + N⁻¹ y³`, with the
moments of `Λ_J` (Theorem 3.1) and of the mass (`multi_mass_cube`). This replaces the paper's
Hölder step; the bound is the same up to the constant.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- `x y² ≤ N² x³ + N⁻¹ y³` for `0 < N < ∞`. -/
private theorem multi_young {x y N : ℝ≥0∞} (hN0 : N ≠ 0) (hNt : N ≠ ⊤) :
    x * y ^ 2 ≤ N ^ 2 * x ^ 3 + N⁻¹ * y ^ 3 := by
  rcases le_total (x * N) y with h | h
  · have hx : x ≤ N⁻¹ * y := by
      calc x = N⁻¹ * (x * N) := by
            rw [mul_comm x, ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
        _ ≤ N⁻¹ * y := mul_le_mul' le_rfl h
    calc x * y ^ 2 ≤ N⁻¹ * y * y ^ 2 := mul_le_mul' hx le_rfl
      _ = N⁻¹ * y ^ 3 := by ring
      _ ≤ _ := le_add_self
  · calc x * y ^ 2 ≤ x * (x * N) ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' h 2)
      _ = N ^ 2 * x ^ 3 := by ring
      _ ≤ _ := le_self_add

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}

/-- The mass under the law of ends `c • μ`. -/
private theorem multi_mass_smul (η : Mollifier) {d v : ℝ} (J : Set ℝ) (s t : ℝ)
    (μ : Measure (Plane × Plane)) (c : ℝ≥0∞) (ω : Ω) :
    mass η d v ξ J s t (Kernel.const Ω (c • μ)) ω =
      c * ∫⁻ z, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ Icc s t) X ω)
        ∂bridge s t z.1 z.2 ∂μ := by
  simp only [mass, Kernel.const_apply, lintegral_smul_measure, smul_eq_mul]

/-- The real constant of one removal. -/
private theorem multi_step_const {C₁ C₂ C₃ M L T : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC₃ : 0 < C₃) (hL : 0 < L) (hT : 0 ≤ T) :
    C₁ * M ^ 2 / L * (C₂ + Real.exp (C₃ * T)) ≤
      max (C₁ * (C₂ + 1)) C₃ * M ^ 2 / L * Real.exp (max (C₁ * (C₂ + 1)) C₃ * T) := by
  have he₁ : 1 ≤ Real.exp (C₃ * T) := Real.one_le_exp (mul_nonneg hC₃.le hT)
  have he₂ : Real.exp (C₃ * T) ≤ Real.exp (max (C₁ * (C₂ + 1)) C₃ * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hT)
  have hM : 0 ≤ M ^ 2 / L := div_nonneg (sq_nonneg M) hL.le
  have h₁ : C₂ + Real.exp (C₃ * T) ≤ (C₂ + 1) * Real.exp (C₃ * T) := by
    nlinarith
  calc C₁ * M ^ 2 / L * (C₂ + Real.exp (C₃ * T))
      = M ^ 2 / L * (C₁ * (C₂ + Real.exp (C₃ * T))) := by ring
    _ ≤ M ^ 2 / L * (C₁ * ((C₂ + 1) * Real.exp (C₃ * T))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hC₁.le) hM
    _ = M ^ 2 / L * ((C₁ * (C₂ + 1)) * Real.exp (C₃ * T)) := by ring
    _ ≤ M ^ 2 / L * (max (C₁ * (C₂ + 1)) C₃ *
          Real.exp (max (C₁ * (C₂ + 1)) C₃ * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) he₂ (Real.exp_pos _).le
          (le_max_of_le_right hC₃.le)) hM
    _ = _ := by ring

/-- **One removal** (`paper-shf/sections/03-junction.tex:236–243`): for the law of ends
`β⁻¹ multiEnds A B (t - s)` (`β` its total mass) and `J = [a, b]`,
`E[(β𝐌^I(Φ) - β𝐌^{I∖J₀}(Φ))²] ≤ C M² (1 + log(4/(b-a)))⁻¹ e^{C(t-s)} ‖A‖² ‖B‖²`. -/
public theorem multi_step (η : Mollifier) (V' : ℝ) (hV : 1 ≤ V') : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window V' d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ), MeasurableSet I → Bornology.IsBounded I → ∀ (s t : ℝ), s < t →
    ∀ (A B : Plane → ℝ≥0∞), Measurable A → Measurable B →
      multiEnds A B (t - s) univ ≠ 0 → multiEnds A B (t - s) univ ≠ ⊤ →
      (∫⁻ x, A x ^ 2) * (∫⁻ y, B y ^ 2) ≠ 0 → (∫⁻ x, A x ^ 2) * (∫⁻ y, B y ^ 2) ≠ ⊤ →
    ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
    ∀ (Φ : Path → ℝ) (M : ℝ), Measurable Φ → (∀ X, |Φ X| ≤ M) →
      (∫⁻ ω, ENNReal.ofReal (((multiEnds A B (t - s) univ).toReal *
          ∫ X, Φ X ∂pathMeasure η d v ξ I s t
            (Kernel.const Ω ((multiEnds A B (t - s) univ)⁻¹ • multiEnds A B (t - s))) ω -
        (multiEnds A B (t - s) univ).toReal *
          ∫ X, Φ X ∂pathMeasure η d v ξ (I \ middleHalf a b) s t
            (Kernel.const Ω ((multiEnds A B (t - s) univ)⁻¹ • multiEnds A B (t - s))) ω) ^ 2)
          ∂P) ≤
        ENNReal.ofReal (C * M ^ 2 / (1 + Real.log (4 / (b - a))) * Real.exp (C * (t - s))) *
          ((∫⁻ x, A x ^ 2) * ∫⁻ y, B y ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := junction_tested η V' hV
  obtain ⟨C₂, hC₂, h₂⟩ := junction_partProfile η V' hV 3 (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := multi_mass_cube η V' hV
  refine ⟨max (C₁ * (C₂ + 1)) C₃, lt_max_of_lt_right hC₃, ?_⟩
  intro d v hw l hl8 hdl Ω mΩ P _ ξ hξ I hI hIb s t hst A B hA hB hβ0 hβt hQ0 hQt a b hsa hab
    hbt hba Φ M hΦ hM
  set β := multiEnds A B (t - s) univ with hβ
  set ω₀ := β⁻¹ • multiEnds A B (t - s) with hω₀
  set Q := (∫⁻ x, A x ^ 2) * ∫⁻ y, B y ^ 2 with hQ
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hprob : IsProbabilityMeasure ω₀ := by
    constructor
    rw [hω₀, Measure.smul_apply, smul_eq_mul, ← hβ, ENNReal.inv_mul_cancel hβ0 hβt]
  have hmass := junction_mass_const_ne_top hξ.toIsWhiteNoise η hw.d_pos hw.v_pos.le hdl hI s t ω₀
  have h𝓗le : noiseSigma ξ ((Icc a b)ᶜ ×ˢ univ) ≤ mΩ :=
    Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  let 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ} :=
    ⟨noiseSigma ξ ((Icc a b)ᶜ ×ˢ univ), h𝓗le⟩
  have hνH : Measurable[𝓗.1] (fun ω => Kernel.const Ω ω₀ ω) := by
    simp only [Kernel.const_apply]
    exact measurable_const
  have hInd : Indep 𝓗.1 (noiseSigma ξ (Icc a b ×ˢ univ)) P :=
    indep_noiseSigma_compl hξ.toIsWhiteNoise (Icc a b)
  have hΦm : Measurable[(𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ univ)).prod inferInstance]
      (Function.uncurry fun (_ : Ω) (X : Path) => Φ X) :=
    hΦ.comp (@measurable_snd Ω Path (𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ univ)) _)
  have hT := (h₁ d v hw l hl8 hdl Ω P ξ hξ I s t hst hI hIb (Kernel.const Ω ω₀) inferInstance
    a b hsa hab hbt hba 𝓗 hνH le_rfl hInd hmass (fun _ X => Φ X) M hΦm
    (fun _ X => hM X)).1 univ MeasurableSet.univ
  have hP := h₂ d v hw l hl8 hdl Ω P ξ hξ I s t hst hI hIb (Kernel.const Ω ω₀) inferInstance
    a b hsa hab hbt hba 𝓗 hνH le_rfl hInd hmass univ MeasurableSet.univ
  have hcube := h₃ d v hw l hl8 hdl Ω P ξ hξ (I \ middleHalf a b)
    (hI.diff measurableSet_Icc) s t hst A B hA hB hβt
  rw [Measure.restrict_univ] at hT hP
  simp only [measure_univ, mul_one, ENNReal.rpow_ofNat] at hP
  -- the mass `Y = β e^{G^{I∖J₀}}`
  set Λ := fun ω => junctionProfile η d v ξ I s t (Kernel.const Ω ω₀) a b ω with hΛ
  set m' := fun ω => mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω ω₀) ω with hm'
  have hY (ω : Ω) : β * m' ω = ∫⁻ z, ∫⁻ X, ENNReal.ofReal
      (weight η d v ξ ((I \ middleHalf a b) ∩ Icc s t) X ω) ∂bridge s t z.1 z.2
        ∂multiEnds A B (t - s) := by
    simp only [hm', hω₀, multi_mass_smul, ← mul_assoc, ENNReal.mul_inv_cancel hβ0 hβt, one_mul]
  have hm'meas : Measurable m' := by
    have h := Foundations.Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl
      hξ.measurable_uncurry (hI.diff (measurableSet_Icc : MeasurableSet (middleHalf a b))) s t
      (Kernel.const Ω ω₀) (G := 1) measurable_const
    have he : m' = pathMass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω ω₀) 1 :=
      mass_eq_pathMass ξ _ s t _
    rw [he]
    exact h
  -- the normalisation `N = (‖A‖² ‖B‖²)^{1/2}`
  set N := Q ^ (1 / 2 : ℝ) with hN
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hQ0) hQt).ne'
  have hNt : N ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hQt
  have hN2 : N ^ 2 = Q := by
    rw [hN, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hN3 : Q ^ (3 / 2 : ℝ) = N ^ 3 := by
    rw [hN, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hL : 0 < 1 + Real.log (4 / (b - a)) := by
    have : 1 ≤ 4 / (b - a) := (one_le_div (sub_pos.2 hab)).2 hba
    linarith [Real.log_nonneg this]
  -- the left side
  have hβ2 : β ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hβt
  have hlhs : (∫⁻ ω, ENNReal.ofReal ((β.toReal *
        ∫ X, Φ X ∂pathMeasure η d v ξ I s t (Kernel.const Ω ω₀) ω -
      β.toReal * ∫ X, Φ X ∂pathMeasure η d v ξ (I \ middleHalf a b) s t
        (Kernel.const Ω ω₀) ω) ^ 2) ∂P) =
      β ^ 2 * ∫⁻ ω, ENNReal.ofReal (((∫ X, Φ X ∂pathMeasure η d v ξ I s t
        (Kernel.const Ω ω₀) ω) - ∫ X, Φ X ∂pathMeasure η d v ξ (I \ middleHalf a b) s t
          (Kernel.const Ω ω₀) ω) ^ 2) ∂P := by
    rw [← lintegral_const_mul' _ _ hβ2]
    refine lintegral_congr fun ω => ?_
    rw [← mul_sub, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hβt]
  have hYm : AEMeasurable (fun ω => N⁻¹ * (β * m' ω) ^ 3) P :=
    (((measurable_const.mul hm'meas).pow_const 3).const_mul N⁻¹ : _).aemeasurable
  have hN32 : N⁻¹ * N ^ 3 = N ^ 2 := by
    rw [pow_succ', ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
  have hΛY : (∫⁻ ω, Λ ω * (β * m' ω) ^ 2 ∂P) ≤
      ENNReal.ofReal C₂ * N ^ 2 + ENNReal.ofReal (Real.exp (C₃ * (t - s))) * N ^ 2 := by
    calc (∫⁻ ω, Λ ω * (β * m' ω) ^ 2 ∂P)
        ≤ ∫⁻ ω, N ^ 2 * Λ ω ^ 3 + N⁻¹ * (β * m' ω) ^ 3 ∂P :=
          lintegral_mono fun ω => multi_young hN0 hNt
      _ = N ^ 2 * (∫⁻ ω, Λ ω ^ 3 ∂P) + N⁻¹ * ∫⁻ ω, (β * m' ω) ^ 3 ∂P := by
          rw [lintegral_add_right' _ hYm, lintegral_const_mul' _ _ (ENNReal.pow_ne_top hNt),
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hN0)]
      _ ≤ N ^ 2 * ENNReal.ofReal C₂ +
            N⁻¹ * (ENNReal.ofReal (Real.exp (C₃ * (t - s))) * N ^ 3) := by
          refine add_le_add (mul_le_mul' le_rfl hP) (mul_le_mul' le_rfl ?_)
          simp only [hY, ← hN3]
          exact hcube
      _ = _ := by
          rw [mul_comm (N ^ 2), mul_left_comm N⁻¹, hN32]
  have hc₁ : 0 ≤ C₁ * M ^ 2 / (1 + Real.log (4 / (b - a))) :=
    div_nonneg (mul_nonneg hC₁.le (sq_nonneg M)) hL.le
  rw [hlhs]
  calc β ^ 2 * ∫⁻ ω, ENNReal.ofReal (((∫ X, Φ X ∂pathMeasure η d v ξ I s t
        (Kernel.const Ω ω₀) ω) - ∫ X, Φ X ∂pathMeasure η d v ξ (I \ middleHalf a b) s t
          (Kernel.const Ω ω₀) ω) ^ 2) ∂P
      ≤ β ^ 2 * (ENNReal.ofReal (C₁ * M ^ 2 / (1 + Real.log (4 / (b - a)))) *
          ∫⁻ ω, Λ ω * m' ω ^ 2 ∂P) := mul_le_mul' le_rfl hT
    _ = ENNReal.ofReal (C₁ * M ^ 2 / (1 + Real.log (4 / (b - a)))) *
          ∫⁻ ω, Λ ω * (β * m' ω) ^ 2 ∂P := by
        rw [mul_left_comm, ← lintegral_const_mul' _ _ hβ2]
        congr 1
        refine lintegral_congr fun ω => ?_
        ring
    _ ≤ ENNReal.ofReal (C₁ * M ^ 2 / (1 + Real.log (4 / (b - a)))) *
          (ENNReal.ofReal C₂ * N ^ 2 + ENNReal.ofReal (Real.exp (C₃ * (t - s))) * N ^ 2) :=
        mul_le_mul' le_rfl hΛY
    _ = ENNReal.ofReal (C₁ * M ^ 2 / (1 + Real.log (4 / (b - a))) *
          (C₂ + Real.exp (C₃ * (t - s)))) * Q := by
        rw [← add_mul, ← ENNReal.ofReal_add hC₂.le (Real.exp_pos _).le, ← mul_assoc,
          ← ENNReal.ofReal_mul hc₁, hN2]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal
          (multi_step_const hC₁ hC₂ hC₃ hL (sub_nonneg.2 hst.le))) le_rfl

end KPZ.SHF
