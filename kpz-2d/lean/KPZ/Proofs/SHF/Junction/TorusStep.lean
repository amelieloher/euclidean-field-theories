module

public import KPZ.Statements.Window
public import KPZ.Defs.SHF.Junction
public import KPZ.Proofs.SHF.Junction.MultiBochner
public import KPZ.Proofs.SHF.Junction.MultiTelescope
import KPZ.Proofs.SHF.Junction.TorusCube
import KPZ.Proofs.SHF.JunctionTested
import KPZ.Proofs.SHF.Junction.Profile
import KPZ.Proofs.SHF.JunctionStarts
import KPZ.Proofs.Common.NoiseRegions
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Mass

/-!
# Corollary 3.5 of the SHF paper on a torus: one removal

The torus form of `multi_step` (`Junction/MultiStep.lean`, `paper-shf/sections/03-junction.tex:
236–243`): the law of ends is `A(x) p_T(y-x) B(y)` with `A` vanishing off the cell and `B`
periodic, and the third moment of the mass is bounded by `torus_mass_cube`, so `‖B‖²_{L²}` is
replaced by `‖B‖²_{L²(cell)}`. The proof is a copy of that of `multi_step` (its private helpers
are copied); only the moment bound differs. `torus_steps` is the torus form of `multi_steps`
(`Junction/MultiTelescope.lean`): the removal of `[τ_{j+1}, τ_{j+1} + ς]` from `I_j`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- `x y² ≤ N² x³ + N⁻¹ y³` for `0 < N < ∞`. -/
private theorem torus_young {x y N : ℝ≥0∞} (hN0 : N ≠ 0) (hNt : N ≠ ⊤) :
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
private theorem torus_mass_smul (η : Mollifier) {d v : ℝ} (J : Set ℝ) (s t : ℝ)
    (μ : Measure (Plane × Plane)) (c : ℝ≥0∞) (ω : Ω) :
    mass η d v ξ J s t (Kernel.const Ω (c • μ)) ω =
      c * ∫⁻ z, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ Icc s t) X ω)
        ∂bridge s t z.1 z.2 ∂μ := by
  simp only [mass, Kernel.const_apply, lintegral_smul_measure, smul_eq_mul]

/-- The real constant of one removal. -/
private theorem torus_step_const {C₁ C₂ C₃ M L T : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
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

/-- **One removal on a torus** (`paper-shf/sections/03-junction.tex:236–243`): for the law of
ends `β⁻¹ multiEnds A B (t - s)` with `A` vanishing off the cell and `B` periodic, and `J = [a, b]`,
`E[(β𝐌^I(Φ) - β𝐌^{I∖J₀}(Φ))²] ≤ C M² (1 + log(4/(b-a)))⁻¹ e^{C(t-s)} ‖A‖² ‖B‖²_{L²(cell)}`. -/
public theorem torus_step (η : Mollifier) (V' : ℝ) (hV : 1 ≤ V') : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window V' d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ), MeasurableSet I → Bornology.IsBounded I → ∀ (s t : ℝ), s < t →
    ∀ (A B : Plane → ℝ≥0∞), Measurable A → Measurable B → (∀ x, x ∉ cell l → A x = 0) →
      (∀ y a, a ∈ lattice l → B (y + a) = B y) →
      multiEnds A B (t - s) univ ≠ 0 → multiEnds A B (t - s) univ ≠ ⊤ →
      (∫⁻ x, A x ^ 2) * (∫⁻ y in cell l, B y ^ 2) ≠ 0 →
      (∫⁻ x, A x ^ 2) * (∫⁻ y in cell l, B y ^ 2) ≠ ⊤ →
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
          ((∫⁻ x, A x ^ 2) * ∫⁻ y in cell l, B y ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := junction_tested η V' hV
  obtain ⟨C₂, hC₂, h₂⟩ := junction_partProfile η V' hV 3 (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := torus_mass_cube η V' hV
  refine ⟨max (C₁ * (C₂ + 1)) C₃, lt_max_of_lt_right hC₃, ?_⟩
  intro d v hw l hl8 hlt hdl Ω mΩ P _ ξ hξ I hI hIb s t hst A B hA hB hA0 hBper hβ0 hβt hQ0 hQt
    a b hsa hab hbt hba Φ M hΦ hM
  set β := multiEnds A B (t - s) univ with hβ
  set ω₀ := β⁻¹ • multiEnds A B (t - s) with hω₀
  set Q := (∫⁻ x, A x ^ 2) * ∫⁻ y in cell l, B y ^ 2 with hQ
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
  have hcube := h₃ d v hw l hl8 hlt hdl Ω P ξ hξ (I \ middleHalf a b)
    (hI.diff measurableSet_Icc) s t hst A B hA hB hA0 hBper hβt
  rw [Measure.restrict_univ] at hT hP
  simp only [measure_univ, mul_one, ENNReal.rpow_ofNat] at hP
  -- the mass `Y = β e^{G^{I∖J₀}}`
  set Λ := fun ω => junctionProfile η d v ξ I s t (Kernel.const Ω ω₀) a b ω with hΛ
  set m' := fun ω => mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω ω₀) ω with hm'
  have hY (ω : Ω) : β * m' ω = ∫⁻ z, ∫⁻ X, ENNReal.ofReal
      (weight η d v ξ ((I \ middleHalf a b) ∩ Icc s t) X ω) ∂bridge s t z.1 z.2
        ∂multiEnds A B (t - s) := by
    simp only [hm', hω₀, torus_mass_smul, ← mul_assoc, ENNReal.mul_inv_cancel hβ0 hβt, one_mul]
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
          lintegral_mono fun ω => torus_young hN0 hNt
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
          (torus_step_const hC₁ hC₂ hC₃ hL (sub_nonneg.2 hst.le))) le_rfl

/-- **The removals one at a time on a torus**:
`E[(G_j - G_{j+1})²] ≤ C M² (1 + log(2/ς))⁻¹ e^{CT} ‖A‖² ‖B‖²_{L²(cell)}` for `j < k`. -/
public theorem torus_steps (η : Mollifier) (V' : ℝ) (hV : 1 ≤ V') : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window V' d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ), StrictMono τ → ∀ ς : ℝ, 0 < ς → ς ≤ 2 →
      (∀ i : Fin (k + 1), 3 * ς / 2 ≤ τ i.succ - τ i.castSucc) →
    ∀ (A B : Plane → ℝ≥0∞), Measurable A → Measurable B → (∀ x, x ∉ cell l → A x = 0) →
      (∀ y a, a ∈ lattice l → B (y + a) = B y) →
      multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0 →
      multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤ →
      (∫⁻ x, A x ^ 2) * (∫⁻ y in cell l, B y ^ 2) ≠ 0 →
      (∫⁻ x, A x ^ 2) * (∫⁻ y in cell l, B y ^ 2) ≠ ⊤ →
    ∀ (ψ : (Fin (k + 2) → Plane) → ℝ) (M : ℝ), Measurable ψ → (∀ x, |ψ x| ≤ M) →
    ∀ j < k, ∫⁻ ω, ENNReal.ofReal ((multiG η d v ξ τ ς A B ψ j ω -
        multiG η d v ξ τ ς A B ψ (j + 1) ω) ^ 2) ∂P ≤
      ENNReal.ofReal (C * M ^ 2 / (1 + Real.log (2 / ς)) *
        Real.exp (C * (τ (Fin.last (k + 1)) - τ 0))) *
        ((∫⁻ x, A x ^ 2) * ∫⁻ y in cell l, B y ^ 2) := by
  obtain ⟨C, hC, hstep⟩ := torus_step η V' hV
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl8 hlt hdl Ω _ P _ ξ hξ k τ hτ ς hς hς2 hgap A B hA hB hA0 hBper hβ0 hβt hQ0 hQt
    ψ M hψ hM j hj
  have hj' : j + 1 < k + 2 := by omega
  set i : Fin (k + 2) := ⟨j + 1, hj'⟩ with hi
  set a := τ i - ς / 2 with ha
  set b := τ i + 3 * ς / 2 with hb
  -- the times
  have h₀ : τ 0 + 3 * ς / 2 ≤ τ i := by
    have h := hgap 0
    have h' : τ (Fin.succ (0 : Fin (k + 1))) ≤ τ i :=
      hτ.monotone (Fin.le_def.2 (by simp only [Fin.val_succ, Fin.val_zero, hi]; omega))
    simp only [Fin.castSucc_zero] at h
    linarith
  have h₁ : τ i + 3 * ς / 2 ≤ τ (Fin.last (k + 1)) := by
    have h := hgap ⟨j + 1, by omega⟩
    have hcs : Fin.castSucc (⟨j + 1, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
    have h' : τ (Fin.succ (⟨j + 1, by omega⟩ : Fin (k + 1))) ≤ τ (Fin.last (k + 1)) :=
      hτ.monotone (Fin.le_last _)
    rw [hcs] at h
    linarith
  have hsa : τ 0 ≤ a := by rw [ha]; linarith
  have hab : a < b := by rw [ha, hb]; linarith
  have hbt : b ≤ τ (Fin.last (k + 1)) := by rw [hb]; linarith
  have hba : b - a ≤ 4 := by rw [ha, hb]; linarith
  have hst : τ 0 < τ (Fin.last (k + 1)) := by linarith
  have hmid : middleHalf a b = Icc (τ i) (τ i + ς) := by
    simp only [middleHalf, ha, hb]
    congr 1 <;> ring
  have hlog : 4 / (b - a) = 2 / ς := by
    rw [ha, hb, show τ i + 3 * ς / 2 - (τ i - ς / 2) = 2 * ς by ring]
    field_simp
    norm_num
  have hI := multiActive_measurableSet τ ς j
  have hsucc : multiActive τ ς j \ middleHalf a b = multiActive τ ς (j + 1) := by
    rw [hmid, multiActive_succ τ ς hj']
  have hΦ : Measurable fun X : Path => ψ (fun i => X (τ i)) := hψ.comp (multi_measurable_eval τ)
  have h := hstep d v hw l hl8 hlt hdl Ω P ξ hξ (multiActive τ ς j) hI
    (multiActive_isBounded τ ς j) (τ 0) (τ (Fin.last (k + 1))) hst A B hA hB hA0 hBper hβ0 hβt
    hQ0 hQt
    a b hsa hab hbt hba (fun X => ψ (fun i => X (τ i))) M hΦ (fun X => hM _)
  rw [hsucc, hlog] at h
  refine le_of_eq_of_le (lintegral_congr_ae ?_) h
  filter_upwards [multi_bochner η hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le hdl hI τ hτ hA hB
      hβ0 hβt hψ hM,
    multi_bochner η hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le hdl
      (multiActive_measurableSet τ ς (j + 1)) τ hτ hA hB hβ0 hβt hψ hM] with ω h₁ h₂
  simp only [multiG, h₁, h₂]

end KPZ.SHF
