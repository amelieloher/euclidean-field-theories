module

public import KPZ.Defs.Bridge
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Basic
import KPZ.Proofs.SHF.Junction.TestedFrozen
import KPZ.Proofs.Sec08.RemovalRatio.Conditional
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Common.NoiseRegions
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Proposition 3.4 of the SHF paper: the conditional tested bound

(e.tested) of `paper-shf/sections/03-junction.tex` (Proposition 3.4) in abstract form. A test
function `Φ` that may depend on the frozen σ-algebra is split into its positive and negative
parts; for each, `junction_tested_frozen` bounds the conditional mean square of the deviation of
the tested mass, and the freezing identity (`lintegral_diagonal_of_indep`) turns the bound for
frozen data into a conditional bound.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

open Removal

/-- `(a - b)² ≤ 2 a² + 2 b²` in `[0, ∞]`. -/
private theorem ofReal_sq_sub_le (a b : ℝ) :
    ENNReal.ofReal ((a - b) ^ 2) ≤ 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (a + b)]

/-- **The signed tested mass for a frozen law**: for `|Φ| ≤ M`, with `Y^± = ∫ Φ^± W dμ` and
`m^± = ∫ Φ^± dμ`, `E[((Y⁺ - Y⁻) - (m⁺ - m⁻))²] ≤ 4 M² Z`. -/
public theorem junction_tested_signed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : Measure Path) [IsProbabilityMeasure μ]
    {W : Path × Ω → ℝ≥0∞} (hW : Measurable W) (hmean : ∀ X, ∫⁻ ω, W (X, ω) ∂P = 1)
    (hF1 : ∀ p : Path × Path, 1 ≤ ∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P) {Z : ℝ≥0∞}
    (hZ : ∫⁻ p, (∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P) ∂(μ.prod μ) ≤ 1 + Z)
    {Φ : Path → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hΦM : ∀ X, |Φ X| ≤ M) :
    (∫⁻ ω, ENNReal.ofReal ((((∫⁻ X, ENNReal.ofReal (Φ X) * W (X, ω) ∂μ).toReal -
      (∫⁻ X, ENNReal.ofReal (-Φ X) * W (X, ω) ∂μ).toReal) -
      ((∫⁻ X, ENNReal.ofReal (Φ X) ∂μ).toReal - (∫⁻ X, ENNReal.ofReal (-Φ X) ∂μ).toReal)) ^ 2)
      ∂P) ≤ 4 * ENNReal.ofReal (M ^ 2) * Z := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦM (Classical.arbitrary Path))
  have hp : ∀ X, ENNReal.ofReal (Φ X) ≤ ENNReal.ofReal M := fun X =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hΦM X))
  have hn : ∀ X, ENNReal.ofReal (-Φ X) ≤ ENNReal.ofReal M := fun X =>
    ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hΦM X))
  have h₁ := junction_tested_frozen μ hW hmean hF1 hZ (hΦ.ennreal_ofReal) ENNReal.ofReal_ne_top hp
  have h₂ := junction_tested_frozen μ hW hmean hF1 hZ (hΦ.neg.ennreal_ofReal)
    ENNReal.ofReal_ne_top hn
  have hY (f : Path → ℝ≥0∞) (hf : Measurable f) :
      Measurable (fun ω => ∫⁻ X, f X * W (X, ω) ∂μ) :=
    ((hf.comp measurable_fst).mul hW).lintegral_prod_left'
  have hm (f : Path → ℝ≥0∞) (hf : Measurable f) : Measurable (fun ω =>
      ENNReal.ofReal (((∫⁻ X, f X * W (X, ω) ∂μ).toReal - (∫⁻ X, f X ∂μ).toReal) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((ENNReal.measurable_toReal.comp (hY f hf)).sub_const _).pow_const _)
  have hsq : ENNReal.ofReal M ^ 2 = ENNReal.ofReal (M ^ 2) := (ENNReal.ofReal_pow hM 2).symm
  rw [hsq] at h₁ h₂
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (((∫⁻ X, ENNReal.ofReal (Φ X) * W (X, ω) ∂μ).toReal -
      (∫⁻ X, ENNReal.ofReal (Φ X) ∂μ).toReal) ^ 2) with hf
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (((∫⁻ X, ENNReal.ofReal (-Φ X) * W (X, ω) ∂μ).toReal -
      (∫⁻ X, ENNReal.ofReal (-Φ X) ∂μ).toReal) ^ 2) with hg
  have hfm : Measurable f := hm _ hΦ.ennreal_ofReal
  have hgm : Measurable g := hm _ hΦ.neg.ennreal_ofReal
  calc _ ≤ ∫⁻ ω, (2 * f ω + 2 * g ω) ∂P := by
        refine lintegral_mono fun ω => le_of_eq_of_le ?_ (ofReal_sq_sub_le _ _)
        congr 2
        ring
    _ = 2 * ∫⁻ ω, f ω ∂P + 2 * ∫⁻ ω, g ω ∂P := by
        rw [lintegral_add_left (hfm.const_mul 2), lintegral_const_mul _ hfm,
          lintegral_const_mul _ hgm]
    _ ≤ 2 * (ENNReal.ofReal (M ^ 2) * Z) + 2 * (ENNReal.ofReal (M ^ 2) * Z) :=
        add_le_add (mul_le_mul_right h₁ 2) (mul_le_mul_right h₂ 2)
    _ = 4 * ENNReal.ofReal (M ^ 2) * Z := by ring

/-- **The conditional tested bound.** Given an `H`-measurable law `K` of the path, a fresh weight
`W` (measurable for the noise `C` independent of `H`), a test function `Φ` that may depend on `H`
with `|Φ| ≤ M`, and an `H`-measurable factor `R ≥ 0`: the conditional form of
`junction_tested_signed`, integrated over `B ∈ H`. -/
public theorem junction_tested_conditional {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {H C : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hC : C ≤ mΩ) (hind : Indep H C P)
    (K : @Kernel Ω Path mΩ _) [IsMarkovKernel K] (hK : Measurable[H] (fun ω => K ω))
    {W : Path × Ω → ℝ≥0∞} (hW : Measurable[(inferInstance : MeasurableSpace Path).prod C] W)
    (hmean : ∀ X, ∫⁻ ω, W (X, ω) ∂P = 1)
    (hF1 : ∀ p : Path × Path, 1 ≤ ∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P)
    {Z : Ω → ℝ≥0∞} (hZ : ∀ᵐ ω ∂P,
      ∫⁻ p, (∫⁻ ω', W (p.1, ω') * W (p.2, ω') ∂P) ∂((K ω).prod (K ω)) ≤ 1 + Z ω)
    {Φ : Ω → Path → ℝ} (hΦ : Measurable[H.prod inferInstance] (Function.uncurry Φ)) {M : ℝ}
    (hΦM : ∀ ω X, |Φ ω X| ≤ M) {R : Ω → ℝ≥0∞} (hR : Measurable[H] R) {B : Set Ω}
    (hB : MeasurableSet[H] B) :
    ∫⁻ ω in B, R ω * ENNReal.ofReal ((((∫⁻ X, ENNReal.ofReal (Φ ω X) * W (X, ω) ∂K ω).toReal -
      (∫⁻ X, ENNReal.ofReal (-Φ ω X) * W (X, ω) ∂K ω).toReal) -
      ((∫⁻ X, ENNReal.ofReal (Φ ω X) ∂K ω).toReal -
        (∫⁻ X, ENNReal.ofReal (-Φ ω X) ∂K ω).toReal)) ^ 2) ∂P ≤
      ∫⁻ ω in B, R ω * (4 * ENNReal.ofReal (M ^ 2) * Z ω) ∂P := by
  let _ : MeasurableSpace (Ω × Ω) := H.prod C
  let L : Kernel[H.prod C] (Ω × Ω) Path :=
    (@kernelOn Ω Path mΩ _ H K hK).comap Prod.fst measurable_fst
  have hΦq : Measurable[(H.prod C).prod inferInstance]
      (fun q : (Ω × Ω) × Path => Φ q.1.1 q.2) :=
    hΦ.comp (measurable_fst.fst.prodMk measurable_snd)
  have hWq : Measurable[(H.prod C).prod inferInstance]
      (fun q : (Ω × Ω) × Path => W (q.2, q.1.2)) :=
    hW.comp (measurable_snd.prodMk measurable_fst.snd)
  have hY (σ : ℝ) : Measurable[H.prod C] (fun q : Ω × Ω =>
      ∫⁻ X, ENNReal.ofReal (σ * Φ q.1 X) * W (X, q.2) ∂L q) :=
    Measurable.lintegral_kernel_prod_right' (κ := L)
      (f := fun q : (Ω × Ω) × Path => ENNReal.ofReal (σ * Φ q.1.1 q.2) * W (q.2, q.1.2))
      ((hΦq.const_mul σ).ennreal_ofReal.mul hWq)
  have hm (σ : ℝ) : Measurable[H.prod C] (fun q : Ω × Ω =>
      ∫⁻ X, ENNReal.ofReal (σ * Φ q.1 X) ∂L q) :=
    Measurable.lintegral_kernel_prod_right' (κ := L)
      (f := fun q : (Ω × Ω) × Path => ENNReal.ofReal (σ * Φ q.1.1 q.2))
      (hΦq.const_mul σ).ennreal_ofReal
  let D (q : Ω × Ω) : ℝ := (((∫⁻ X, ENNReal.ofReal (1 * Φ q.1 X) * W (X, q.2) ∂L q).toReal -
      (∫⁻ X, ENNReal.ofReal (-1 * Φ q.1 X) * W (X, q.2) ∂L q).toReal) -
      ((∫⁻ X, ENNReal.ofReal (1 * Φ q.1 X) ∂L q).toReal -
        (∫⁻ X, ENNReal.ofReal (-1 * Φ q.1 X) ∂L q).toReal))
  have hD : Measurable[H.prod C] D :=
    (((ENNReal.measurable_toReal.comp (hY 1)).sub (ENNReal.measurable_toReal.comp (hY (-1)))).sub
      ((ENNReal.measurable_toReal.comp (hm 1)).sub (ENNReal.measurable_toReal.comp (hm (-1)))))
  let G (q : Ω × Ω) := R q.1 * ENNReal.ofReal (D q ^ 2)
  have hG : Measurable[H.prod C] G :=
    (hR.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp (hD.pow_const 2))
  have hdiag := KPZ.lintegral_diagonal_of_indep hH hC hind hG hB
  have hGω (ω : Ω) : G (ω, ω) = R ω * ENNReal.ofReal
      ((((∫⁻ X, ENNReal.ofReal (Φ ω X) * W (X, ω) ∂K ω).toReal -
        (∫⁻ X, ENNReal.ofReal (-Φ ω X) * W (X, ω) ∂K ω).toReal) -
        ((∫⁻ X, ENNReal.ofReal (Φ ω X) ∂K ω).toReal -
          (∫⁻ X, ENNReal.ofReal (-Φ ω X) ∂K ω).toReal)) ^ 2) := by
    simp only [G, D, one_mul, neg_one_mul]
    rfl
  simp_rw [← hGω]
  rw [hdiag]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hZ] with ω hω
  have hDC : Measurable[C] (fun ω' => ENNReal.ofReal (D (ω, ω') ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (hD.pow_const 2)).comp
      (measurable_const.prodMk measurable_id)
  have hDω : Measurable[mΩ] (fun ω' => ENNReal.ofReal (D (ω, ω') ^ 2)) :=
    hDC.mono hC le_rfl
  change ∫⁻ ω', R ω * ENNReal.ofReal (D (ω, ω') ^ 2) ∂P ≤ _
  rw [lintegral_const_mul _ hDω]
  refine mul_le_mul_right ?_ _
  have hΦω : Measurable (Φ ω) := hΦ.comp (measurable_const.prodMk measurable_id)
  have h := @junction_tested_signed Ω mΩ P _ (K ω) _ W (ratio_regional_measurable hC hW) hmean
    hF1 _ hω (Φ ω) hΦω M (hΦM ω)
  simp only [D, one_mul, neg_one_mul]
  exact h

end KPZ.SHF
