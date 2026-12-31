module

public import KPZ.Defs.Bridge
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proposition 3.4 of the SHF paper: a tested mass for a frozen law

The core of the proof of (e.tested) (`paper-shf/sections/03-junction.tex`, Proposition 3.4):
for a frozen law `μ` of the path, a fresh weight `W` with `E[W(X)] = 1` and
`E[W(X) W(X')] ≥ 1`, and a test function `0 ≤ φ ≤ M`,
`E[(∫ φ W dμ - ∫ φ dμ)²] = ∬ φ(X) φ(X') (E[W(X) W(X')] - 1) dμ dμ ≤ M² ∬ (E[W W'] - 1) dμ dμ`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF

/-- `(y - m)² + 2 m y = y² + m²` in `[0, ∞]`, for finite `y` and `m`. -/
public theorem ennreal_sq_dev {y m : ℝ≥0∞} (hy : y ≠ ⊤) (hm : m ≠ ⊤) :
    ENNReal.ofReal ((y.toReal - m.toReal) ^ 2) + 2 * m * y = y ^ 2 + m ^ 2 := by
  set a := y.toReal with ha
  set b := m.toReal with hb
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hy' : y = ENNReal.ofReal a := (ENNReal.ofReal_toReal hy).symm
  have hm' : m = ENNReal.ofReal b := (ENNReal.ofReal_toReal hm).symm
  rw [hy', hm', ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ← ENNReal.ofReal_pow ha0, ← ENNReal.ofReal_pow hb0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **The tested mass for a frozen law.** -/
public theorem junction_tested_frozen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : Measure Path) [IsProbabilityMeasure μ]
    {W : Path × Ω → ℝ≥0∞} (hW : Measurable W) (hmean : ∀ X, ∫⁻ ω, W (X, ω) ∂P = 1)
    (hF1 : ∀ p : Path × Path, 1 ≤ ∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P) {Z : ℝ≥0∞}
    (hZ : ∫⁻ p, (∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P) ∂(μ.prod μ) ≤ 1 + Z)
    {φ : Path → ℝ≥0∞} (hφ : Measurable φ) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hφM : ∀ X, φ X ≤ M) :
    (∫⁻ ω, ENNReal.ofReal (((∫⁻ X, φ X * W (X, ω) ∂μ).toReal -
      (∫⁻ X, φ X ∂μ).toReal) ^ 2) ∂P) ≤ M ^ 2 * Z := by
  set m := ∫⁻ X, φ X ∂μ with hmdef
  have hmM : m ≤ M := (lintegral_mono hφM).trans (by rw [lintegral_const, measure_univ, mul_one])
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top hM hmM
  let Y (ω : Ω) := ∫⁻ X, φ X * W (X, ω) ∂μ
  have hfY : Measurable (fun q : Path × Ω => φ q.1 * W q) := (hφ.comp measurable_fst).mul hW
  have hYm : Measurable Y := hfY.lintegral_prod_left'
  have hWX (X : Path) : Measurable (fun ω => W (X, ω)) :=
    hW.comp (measurable_const.prodMk measurable_id)
  -- `E[Y] = m`
  have hY1 : ∫⁻ ω, Y ω ∂P = m := by
    rw [lintegral_lintegral_swap (f := fun (ω : Ω) (X : Path) => φ X * W (X, ω))
      (hfY.comp measurable_swap).aemeasurable]
    refine lintegral_congr fun X => ?_
    rw [lintegral_const_mul _ (hWX X), hmean, mul_one]
  have hYfin : ∀ᵐ ω ∂P, Y ω ≠ ⊤ :=
    (ae_lt_top hYm (by rw [hY1]; exact hmt)).mono fun _ h => h.ne
  -- `E[Y²] = ∬ φ φ' E[W W']`
  let F (p : Path × Path) := ∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P
  have hWW : Measurable (fun q : (Path × Path) × Ω => W (q.1.1, q.2) * W (q.1.2, q.2)) :=
    (hW.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hW.comp (measurable_fst.snd.prodMk measurable_snd))
  have hFm : Measurable F := hWW.lintegral_prod_right'
  have hY2 : ∫⁻ ω, Y ω ^ 2 ∂P = ∫⁻ p, φ p.1 * φ p.2 * F p ∂(μ.prod μ) := by
    have hsq (ω : Ω) : Y ω ^ 2 =
        ∫⁻ p, φ p.1 * W (p.1, ω) * (φ p.2 * W (p.2, ω)) ∂(μ.prod μ) := by
      have h : AEMeasurable (fun X => φ X * W (X, ω)) μ :=
        (hφ.mul (hW.comp (measurable_id.prodMk measurable_const))).aemeasurable
      rw [sq, ← lintegral_prod_mul (f := fun X => φ X * W (X, ω))
        (g := fun X => φ X * W (X, ω)) h h]
    simp_rw [hsq]
    have hm4 : Measurable (fun q : Ω × (Path × Path) =>
        φ q.2.1 * W (q.2.1, q.1) * (φ q.2.2 * W (q.2.2, q.1))) :=
      ((hφ.comp measurable_snd.fst).mul (hW.comp (measurable_snd.fst.prodMk measurable_fst))).mul
        ((hφ.comp measurable_snd.snd).mul (hW.comp (measurable_snd.snd.prodMk measurable_fst)))
    rw [lintegral_lintegral_swap
      (f := fun (ω : Ω) (p : Path × Path) => φ p.1 * W (p.1, ω) * (φ p.2 * W (p.2, ω)))
      hm4.aemeasurable]
    refine lintegral_congr fun p => ?_
    have hm2 : Measurable (fun ω => W (p.1, ω) * W (p.2, ω)) := (hWX p.1).mul (hWX p.2)
    rw [← lintegral_const_mul _ hm2]
    refine lintegral_congr fun ω => ?_
    ring
  -- `∬ φ φ' E[W W'] ≤ m² + M² Z`
  have hφφ : Measurable (fun p : Path × Path => φ p.1 * φ p.2) :=
    (hφ.comp measurable_fst).mul (hφ.comp measurable_snd)
  have hpt (p : Path × Path) : φ p.1 * φ p.2 * F p ≤ φ p.1 * φ p.2 + M ^ 2 * (F p - 1) := by
    have hF : F p = 1 + (F p - 1) := (add_tsub_cancel_of_le (hF1 p)).symm
    calc φ p.1 * φ p.2 * F p = φ p.1 * φ p.2 + φ p.1 * φ p.2 * (F p - 1) := by
          conv_lhs => rw [hF]
          rw [mul_add, mul_one]
      _ ≤ φ p.1 * φ p.2 + M ^ 2 * (F p - 1) := by
          gcongr
          rw [sq]
          exact mul_le_mul' (hφM _) (hφM _)
  have hsub : ∫⁻ p, (F p - 1) ∂(μ.prod μ) ≤ Z := by
    rw [lintegral_sub measurable_const (by simp) (Filter.Eventually.of_forall hF1)]
    simp only [lintegral_const, measure_univ, mul_one]
    exact tsub_le_iff_left.2 hZ
  have hmm : ∫⁻ p, φ p.1 * φ p.2 ∂(μ.prod μ) = m ^ 2 := by
    rw [lintegral_prod_mul hφ.aemeasurable hφ.aemeasurable, sq]
  have hY2le : ∫⁻ ω, Y ω ^ 2 ∂P ≤ m ^ 2 + M ^ 2 * Z := by
    rw [hY2]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left hφφ, hmm, lintegral_const_mul' _ _ (ENNReal.pow_ne_top hM)]
    gcongr
  -- the identity `(Y - m)² + 2 m Y = Y² + m²`
  have hdev : Measurable (fun ω => ENNReal.ofReal (((Y ω).toReal - m.toReal) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((ENNReal.measurable_toReal.comp hYm).sub_const _).pow_const _)
  have hid : ∫⁻ ω, ENNReal.ofReal (((Y ω).toReal - m.toReal) ^ 2) ∂P + 2 * m * m =
      ∫⁻ ω, Y ω ^ 2 ∂P + m ^ 2 := by
    have h := lintegral_congr_ae (hYfin.mono fun ω hω => ennreal_sq_dev hω hmt)
    rw [lintegral_add_left hdev, lintegral_const_mul _ hYm, hY1,
      lintegral_add_left (hYm.pow_const 2), lintegral_const, measure_univ, mul_one] at h
    exact h
  have h2m : 2 * m * m ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hmt) hmt
  refine ENNReal.le_of_add_le_add_right h2m ?_
  change ∫⁻ ω, ENNReal.ofReal (((Y ω).toReal - m.toReal) ^ 2) ∂P + 2 * m * m ≤ _
  rw [hid]
  calc ∫⁻ ω, Y ω ^ 2 ∂P + m ^ 2 ≤ m ^ 2 + M ^ 2 * Z + m ^ 2 := add_le_add_left hY2le _
    _ = M ^ 2 * Z + 2 * m * m := by ring

end KPZ.SHF
