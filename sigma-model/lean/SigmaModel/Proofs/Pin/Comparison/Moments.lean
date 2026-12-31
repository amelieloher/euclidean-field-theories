module

public import SigmaModel.Statements.Pin.Primitive
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Finite row majorants and Hölder for the comparisons at L4653–L4659. -/

public section

namespace SigmaModel.PinComparisonAux

open MeasureTheory
open scoped ENNReal

variable {Ω I E F : Type*} [MeasurableSpace Ω] [Fintype I]
  [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure Ω}

/-- A deterministic finite row majorant bounds the moment by its row mass. -/
theorem row_moment {p : ℝ} (hp : 1 ≤ p)
    {f : Ω → E} {h : I → Ω → F}
    (hf : AEStronglyMeasurable f μ) (hh : ∀ y, AEStronglyMeasurable (h y) μ)
    {w : I → ℝ} (hw : ∀ y, 0 ≤ w y) {B : ℝ} (hB : ∑ y, w y ≤ B)
    {H : ℝ≥0∞} (hH : ∀ y, eLpNorm (h y) (ENNReal.ofReal p) μ ≤ H)
    (hbound : ∀ q, ‖f q‖ ≤ ∑ y, w y * ‖h y q‖) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B * H := by
  classical
  have he : (fun q => ∑ y, w y * ‖h y q‖) =
      ∑ y, w y • (fun q => ‖h y q‖) := by ext q; simp
  have hm := eLpNorm_mono_real (p := ENNReal.ofReal p) hf hbound
  rw [he] at hm
  refine hm.trans ((eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_)
  calc
    _ ≤ ∑ y, ENNReal.ofReal (w y) * H := by
      apply Finset.sum_le_sum
      intro y _
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hw y), eLpNorm_norm _ (hh y)]
      exact mul_le_mul_right (hH y) _
    _ = ENNReal.ofReal (∑ y, w y) * H := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun y _ => hw y)]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hB) _

/-- A finite supremum bounds any one of its entries. -/
theorem entry_le_sup {p : ℝ} (h : I → Ω → E) (i : I) :
    eLpNorm (h i) (ENNReal.ofReal p) μ ≤ pinSup μ p h :=
  Finset.le_sup (f := fun i => eLpNorm (h i) (ENNReal.ofReal p) μ) (Finset.mem_univ i)

/-- Two deterministic row majorants with different column sets. -/
theorem row_moment_two {K G : Type*} [Fintype K] [NormedAddCommGroup G]
    {p : ℝ} (hp : 1 ≤ p) {f : Ω → E} {h : I → Ω → F} {g : K → Ω → G}
    (hf : AEStronglyMeasurable f μ) (hh : ∀ y, AEStronglyMeasurable (h y) μ)
    (hg : ∀ z, AEStronglyMeasurable (g z) μ)
    {w : I → ℝ} {v : K → ℝ} (hw : ∀ y, 0 ≤ w y) (hv : ∀ z, 0 ≤ v z)
    {B C : ℝ} (hB : ∑ y, w y ≤ B) (hC : ∑ z, v z ≤ C)
    {H M : ℝ≥0∞} (hH : ∀ y, eLpNorm (h y) (ENNReal.ofReal p) μ ≤ H)
    (hM : ∀ z, eLpNorm (g z) (ENNReal.ofReal p) μ ≤ M)
    (hbound : ∀ q, ‖f q‖ ≤ (∑ y, w y * ‖h y q‖) + ∑ z, v z * ‖g z q‖) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B * H + ENNReal.ofReal C * M := by
  classical
  let F₁ (q : Ω) := ∑ y, w y * ‖h y q‖
  let F₂ (q : Ω) := ∑ z, v z * ‖g z q‖
  have hm₁ : AEStronglyMeasurable F₁ μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun y _ =>
      aestronglyMeasurable_const.mul (hh y).norm
  have hm₂ : AEStronglyMeasurable F₂ μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun z _ =>
      aestronglyMeasurable_const.mul (hg z).norm
  refine (eLpNorm_mono_real hf hbound).trans
    ((eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp) (f := F₁) (g := F₂)).trans ?_)
  exact add_le_add (row_moment hp hm₁ hh hw hB hH (fun q => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (norm_nonneg _))]))
    (row_moment hp hm₂ hg hv hC hM (fun q => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hv z) (norm_nonneg _))]))

/-- Taking the squared norm halves the moment exponent. -/
theorem square_moment {p : ℝ} (hp : 0 ≤ p) {f : Ω → E}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun q => ‖f q‖ ^ 2) (ENNReal.ofReal (p / 2)) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ 2 := by
  have h := eLpNorm_norm_rpow (p := ENNReal.ofReal (p / 2)) f hf
    (by norm_num : (0 : ℝ) < 2)
  simp only [Real.rpow_two, ENNReal.rpow_two] at h
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p / 2)] at h
  simpa using h

/-- The difference of squared norms is controlled by the product of the
difference and the sum of the two norms. -/
theorem square_difference_moment {p : ℝ} (hp : 2 ≤ p) {f g : Ω → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun q => ‖f q‖ ^ 2 - ‖g q‖ ^ 2) (ENNReal.ofReal (p / 2)) μ ≤
      eLpNorm (fun q => f q - g q) (ENNReal.ofReal p) μ *
        (eLpNorm f (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ) := by
  have hp' : 0 < p / 2 := by linarith
  let : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p)
      (ENNReal.ofReal (p / 2)) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < p),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ p⁻¹) (by positivity),
      ← ENNReal.ofReal_inv_of_pos hp']
    congr 1
    field_simp
    norm_num⟩
  have hm : AEStronglyMeasurable (fun q => ‖f q‖ + ‖g q‖) μ := hf.norm.add hg.norm
  have hd : AEStronglyMeasurable (fun q => f q - g q) μ := hf.sub hg
  refine (eLpNorm_mono_real (g := fun q => ‖f q - g q‖ * (‖f q‖ + ‖g q‖))
    ((hf.norm.pow 2).sub (hg.norm.pow 2)) (fun q => ?_)).trans ?_
  · change |‖f q‖ ^ 2 - ‖g q‖ ^ 2| ≤ _
    rw [show ‖f q‖ ^ 2 - ‖g q‖ ^ 2 =
      (‖f q‖ - ‖g q‖) * (‖f q‖ + ‖g q‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f q‖ + ‖g q‖)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  · have hholder : eLpNorm (fun q => ‖f q - g q‖ * (‖f q‖ + ‖g q‖))
        (ENNReal.ofReal (p / 2)) μ ≤
        eLpNorm (fun q => ‖f q - g q‖) (ENNReal.ofReal p) μ *
          eLpNorm (fun q => ‖f q‖ + ‖g q‖) (ENNReal.ofReal p) μ :=
      eLpNorm_smul_le_mul_eLpNorm hd.norm hm
    refine hholder.trans ?_
    rw [eLpNorm_norm _ hd]
    apply mul_le_mul_right
    exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (by linarith : 1 ≤ p))
      (f := fun q => ‖f q‖) (g := fun q => ‖g q‖)).trans_eq
        (congrArg₂ (· + ·) (eLpNorm_norm _ hf) (eLpNorm_norm _ hg))

end SigmaModel.PinComparisonAux
