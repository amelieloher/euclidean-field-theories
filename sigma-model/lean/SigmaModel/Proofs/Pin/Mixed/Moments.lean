module

public import SigmaModel.Statements.Pin.Primitive
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Finite deterministic majorants in the labelwise moments of L4643–L4652. -/

@[expose] public section

namespace SigmaModel.PinMixed

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ}

/-- Real-valued form of the finite maximum, used when all entries have finite moments. -/
noncomputable def supReal {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ) (F : I → Ω → E) : ℝ :=
  (pinSup μ p F).toReal

theorem supReal_nonneg {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    (F : I → Ω → E) : 0 ≤ supReal μ p F := ENNReal.toReal_nonneg

theorem pinSup_ne_top {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {F : I → Ω → E} (hF : ∀ i, MemLp (F i) (ENNReal.ofReal p) μ) :
    pinSup μ p F ≠ ⊤ := by
  classical
  unfold pinSup
  apply ne_of_lt
  exact Finset.sup_lt_iff (by simp) |>.mpr fun i _ => (hF i).eLpNorm_lt_top

theorem ofReal_supReal {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {F : I → Ω → E} (hF : ∀ i, MemLp (F i) (ENNReal.ofReal p) μ) :
    ENNReal.ofReal (supReal μ p F) = pinSup μ p F :=
  ENNReal.ofReal_toReal (pinSup_ne_top hF)

theorem norm_le_supReal {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {F : I → Ω → E} (hF : ∀ i, MemLp (F i) (ENNReal.ofReal p) μ) (i : I) :
    (eLpNorm (F i) (ENNReal.ofReal p) μ).toReal ≤ supReal μ p F :=
  ENNReal.toReal_mono (pinSup_ne_top hF)
    (Finset.le_sup (f := fun i => eLpNorm (F i) (ENNReal.ofReal p) μ) (Finset.mem_univ i))

theorem supReal_le {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {F : I → Ω → E} (hF : ∀ i, MemLp (F i) (ENNReal.ofReal p) μ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, (eLpNorm (F i) (ENNReal.ofReal p) μ).toReal ≤ C) :
    supReal μ p F ≤ C := by
  apply ENNReal.ofReal_le_ofReal_iff (by exact hC) |>.mp
  rw [ofReal_supReal hF]
  apply Finset.sup_le
  intro i _
  rw [← ENNReal.ofReal_toReal (hF i).eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal (h i)

/-- Weighted Minkowski for a pointwise real majorant, with real-valued Lp norms. -/
theorem moment_majorant {I E F : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedAddCommGroup F] (hp : 1 ≤ p) {f : Ω → E} {g : I → Ω → F}
    (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) μ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ q, ‖f q‖ ≤ ∑ i, w i * ‖g i q‖) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
      ∑ i, w i * (eLpNorm (g i) (ENNReal.ofReal p) μ).toReal := by
  have h₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hp
  have he : (fun q => ∑ i, w i * ‖g i q‖) =
      ∑ i, w i • (fun q => ‖g i q‖) := by ext q; simp
  have hm := eLpNorm_mono_real (p := ENNReal.ofReal p)
    hf.aestronglyMeasurable h
  rw [he] at hm
  apply ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) ENNReal.toReal_nonneg : 0 ≤ ∑ i,
    w i * (eLpNorm (g i) (ENNReal.ofReal p) μ).toReal) |>.mp
  rw [ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) ENNReal.toReal_nonneg)]
  refine hm.trans ((eLpNorm_sum_le h₁).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hw i),
    eLpNorm_norm _ (hg i).aestronglyMeasurable, ENNReal.ofReal_mul (hw i),
    ENNReal.ofReal_toReal (hg i).eLpNorm_ne_top]

/-- The sum of two finite row majorants with possibly different column spaces. -/
theorem majorant_two {I K E F G : Type*} [Fintype I] [Fintype K]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (hp : 1 ≤ p) {f : Ω → E} {g : I → Ω → F} {h : K → Ω → G}
    (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) μ)
    (hh : ∀ k, MemLp (h k) (ENNReal.ofReal p) μ)
    (a : I → ℝ) (b : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (H G₀ : ℝ) (hH : ∀ i, (eLpNorm (g i) (ENNReal.ofReal p) μ).toReal ≤ H)
    (hG : ∀ k, (eLpNorm (h k) (ENNReal.ofReal p) μ).toReal ≤ G₀)
    (hle : ∀ q, ‖f q‖ ≤ (∑ i, a i * ‖g i q‖) + ∑ k, b k * ‖h k q‖) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ (∑ i, a i) * H + (∑ k, b k) * G₀ := by
  let v : I ⊕ K → Ω → ℝ := Sum.elim (fun i q => ‖g i q‖) (fun k q => ‖h k q‖)
  let w : I ⊕ K → ℝ := Sum.elim a b
  have hv (i) : MemLp (v i) (ENNReal.ofReal p) μ := by
    cases i with
    | inl i => exact (hg i).norm
    | inr k => exact (hh k).norm
  have hw (i) : 0 ≤ w i := by cases i with | inl i => exact ha i | inr k => exact hb k
  have hle' (q) : ‖f q‖ ≤ ∑ i, w i * ‖v i q‖ := by
    simpa only [Fintype.sum_sum_type, w, v, Sum.elim_inl, Sum.elim_inr,
      Real.norm_of_nonneg (norm_nonneg _)] using hle q
  refine (moment_majorant hp hf hv w hw hle').trans ?_
  rw [Fintype.sum_sum_type, Finset.sum_mul, Finset.sum_mul]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    change a i * (eLpNorm (fun q => ‖g i q‖) (ENNReal.ofReal p) μ).toReal ≤ a i * H
    rw [eLpNorm_norm _ (hg i).aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (hH i) (ha i)
  · apply Finset.sum_le_sum
    intro k _
    change b k * (eLpNorm (fun q => ‖h k q‖) (ENNReal.ofReal p) μ).toReal ≤ b k * G₀
    rw [eLpNorm_norm _ (hh k).aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (hG k) (hb k)

end SigmaModel.PinMixed
