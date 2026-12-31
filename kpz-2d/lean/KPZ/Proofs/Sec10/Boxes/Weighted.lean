module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Summing the weighted box estimates and measuring continuous suprema. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Boxes

/-- Coordinatewise polynomial weight on the four integer coordinates. -/
@[expose] public noncomputable def boxWeight (a : ℝ) (i : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ :=
  (1 + |(i.1.1 : ℝ)|) ^ (-(a/4)) * (1 + |(i.1.2 : ℝ)|) ^ (-(a/4)) *
    ((1 + |(i.2.1 : ℝ)|) ^ (-(a/4)) * (1 + |(i.2.2 : ℝ)|) ^ (-(a/4)))

public theorem boxWeight_pos (a : ℝ) (i : (ℤ × ℤ) × (ℤ × ℤ)) : 0 < boxWeight a i := by
  dsimp [boxWeight]
  positivity

private theorem summable_weight {a q : ℝ} (haq : 1 < a*q/4) :
    Summable (fun i => (boxWeight a i)^q) := by
  let f (z : ℤ) := (1+|(z : ℝ)|)^(-(a*q/4))
  have hf : Summable f := by
    refine ((Real.summable_one_div_int_add_rpow (1/2) (a*q/4)).mpr haq).of_nonneg_of_le
      (fun z => by dsimp [f]; positivity) ?_
    intro z
    have h : |(z : ℝ)+1/2| ≤ 1+|(z : ℝ)| := by
      have hh := abs_add_le (z : ℝ) (1/2)
      norm_num at hh
      linarith only [hh]
    have h' := Real.rpow_le_rpow (abs_nonneg _) h (by positivity : 0 ≤ a*q/4)
    dsimp [f]
    rw [Real.rpow_neg (by positivity), one_div]
    exact inv_anti₀ (by
      apply Real.rpow_pos_of_pos
      rw [abs_pos]
      intro he
      have hz : (2*z : ℤ) = -1 := by exact_mod_cast (show 2*(z : ℝ) = -1 by linarith only [he])
      omega) h'
  have hg (z : ℤ) : 0 ≤ f z := by dsimp [f]; positivity
  have hp := hf.mul_of_nonneg hf hg hg
  refine (hp.mul_of_nonneg hp (fun i => mul_nonneg (hg i.1) (hg i.2))
    (fun i => mul_nonneg (hg i.1) (hg i.2))).congr ?_
  intro i
  have he (z : ℤ) : ((1+|(z : ℝ)|)^(-(a/4)))^q = f z := by
    rw [← Real.rpow_mul (by positivity)]
    dsimp [f]
    rw [show -(a/4)*q = -(a*q/4) by ring]
  unfold boxWeight
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  simp only [he]

/-- Comparison of the continuum weight with the product of four lattice weights. -/
public theorem weight_comparison {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (i : (ℤ × ℤ) × (ℤ × ℤ))
    (h₁ : 1 + |(i.1.1 : ℝ)| ≤ 3*b) (h₂ : 1 + |(i.1.2 : ℝ)| ≤ 3*b)
    (h₃ : 1 + |(i.2.1 : ℝ)| ≤ 3*b) (h₄ : 1 + |(i.2.2 : ℝ)| ≤ 3*b) :
    (b^a)⁻¹ ≤ 3^a * boxWeight a i := by
  have hn {z : ℝ} (hz : 1+|z| ≤ 3*b) :
      (3*b)^(-(a/4)) ≤ (1+|z|)^(-(a/4)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hz (by positivity))
  have hh := mul_le_mul (mul_le_mul (hn h₁) (hn h₂) (by positivity) (by positivity))
    (mul_le_mul (hn h₃) (hn h₄) (by positivity) (by positivity))
    (by positivity) (by positivity)
  have he : (3*b)^(-(a/4)) * (3*b)^(-(a/4)) * ((3*b)^(-(a/4)) * (3*b)^(-(a/4))) =
      (3*b)^(-a) := by
    simp only [← Real.rpow_add (show 0 < 3*b by positivity)]
    congr 1
    ring
  rw [he, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hb.le] at hh
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (3 : ℝ)^a by positivity)
  rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by positivity : (3 : ℝ)^a ≠ 0), mul_one] at hh'
  exact hh'

/-- The supremum over a separable parameter space is measurable for measurable
sections and continuous paths. -/
public theorem measurable_sup_continuous {Z Ω : Type} [TopologicalSpace Z] [SeparableSpace Z]
    [MeasurableSpace Ω] {f : Z → Ω → ℝ≥0∞}
    (hm : ∀ z, Measurable (f z)) (hc : ∀ ω, Continuous (fun z => f z ω)) :
    Measurable (fun ω => ⨆ z, f z ω) := by
  obtain ⟨s, hs, hd⟩ := exists_countable_dense Z
  have : Countable s := hs.to_subtype
  have he (ω : Ω) : (⨆ z : Z, f z ω) = ⨆ z : s, f z ω := by
    apply le_antisymm
    · apply iSup_le
      intro z
      have ht : s ⊆ {w | f w ω ≤ ⨆ b : s, f b ω} :=
        fun w hw => le_iSup (fun b : s => f b ω) ⟨w, hw⟩
      exact closure_minimal ht (isClosed_le (hc ω) continuous_const) (hd z)
    · exact iSup_le fun z : s => le_iSup (fun b : Z => f b ω) z.val
  simp_rw [he]
  exact Measurable.iSup fun z : s => hm z.val

/-- The weighted (q)-moment follows by summing (q)-powers on the boxes. -/
public theorem weighted_norm {a q : ℝ} (hq : 0 < q) (haq : 1 < a*q/4) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (X : Ω → ℝ≥0∞) (Y : ((ℤ × ℤ) × (ℤ × ℤ)) → Ω → ℝ≥0∞) (B : ℝ),
      0 ≤ B → Measurable X → (∀ i, Measurable (Y i)) →
      (∀ i, eLpNorm (Y i) (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) →
      (∀ ω, X ω ≤ ⨆ i, ENNReal.ofReal (3^a * boxWeight a i) * Y i ω) →
      eLpNorm X (ENNReal.ofReal q) P ≤ ENNReal.ofReal (C * B) := by
  let w (i : (ℤ × ℤ) × (ℤ × ℤ)) := 3^a * boxWeight a i
  have hw (i) : 0 < w i := mul_pos (by positivity) (boxWeight_pos a i)
  have hs : Summable fun i => (w i)^q := by
    have he (i) : (w i)^q = ((3 : ℝ)^a)^q * (boxWeight a i)^q :=
      Real.mul_rpow (by positivity) (boxWeight_pos _ _).le
    simp_rw [he]
    exact (summable_weight haq).mul_left _
  let M := ∑' i, (w i)^q
  have hM : 0 ≤ M := tsum_nonneg fun i => Real.rpow_nonneg (hw i).le _
  let C := (1+M) ^ (1/q)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Ω _ P X Y B hB hX hY hnorm hdom
  have hq₀ : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hnorm_eq (f : Ω → ℝ≥0∞) (hf : Measurable f) :
      eLpNorm f (ENNReal.ofReal q) P = (∫⁻ ω, (f ω)^q ∂P) ^ (1/q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le]
    simp only [enorm_eq_self]
  have hYq (i) : (∫⁻ ω, (Y i ω)^q ∂P) ≤ (ENNReal.ofReal B)^q := by
    have hi := hnorm i
    rw [hnorm_eq _ (hY i)] at hi
    have hh := ENNReal.rpow_le_rpow hi hq.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at hh
  have hXq : (∫⁻ ω, (X ω)^q ∂P) ≤ ENNReal.ofReal (M * B^q) := by
    calc
      _ ≤ ∫⁻ ω, ∑' i, ENNReal.ofReal ((w i)^q) * (Y i ω)^q ∂P := by
        apply lintegral_mono
        intro ω
        refine (ENNReal.rpow_le_rpow (hdom ω) hq.le).trans ?_
        apply (ENNReal.rpow_le_rpow_iff (inv_pos.mpr hq)).mp
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
        apply iSup_le
        intro i
        apply (ENNReal.rpow_le_rpow_iff hq).mp
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg (hw i).le hq.le]
        exact ENNReal.le_tsum (f := fun j => ENNReal.ofReal (w j ^ q) * (Y j ω)^q) i
      _ ≤ _ := by
        have hmeas (i) : Measurable fun ω => ENNReal.ofReal (w i^q) * (Y i ω)^q :=
          measurable_const.mul ((hY i).pow_const q)
        rw [lintegral_tsum (fun i => (hmeas i).aemeasurable)]
        have hconst (i) : (∫⁻ ω, ENNReal.ofReal (w i^q) * (Y i ω)^q ∂P) =
            ENNReal.ofReal (w i^q) * ∫⁻ ω, (Y i ω)^q ∂P :=
          lintegral_const_mul _ ((hY i).pow_const q)
        simp_rw [hconst]
        refine (ENNReal.tsum_le_tsum (fun i => mul_le_mul_right (hYq i) _)).trans_eq ?_
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun i => Real.rpow_nonneg (hw i).le q) hs,
          ENNReal.ofReal_rpow_of_nonneg hB hq.le, ← ENNReal.ofReal_mul hM]
  rw [hnorm_eq X hX]
  refine (ENNReal.rpow_le_rpow hXq (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hM (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
    mul_one_div_cancel hq.ne', Real.rpow_one]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hM (by dsimp [M]; linarith) (by positivity)) hB)

end KPZ.Boxes
