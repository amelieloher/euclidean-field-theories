module

public import KPZ.Defs.WeakExpansion
import KPZ.Proofs.Sec06.OneStep.RowMoment
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.Real.Pi.Bounds

/-! The fundamental-square representatives and choice of smoothing length
in Steps 1 and 4 of the proof of Lemma 6.10. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.CovarianceExpansion

public theorem representative_sub_mem (l : ℝ≥0∞) (x : Plane) :
    torusRepresentative l x - x ∈ lattice l := by
  refine ⟨fun i => -⌊x i / l.toReal + 1 / 2⌋, ?_⟩
  ext i
  change l.toReal * ((-⌊x i / l.toReal + 1 / 2⌋ : ℤ) : ℝ) =
    x i - l.toReal * (⌊x i / l.toReal + 1 / 2⌋ : ℝ) - x i
  rw [Int.cast_neg]
  ring

private theorem abs_representative_coord {l : ℝ≥0∞} (hl : 0 < l.toReal)
    (x : Plane) (i : Fin 2) : |torusRepresentative l x i| ≤ l.toReal / 2 := by
  let a := x i / l.toReal + 1 / 2
  have hf := Int.floor_le a
  have hg := Int.lt_floor_add_one a
  have he : x i = l.toReal * (a - 1 / 2) := by
    dsimp [a]
    field_simp
    ring
  change |x i - l.toReal * (⌊a⌋ : ℝ)| ≤ _
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left hf hl.le
    linarith only [this, he, mul_sub l.toReal a (1 / 2)]
  · have := mul_lt_mul_of_pos_left hg hl
    linarith only [this, he, mul_add l.toReal (⌊a⌋ : ℝ) 1, mul_sub l.toReal a (1 / 2)]

private theorem norm_representative_le_sub {l : ℝ≥0∞} (hl : 0 < l.toReal) (x : Plane)
    (m : Fin 2 → ℤ) :
    ‖torusRepresentative l x‖ ≤ ‖x - l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  let a := torusRepresentative l x i
  let b : ℤ := ⌊x i / l.toReal + 1 / 2⌋ - m i
  have he : (x - l.toReal • WithLp.toLp 2 (fun j => (m j : ℝ))) i =
      a + l.toReal * (b : ℝ) := by
    change x i - l.toReal * (m i : ℝ) =
      x i - l.toReal * (⌊x i / l.toReal + 1 / 2⌋ : ℝ) + l.toReal * (b : ℝ)
    rw [Int.cast_sub]
    ring
  have h := abs_representative_coord hl x i
  have hab : |a| ≤ |a + l.toReal * (b : ℝ)| := by
    by_cases hz : b = 0
    · simp [hz]
    have hb : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have hc : l.toReal ≤ |l.toReal * (b : ℝ)| := by
      rw [abs_mul, abs_of_pos hl]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hl.le
    have hd := abs_sub (a + l.toReal * (b : ℝ)) a
    rw [add_sub_cancel_left] at hd
    change |a| ≤ _ at h
    linarith only [h, hc, hd]
  rw [he, ← sq_abs a, ← sq_abs (a + l.toReal * (b : ℝ))]
  exact pow_le_pow_left₀ (abs_nonneg _) hab 2

public theorem norm_representative {l : ℝ≥0∞} (hl : 0 < l.toReal) (x : Plane) :
    ‖torusRepresentative l x‖ = torusNorm l x := by
  apply le_antisymm
  · rw [torusNorm, Metric.le_infDist ⟨0, WeightAux.zero_mem_lattice l⟩]
    rintro y ⟨m, rfl⟩
    rw [dist_eq_norm]
    exact norm_representative_le_sub hl x m
  · have ha : x - torusRepresentative l x ∈ lattice l := by
      simpa only [neg_sub] using WeightAux.neg_mem_lattice (representative_sub_mem l x)
    refine (Metric.infDist_le_dist_of_mem ha).trans_eq ?_
    rw [dist_eq_norm, sub_sub_cancel]

/-- At side lengths at least √2 use the larger of √2 and the centre distance. -/
@[expose] public noncomputable def smoothingLength (l : ℝ≥0∞) (y : Plane) : ℝ :=
  if Real.sqrt 2 ≤ l.toReal then max (Real.sqrt 2) (torusNorm l y) else 1

/-- The matching planar choice of units. -/
@[expose] public noncomputable def planeSmoothingLength (y : Plane) : ℝ :=
  max (Real.sqrt 2) ‖y‖

public theorem smoothingLength_bounds {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (y : Plane) :
    1 ≤ smoothingLength l y ∧ smoothingLength l y ≤ l.toReal ∧
      smoothingLength l y ≤ 2 * (1 + torusNorm l y) := by
  have hs₁ : 1 ≤ Real.sqrt 2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  have hs₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hL : 1 ≤ l.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
  have hn : 0 ≤ torusNorm l y := Metric.infDist_nonneg
  unfold smoothingLength
  split
  · rename_i h
    exact ⟨hs₁.trans (le_max_left _ _),
      max_le h (OneStep.torusNorm_le_side (zero_lt_one.trans_le hl) hlt y),
      max_le (hs₂.trans (by linarith)) (by linarith)⟩
  · exact ⟨le_rfl, hL, by linarith⟩

public theorem smoothingLength_log {a r u : ℝ} (ha : 1 ≤ a) (har : a ≤ 2 * r) (hr : 1 ≤ r)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hur : u * Real.log r ≤ 1) :
    0 ≤ Real.log a / (2 * Real.pi) ∧ u * (Real.log a / (2 * Real.pi)) ≤ 1 / 2 := by
  have hr₀ := zero_lt_one.trans_le hr
  have hlog : Real.log a ≤ Real.log 2 + Real.log r :=
    (Real.log_le_log (zero_lt_one.trans_le ha) har).trans_eq
      (Real.log_mul (by norm_num) hr₀.ne')
  have hlog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hul : u * Real.log a ≤ 2 := calc
    _ ≤ u * (Real.log 2 + Real.log r) := mul_le_mul_of_nonneg_left hlog hu.le
    _ ≤ 2 := by
      rw [mul_add]
      have h := mul_le_mul_of_nonneg_left hlog₂ hu.le
      linarith only [hur, h, hu₁]
  constructor
  · exact div_nonneg (Real.log_nonneg ha) (by positivity)
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith only [hul, Real.pi_gt_three]

end KPZ.CovarianceExpansion
