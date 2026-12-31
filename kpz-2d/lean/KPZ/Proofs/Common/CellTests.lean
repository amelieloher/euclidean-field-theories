module

public import KPZ.Defs.Plane
import KPZ.Proofs.Foundations.Weight.Lattice

/-! Coordinate bounds and periodization on the centered cell of the square lattice. -/

open Function Set
open scoped ENNReal

namespace KPZ

/-- Each coordinate in the centered cell has magnitude below half the side. -/
public theorem cell_coord_lt {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {x : Plane} (hx : x ∈ cell l) (i : Fin 2) : 2 * |x i| < l.toReal := by
  have H := hx i
  rw [← ENNReal.ofReal_toReal hlt.ne] at H
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hl.ne' hlt.ne)).mp H

/-- On the centered cell, distance to the lattice equals the norm. -/
public theorem torusNorm_eq_norm_on_cell {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {x : Plane} (hx : x ∈ cell l) : torusNorm l x = ‖x‖ := by
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  apply le_antisymm
  · simpa only [torusNorm, dist_zero_right] using
      Metric.infDist_le_dist_of_mem (x := x) (WeightAux.zero_mem_lattice l)
  · by_contra! h
    obtain ⟨β, hβ, hb⟩ := (Metric.infDist_lt_iff ⟨0, WeightAux.zero_mem_lattice l⟩).mp h
    have H (i : Fin 2) : |x i| ≤ |(x - β) i| := by
      obtain ⟨m, hm⟩ := hβ
      have hbβ : β i = l.toReal * (m i : ℝ) := congrArg (fun y : Plane => y i) hm.symm
      change |x i| ≤ |x i - β i|
      rw [hbβ]
      by_cases hi : m i = 0
      · simp [hi]
      · have ho : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
        have hβ' : l.toReal ≤ |l.toReal * (m i : ℝ)| := by
          rw [abs_mul, abs_of_nonneg hL.le]
          exact le_mul_of_one_le_right hL.le ho
        have ht := abs_sub_le (x i) 0 (x i - l.toReal * (m i : ℝ))
        rw [sub_zero, zero_sub, abs_neg, sub_sub_cancel] at ht
        linarith [cell_coord_lt hl hlt hx i]
    have hn : ‖x‖ ≤ ‖x - β‖ := by
      simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (abs_nonneg _) (H i) 2)
    exact (not_lt_of_ge hn) (by rwa [dist_eq_norm] at hb)

/-- The support of the planar test is contained in the centered cell. -/
public theorem cell_contains_test {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : support f ⊆ Metric.closedBall 0 (5 / 16)) :
    support f ⊆ cell l := by
  have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
  intro x hx i
  rw [← ENNReal.ofReal_toReal hlt.ne]
  apply (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans_le hL)).2
  have h := hf hx
  rw [Metric.mem_closedBall, dist_zero_right] at h
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  change 2 * |x i| < l.toReal
  linarith only [hi, h, hL]

private theorem translate_leaves_cell {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {x : Plane} (hx : x ∈ cell l) {β : Plane} (hb : β ∈ lattice l) (hb₀ : β ≠ 0) :
    x - β ∉ cell l := by
  intro hy
  obtain ⟨m, rfl⟩ := hb
  have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
  have hL₀ : 0 < l.toReal := zero_lt_one.trans_le hL
  let β := l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))
  have hm : ∃ i, m i ≠ 0 := by
    by_contra! h
    apply hb₀
    ext i
    change l.toReal * (m i : ℝ) = 0
    rw [h i]
    simp
  obtain ⟨i, hi⟩ := hm
  have hx' := cell_coord_lt (zero_lt_one.trans_le hl) hlt hx i
  have hy' := cell_coord_lt (zero_lt_one.trans_le hl) hlt hy i
  change 2 * |x i - l.toReal * m i| < l.toReal at hy'
  have ha : |x i| < l.toReal / 2 := by linarith only [hx']
  have hb : |x i - l.toReal * m i| < l.toReal / 2 := by linarith only [hy']
  have ha := abs_lt.mp ha
  have hb := abs_lt.mp hb
  have hc : (1 : ℝ) ≤ |(m i : ℝ)| := by
    exact_mod_cast Int.one_le_abs hi
  rw [le_abs] at hc
  rcases hc with hc | hc
  · have := mul_le_mul_of_nonneg_left hc hL₀.le
    linarith
  · have := mul_le_mul_of_nonneg_left hc hL₀.le
    linarith

/-- Periodization agrees with the supported planar test inside the centered cell. -/
public theorem periodize_eq_on_cell {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : support f ⊆ Metric.closedBall 0 (5 / 16))
    {x : Plane} (hx : x ∈ cell l) : periodize l f x = f x := by
  let z : lattice l := ⟨0, ⟨0, by ext i; simp⟩⟩
  rw [periodize, tsum_eq_single z]
  · change f (x - 0) = f x
    rw [sub_zero]
  · intro β hβ
    have hb : (β : Plane) ≠ 0 := fun hh => hβ (Subtype.ext hh)
    exact notMem_support.mp fun hs =>
      translate_leaves_cell hl hlt hx β.property hb ((cell_contains_test hl hlt hf) hs)

end KPZ
