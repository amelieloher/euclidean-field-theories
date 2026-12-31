module

public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.Floor
import KPZ.Proofs.Common.Lattice

/-!
# The square mesh on the torus

Use half-open cells, so the mesh in the proof of Lemma 5.9 assigns every atom
at a seam to one cell.
-/

open scoped ENNReal

namespace KPZ

/-- Coordinate labels of a square mesh with `N` subdivisions on each axis. -/
@[expose] public noncomputable def gridIndex (l : ℝ≥0∞) (N : ℕ) (x : Plane) (i : Fin 2) : ℤ :=
  ⌊(torusRep l x i + l.toReal / 2) / (l.toReal / N)⌋

public theorem gridIndex_range {l : ℝ≥0∞} (hl : 0 < l.toReal) {N : ℕ} (hN : 0 < N)
    (x : Plane) (i : Fin 2) : 0 ≤ gridIndex l N x i ∧ gridIndex l N x i < N := by
  have hr : torusRep l x i ∈ Set.Ico (-(l.toReal / 2)) (-(l.toReal / 2) + l.toReal) := by
    simpa only [torusRep, dite_eq_left hl] using toIcoMod_mem_Ico hl (-(l.toReal / 2)) (x i)
  have hs : (0 : ℝ) < l.toReal / N := div_pos hl (Nat.cast_pos.mpr hN)
  unfold gridIndex
  constructor
  · exact Int.floor_nonneg.mpr (div_nonneg (by linarith [hr.1]) hs.le)
  · apply Int.floor_lt.mpr
    rw [div_lt_iff₀ hs, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    linarith [hr.2]

public theorem gridIndex_fiber_measurable (l : ℝ≥0∞) (N : ℕ) (k : Fin 2 → ℤ) :
    MeasurableSet {x : Plane | gridIndex l N x = k} := by
  have hm (i : Fin 2) : Measurable (fun x : Plane => gridIndex l N x i) :=
    Int.measurable_floor.comp ((((PiLp.continuous_apply 2 _ i).measurable.comp
      (Maps.measurable_torusRep l)).add_const _).div_const _)
  exact (Measurable.of_eval hm) (measurableSet_singleton k)

public theorem grid_same_index_dist {l : ℝ≥0∞} (hl : 0 < l.toReal)
    {N : ℕ} (hN : 0 < N) {x y : Plane} (he : gridIndex l N x = gridIndex l N y) :
    torusNorm l (x - y) < 2 * (l.toReal / N) := by
  let s : ℝ := l.toReal / N
  have hs : 0 < s := div_pos hl (Nat.cast_pos.mpr hN)
  let d := torusRep l x - torusRep l y
  have hβ : x - y - d ∈ lattice l := by
    convert KPZ.sub_mem_lattice (WeightAux.torusRep_sub_mem l y)
      (WeightAux.torusRep_sub_mem l x) using 1
    dsimp [d]
    abel
  have hd (i : Fin 2) : |d i| < s := by
    have hi := congrFun he i
    change ⌊(torusRep l x i + l.toReal / 2) / s⌋ =
      ⌊(torusRep l y i + l.toReal / 2) / s⌋ at hi
    let a := (torusRep l x i + l.toReal / 2) / s
    let b := (torusRep l y i + l.toReal / 2) / s
    change ⌊a⌋ = ⌊b⌋ at hi
    have ha := Int.floor_le a
    have ha' := Int.lt_floor_add_one a
    have hb := Int.floor_le b
    have hb' := Int.lt_floor_add_one b
    rw [hi] at ha ha'
    have h₁ : a - b < 1 := by linarith
    have h₂ : -(a - b) < 1 := by linarith
    have hh : |a - b| < 1 := abs_lt.mpr ⟨by linarith, h₁⟩
    change |torusRep l x i - torusRep l y i| < s
    dsimp [a, b] at hh
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hs, div_lt_iff₀ hs,
      one_mul] at hh
    exact hh
  have hnorm : ‖d‖ < 2 * s := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h₀ := (sq_lt_sq₀ (abs_nonneg _) hs.le).mpr (hd 0)
    have h₁ := (sq_lt_sq₀ (abs_nonneg _) hs.le).mpr (hd 1)
    rw [sq_abs] at h₀ h₁
    nlinarith only [h₀, h₁, sq_nonneg s]
  apply lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hβ)
  rwa [dist_eq_norm, sub_sub_cancel]

/-- A close pair has a bounded difference of labels modulo the mesh size. -/
public theorem gridIndex_near {l : ℝ≥0∞} (hl : 0 < l.toReal)
    {N : ℕ} (hN : 0 < N) {x y : Plane} {R : ℝ} (hxy : torusNorm l (x - y) < R) :
    ∃ m : Fin 2 → ℤ, ∀ i, |((gridIndex l N x i - gridIndex l N y i -
      (N : ℤ) * m i : ℤ) : ℝ)| < R / (l.toReal / N) + 1 := by
  let s : ℝ := l.toReal / N
  have hs : 0 < s := div_pos hl (Nat.cast_pos.mpr hN)
  obtain ⟨β, hβ, hb⟩ :=
    (Metric.infDist_lt_iff ⟨0, WeightAux.zero_mem_lattice l⟩).mp hxy
  let d := torusRep l x - torusRep l y
  have hd : x - y - d ∈ lattice l := by
    convert KPZ.sub_mem_lattice (WeightAux.torusRep_sub_mem l y)
      (WeightAux.torusRep_sub_mem l x) using 1
    dsimp [d]
    abel
  obtain ⟨m, hm⟩ := KPZ.sub_mem_lattice hβ hd
  refine ⟨m, fun i => ?_⟩
  have hei := congrArg (fun v : Plane => v i) hm
  change l.toReal * (m i : ℝ) = (β - (x - y - d)) i at hei
  rw [dist_eq_norm] at hb
  have hcoord := (PiLp.norm_apply_le (x - y - β) i).trans_lt hb
  rw [Real.norm_eq_abs] at hcoord
  have hdiff : |torusRep l x i - torusRep l y i - l.toReal * (m i : ℝ)| < R := by
    rw [hei]
    simp only [PiLp.sub_apply, d] at *
    convert hcoord using 2; ring
  let a := (torusRep l x i + l.toReal / 2) / s
  let b := (torusRep l y i + l.toReal / 2) / s
  have hscale : (N : ℝ) * s = l.toReal := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  have hab : |a - b - (N : ℝ) * m i| < R / s := by
    rw [lt_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul]
    convert hdiff using 2
    dsimp [a, b]
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne',
      mul_right_comm (N : ℝ) _ s, hscale]
    ring
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb₀ := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  change |((⌊a⌋ - ⌊b⌋ - (N : ℤ) * m i : ℤ) : ℝ)| < R / s + 1
  push_cast
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hab
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end KPZ
