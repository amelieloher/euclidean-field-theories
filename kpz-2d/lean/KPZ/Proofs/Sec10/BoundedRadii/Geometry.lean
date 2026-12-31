module

import KPZ.Proofs.Common.CellTests
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec05.ContactSquare.Separation
import KPZ.Proofs.Sec09a.ForecastOne.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval

/-! Lattice tests and the centered period cell for the bounded range of strong radii. -/

open MeasureTheory Set Metric
open scoped ENNReal

namespace KPZ.BoundedRadiiProof

private noncomputable def latticeBall (R : ℝ) : Finset (Fin 2 → ℤ) := by
  classical
  let m := ⌈R⌉
  exact ((Finset.Icc (-m) m ×ˢ Finset.Icc (-m) m).image
    (fun p : ℤ × ℤ => ![p.1, p.2])).filter (fun z => ‖latticePoint z‖ ≤ R)

private theorem mem_latticeBall {z : Fin 2 → ℤ} {R : ℝ} :
    z ∈ latticeBall R ↔ ‖latticePoint z‖ ≤ R := by
  classical
  rw [latticeBall, Finset.mem_filter]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  have h (i : Fin 2) : |z i| ≤ ⌈R⌉ := by
    have hi : |(z i : ℝ)| ≤ ‖latticePoint z‖ := PiLp.norm_apply_le (latticePoint z) i
    exact_mod_cast hi.trans (hz.trans (Int.le_ceil R))
  refine Finset.mem_image.2 ⟨(z 0, z 1), Finset.mem_product.2
    ⟨Finset.mem_Icc.2 (abs_le.1 (h 0)), Finset.mem_Icc.2 (abs_le.1 (h 1))⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

/-- Finite lattice tests for paths bounded by `D` at both sampling times. -/
public theorem exists_testList (D : ℝ) :
    ∃ B : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)),
      (∀ {l : ℝ≥0∞}, 4 * (D + 1) ≤ l.toReal →
        ∀ i ∈ B, ∀ i' ∈ B, i.1 ≠ i'.1 →
          1 ≤ torusNorm l (latticePoint i.1 - latticePoint i'.1)) ∧
      ∀ y z : Plane, ‖y‖ ≤ D → ‖z‖ ≤ D → ∃ i ∈ B,
        ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • y + z) - latticePoint i.1‖ ≤ 1 ∧
        ‖(2 : ℝ) • (z - y) - latticePoint i.2‖ ≤ 1 := by
  classical
  refine ⟨latticeBall (D + 1) ×ˢ latticeBall (4 * D + 1), ?_, ?_⟩
  · intro l hl i hi j hj hij
    have hshort := norm_sub_le (latticePoint i.1) (latticePoint j.1)
    have hi' := mem_latticeBall.mp (Finset.mem_product.mp hi).1
    have hj' := mem_latticeBall.mp (Finset.mem_product.mp hj).1
    rw [ContactSquare.torusNorm_eq_norm_of_short (by linarith only [hshort, hi', hj', hl]),
      ← torusNorm_top]
    exact ForecastOne.separated hij
  · intro y z hy hz
    let a := (4 : ℝ)⁻¹ • ((3 : ℝ) • y + z)
    let b := (2 : ℝ) • (z - y)
    let i := fun j : Fin 2 => round (a j)
    let j := fun k : Fin 2 => round (b k)
    have ha : ‖a‖ ≤ D := by
      have h := norm_add_le ((3 : ℝ) • y) z
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h
      rw [show ‖a‖ = (1 / 4 : ℝ) * ‖(3 : ℝ) • y + z‖ by
        dsimp only [a]; rw [norm_smul]; norm_num]
      linarith only [h, hy, hz]
    have hb : ‖b‖ ≤ 4 * D := by
      have h := norm_sub_le z y
      dsimp only [b]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [h, hy, hz]
    have hai := ForecastOne.round_norm a
    have hbj := ForecastOne.round_norm b
    refine ⟨(i, j), Finset.mem_product.2 ⟨mem_latticeBall.2 ?_, mem_latticeBall.2 ?_⟩,
      hai, hbj⟩
    · have h := norm_sub_le a (a - latticePoint i)
      rw [sub_sub_cancel] at h
      exact h.trans (add_le_add ha hai)
    · have h := norm_sub_le b (b - latticePoint j)
      rw [sub_sub_cancel] at h
      exact h.trans (add_le_add hb hbj)

public theorem ball_subset_cell {l : ℝ≥0∞} (hlt : l < ⊤) {r : ℝ}
    (hr : 2 * r < l.toReal) : ball (0 : Plane) r ⊆ cell l := by
  intro x hx i
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hx' := mem_ball_zero_iff.mp hx
  have h : 2 * |x i| < l.toReal := by linarith only [hi, hx', hr]
  simpa only [ENNReal.ofReal_toReal hlt.ne] using (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) h)).mpr h
end KPZ.BoundedRadiiProof
