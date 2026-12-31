module

public import SigmaModel.Statements.Point.Wave
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Screen.Interior.Geometry
public import Mathlib.Analysis.Complex.Exponential

/-! Collar geometry and factorial bounds for RangeWaveLayer, L7423–L7427. -/

public section

open scoped ENat
namespace SigmaModel.WaveLayer

open Bg.PathGeometry

/-- The distance to a nonempty finite set changes by at most the distance between sites. -/
theorem radius_le_add {t w : ℕ} {A : Finset (Site t w)} (hA : A.Nonempty)
    (x y : Site t w) : rangeRadius A x ≤ rangeRadius A y + siteDist x y := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' hA (siteDist y)
  simp only [rangeRadius, dite_eq_left hA, he]
  exact (Finset.inf'_le (siteDist x) ha).trans
    (by simpa [add_comm] using dist_triangle x y a)

/-- The radial layers obey the bond Lipschitz condition. -/
theorem radius_bond {t w : ℕ} {A I : Finset (Site t w)} (hA : A.Nonempty)
    (x y : I) (h : FormCalc.bondCount Subtype.val x y ≠ 0) :
    (rangeRadius A x.val : ℕ∞) ≤ (rangeRadius A y.val : ℕ∞) + 1 := by
  rw [← Nat.cast_one, ← Nat.cast_add, ENat.natCast_le_natCast]
  exact (radius_le_add hA _ _).trans
    (Nat.add_le_add_left (ScreenInterior.boxBond_dist h) _)

/-- The inner-boundary labels are all in layer `⌈b⌉₊`. -/
theorem radius_boundary {t w : ℕ} {A I : Finset (Site t w)} {b : ℝ}
    (hA : A.Nonempty) (h : RangeCollar A I b) (x : I)
    (hx : ∃ z ∉ I, siteDist x.val z = 1) : ⌈b⌉₊ ≤ rangeRadius A x.val := by
  rw [rangeRadius, dite_eq_left hA]
  apply Finset.le_inf'
  intro a ha
  exact Nat.ceil_le.mpr (by simpa only [dist_comm x.val a] using h.2 a ha x.val x.property hx)

/-- Radius zero on the source. -/
theorem radius_zero {t w : ℕ} {A : Finset (Site t w)} {x : Site t w}
    (hx : x ∈ A) : rangeRadius A x = 0 := by
  have hA : A.Nonempty := ⟨x, hx⟩
  rw [rangeRadius, dite_eq_left hA]
  exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (siteDist x) hx).trans
    (le_of_eq ((dist_zero_iff x x).mpr rfl)))

/-- The factorial estimate at L7427. -/
theorem factorial_collar {b s : ℝ} (hb : 1 ≤ b) (hs : |s| ≤ b / 4) :
    4 ^ ⌈b⌉₊ * |s| ^ (2 * ⌈b⌉₊) / (Nat.factorial (2 * ⌈b⌉₊) : ℝ) ≤
      (Real.exp 1 / 4) ^ (2 * ⌈b⌉₊) := by
  let j := ⌈b⌉₊
  have hj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hpow : (2 * |s|) ^ (2 * j) ≤ ((2 * (j : ℝ)) / 4) ^ (2*j) := by
    gcongr
    linarith
  change 4 ^ j * |s| ^ (2 * j) / _ ≤ _
  have he : 4 ^ j * |s| ^ (2 * j) = (2 * |s|) ^ (2 * j) := by
    rw [mul_pow, pow_mul (2 : ℝ)]
    norm_num
  rw [he]
  calc
    _ ≤ ((2 * (j : ℝ)) / 4) ^ (2*j) / (Nat.factorial (2*j) : ℝ) := by
      gcongr
    _ = ((2 * (j : ℝ)) ^ (2*j) / (Nat.factorial (2*j) : ℝ)) /
        4 ^ (2*j) := by rw [div_pow]; ring
    _ ≤ Real.exp (2 * (j : ℝ)) / 4 ^ (2*j) := by
      gcongr
      exact Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = _ := by
      change _ = (Real.exp 1 / 4) ^ (2 * j)
      rw [div_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf

end SigmaModel.WaveLayer

