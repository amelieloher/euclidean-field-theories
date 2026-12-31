module

public import SigmaModel.Statements.Obs.Density

/-!
# MaskBounds (paper, L1034–L1039)

The midpoint shift costs one lattice unit in the weighted row estimate, and a spin chord
has length at most two.
-/

public section

namespace SigmaModel
namespace MaskBounds

private theorem midpoint_le (e : Bond 0) (y : Site 0 0) (ν : Fin 2) :
    bondDist e (e.1 + y, ν) ≤ (siteDist y 0 : ℝ) + 1 := by
  obtain ⟨⟨x₁, x₂⟩, μ⟩ := e
  obtain ⟨y₁, y₂⟩ := y
  have coord (a b : ZMod 0) : coordInt a - coordInt (a + b) = -coordInt b := by
    change (a : ℤ) - ((a : ℤ) + (b : ℤ)) = -(b : ℤ)
    ring
  have dist (c : ZMod 0) : ((c.valMinAbs.natAbs : ℕ) : ℝ) = |(coordInt c : ℝ)| := by
    change ((Int.natAbs (coordInt c) : ℕ) : ℝ) = |(coordInt c : ℝ)|
    simp
  simp only [bondDist, siteDist, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    sub_zero, Nat.cast_add, coord, Int.cast_neg, dist]
  have half (a : ℝ) : |(-a) + 1 / 2| ≤ |a| + 1 / 2 := by
    simpa using abs_add_le (-a) (1 / 2 : ℝ)
  have negHalf (a : ℝ) : |(-a) + -(1 / 2)| ≤ |a| + 1 / 2 := by
    simpa using abs_add_le (-a) (-(1 / 2) : ℝ)
  fin_cases μ <;> fin_cases ν <;> norm_num <;>
    linarith [half (coordInt y₁), half (coordInt y₂), negHalf (coordInt y₁),
      negHalf (coordInt y₂)]

private theorem chord_le {n : ℕ} (q : Config (Site 0 0) n) (e : Bond 0) :
    ‖bondDiff q e‖ ≤ 2 := by
  unfold bondDiff
  calc
    _ ≤ ‖(q e.tip : Amb n)‖ + ‖(q e.1 : Amb n)‖ := norm_sub_le _ _
    _ = 2 := by norm_num

private theorem row_term_le {n i : ℕ} (S : StepGeometry) {u : ℝ}
    (hr : 0 < S.rStar) (hu : 0 < u) (q : Config (Site 0 0) n) (e : Bond 0)
    (hmask : ∀ f, ‖bondDiff q f‖ ≤ u * Real.exp (bondDist e f / S.rStar))
    (y : Site 0 0) (ν : Fin 2) :
    ‖S.edge i y e.2 ν • bondDiff q (e.1 + y, ν)‖ ≤
      (|S.edge i y e.2 ν| * Real.exp (2 / S.rStar * siteDist y 0)) *
        (Real.exp S.rStar⁻¹ * u) := by
  have hd : bondDist e (e.1 + y, ν) / S.rStar ≤
      2 / S.rStar * siteDist y 0 + S.rStar⁻¹ := by
    rw [inv_eq_one_div, div_mul_eq_mul_div, ← add_div]
    refine (div_le_div_of_nonneg_right (midpoint_le e y ν) hr.le).trans ?_
    have hy : (0 : ℝ) ≤ siteDist y 0 := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |S.edge i y e.2 ν| *
        (u * Real.exp (2 / S.rStar * siteDist y 0 + S.rStar⁻¹)) :=
      mul_le_mul_of_nonneg_left
        ((hmask (e.1 + y, ν)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) hu.le))
        (abs_nonneg _)
    _ = _ := by rw [Real.exp_add]; ring

private theorem apply_le {n i : ℕ} (S : StepGeometry) {C u : ℝ}
    (hr : 0 < S.rStar) (hu : 0 < u) (q : Config (Site 0 0) n) (e : Bond 0)
    (hrow : ∀ Y : Finset (Site 0 0),
      ∑ y ∈ Y, ∑ ν, |S.edge i y e.2 ν| * Real.exp (2 / S.rStar * siteDist y 0) ≤ C)
    (hmask : ∀ f, ‖bondDiff q f‖ ≤ u * Real.exp (bondDist e f / S.rStar)) :
    ‖S.apply i (bondDiff q) e‖ ≤ C * Real.exp S.rStar⁻¹ * u := by
  let a (y : Site 0 0) := ∑ ν, |S.edge i y e.2 ν| * Real.exp (2 / S.rStar * siteDist y 0)
  let g (y : Site 0 0) := ∑ ν, S.edge i y e.2 ν • bondDiff q (e.1 + y, ν)
  let B := Real.exp S.rStar⁻¹ * u
  have ha : Summable a :=
    summable_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) hrow
  have hle (y : Site 0 0) : ‖g y‖ ≤ a y * B := by
    refine (norm_sum_le _ _).trans ?_
    simp only [a, Finset.sum_mul]
    exact Finset.sum_le_sum fun ν _ => row_term_le S hr hu q e hmask y ν
  have hg : Summable (fun y => ‖g y‖) :=
    (ha.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc
    ‖S.apply i (bondDiff q) e‖ ≤ ∑' y, ‖g y‖ := norm_tsum_le_tsum_norm hg
    _ ≤ ∑' y, a y * B := hg.tsum_le_tsum hle (ha.mul_right B)
    _ = (∑' y, a y) * B := tsum_mul_right
    _ ≤ C * B := mul_le_mul_of_nonneg_right (ha.tsum_le_of_sum_le hrow)
      (mul_nonneg (Real.exp_pos _).le hu.le)
    _ = C * Real.exp S.rStar⁻¹ * u := (mul_assoc _ _ _).symm

end MaskBounds

open MaskBounds in
theorem MaskBounds.proof : MaskBounds.Stmt := by
  intro n i S C u q e hr hu hrow
  refine ⟨apply_le S hr hu q e (hrow e.2), fun f hf => (chord_le q f).trans ?_⟩
  have hlog : Real.log (2 / u) ≤ bondDist e f / S.rStar :=
    (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hf)
  calc
    2 = u * Real.exp (Real.log (2 / u)) := by
      rw [Real.exp_log (by positivity), mul_comm, div_mul_cancel₀ _ hu.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) hu.le

end SigmaModel
