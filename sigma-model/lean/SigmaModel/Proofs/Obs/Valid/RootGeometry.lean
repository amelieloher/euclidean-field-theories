module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Kernel
public import SigmaModel.Proofs.Exp.SquareSymmetry.Polynomial
public import SigmaModel.Statements.Obs.Density
import Mathlib.Tactic.Linarith

/-! Plane root symmetries and the conversion of the exponential bound, L946 and L1032. -/

public section

namespace SigmaModel.ObsValid

open ExpSquareSymmetry StepSymmetry LocSiteSums

/-- The plane site representation and the lattice representation are equivalent. -/
@[expose] def planeEquiv : Site 0 0 ≃ Lattice where
  toFun := toLattice
  invFun := toPlane
  left_inv := toPlane_toLattice'
  right_inv := toLattice_toPlane

private theorem root_code {ε : EdgeCoef} (ht : ε.IsTurnInvariant) (hs : ε.swap = ε)
    (g : Code) (e f : EdgeOf Lattice) :
    edgeKer ε (symEdge g e) (symEdge g f) = sign g e * sign g f * edgeKer ε e f := by
  apply all_codes (P := fun g => ∀ e f,
    edgeKer ε (symEdge g e) (symEdge g f) = sign g e * sign g f * edgeKer ε e f) _ _ _ g e f
  · rintro ⟨x,i⟩ ⟨y,j⟩
    fin_cases i <;> fin_cases j <;> simp [identityCode, symEdge, sqBond, sqMap,
      sign, reversed, direction, toLattice_toPlane]
  · intro h hh x y
    rw [← symEdge_comp, ← symEdge_comp, ← sign_comp, ← sign_comp]
    have hq := ht (symEdge h x) (symEdge h y)
    rw [← quarter_bond, ← quarter_bond, ← quarter_sign, ← quarter_sign] at hq
    rw [hq, hh]
    ring
  · intro x y
    rw [swap_bond, swap_bond, swap_sign, swap_sign, one_mul, one_mul]
    simpa [EdgeMove.sign, swapEdges, swapEdgeEquiv] using swap_root hs x y

private theorem plane_sign (g : Code) (e : Bond 0) :
    sqSign g e = sign g (toLattice e.1, e.2) := by
  obtain ⟨a,b,c⟩ := g
  obtain ⟨⟨x,y⟩,i⟩ := e
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [sqSign, sqBond, sqMap, Bond.tip, step, sign, reversed, direction]

/-- The signed square symmetry of coefficients written on plane bonds. -/
theorem plane_square {ε : EdgeCoef} (ht : ε.IsTurnInvariant) (hs : ε.swap = ε)
    (g : Code) (e f : Bond 0) :
    ε (toLattice ((sqBond g f).1 - (sqBond g e).1)) (sqBond g e).2 (sqBond g f).2 =
      sqSign g e * sqSign g f * ε (toLattice (f.1 - e.1)) e.2 f.2 := by
  rw [plane_sign, plane_sign, toLattice_sub', toLattice_sub']
  simpa only [edgeKer, symEdge, toPlane_toLattice'] using
    root_code ht hs g (toLattice e.1, e.2) (toLattice f.1, f.2)

/-- The graph norm is at most √2 times the Euclidean norm. -/
theorem graph_le_sqrt_two (z : Lattice) :
    (stepNorm z : ℝ) ≤ Real.sqrt 2 * euclNorm z := by
  have h : (stepNorm z : ℝ) = |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
    simp [stepNorm, Nat.cast_natAbs, Int.cast_abs]
  rw [h, euclNorm]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (|(z 0 : ℝ)| - |(z 1 : ℝ)|), sq_abs (z 0 : ℝ), sq_abs (z 1 : ℝ)]

/-- A root's plane coefficient rows at rate 2/R, using the graph distance. -/
theorem plane_row_bound {ε : EdgeCoef} {κ : Lattice → ℝ} {c₀ c B R : ℝ}
    (hr : ε.IsRoot κ c₀ c B) (hR : 0 < R) (h : 2 * Real.sqrt 2 ≤ c * R)
    (μ : Fin 2) (S : Finset (Site 0 0)) :
    ∑ y ∈ S, ∑ ν, |ε (toLattice y) μ ν| * Real.exp (2 / R * siteDist y 0) ≤ B := by
  classical
  have hd (y : Site 0 0) : (siteDist y 0 : ℝ) = stepNorm (toLattice y) := by
    simp [siteDist, stepNorm, toLattice, coordInt]
  have he (y : Site 0 0) : 2 / R * siteDist y 0 ≤ c * euclNorm (toLattice y) := by
    rw [hd]
    have h' := graph_le_sqrt_two (toLattice y)
    have h'' : 2 / R * Real.sqrt 2 ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      exact h
    calc
      _ ≤ 2 / R * (Real.sqrt 2 * euclNorm (toLattice y)) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
      _ = (2 / R * Real.sqrt 2) * euclNorm (toLattice y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h'' (ObsTorus.euclNorm_nonneg _)
  refine le_trans ?_ (hr.bound (S.image toLattice))
  have hinj : Function.Injective toLattice := planeEquiv.injective
  rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [Pi.zero_apply, sub_zero]
  calc
    _ ≤ ∑ ν, |ε (toLattice y) μ ν| * Real.exp (c * euclNorm (toLattice y)) :=
      Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (he y))
        (abs_nonneg _)
    _ = (∑ ν, |ε (toLattice y) μ ν|) * Real.exp (c * euclNorm (toLattice y)) := by
      rw [Finset.sum_mul]
    _ ≤ _ := by
      rw [mul_comm (Real.exp _) _]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun ν _ => Finset.sum_nonneg fun j _ => abs_nonneg
        (ε (toLattice y) ν j)) (Finset.mem_univ μ)) (Real.exp_nonneg _)

end SigmaModel.ObsValid
