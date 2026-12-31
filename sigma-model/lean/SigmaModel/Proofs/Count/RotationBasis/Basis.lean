module

public import SigmaModel.Statements.Count.Rotation
public import SigmaModel.Proofs.Bg.Lattice.Sums.LatticeShortest
public import SigmaModel.Proofs.Reflection.Periods.Gibbs

/-! # CountRotationBasis (L7110)

The comparison matrix has orthogonal columns of lengths 5k and 840mk.
A unimodular shear yields the shifted plus period; a quarter turn yields
the rectangular minus period.
-/

public section

open scoped Matrix

namespace SigmaModel

namespace CountRotationBasis

private theorem radius_eq (x : Lattice) : Bg.latticeRadius x = euclNorm x := by
  simp [Bg.latticeRadius, euclNorm, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private theorem comparison_lengths (k m : ℕ) :
    Bg.latticeRadius (countComparisonMatrix k m *ᵥ Bg.latticeStep 0) = 5 * k ∧
    Bg.latticeRadius (countComparisonMatrix k m *ᵥ Bg.latticeStep 1) = 840 * m * k := by
  constructor
  · rw [radius_eq]
    unfold euclNorm
    simp [countComparisonMatrix, Bg.latticeStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← Real.sqrt_sq (show 0 ≤ (5 : ℝ) * k by positivity)]
    congr 1
    ring
  · rw [radius_eq]
    unfold euclNorm
    simp [countComparisonMatrix, Bg.latticeStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← Real.sqrt_sq (show 0 ≤ (840 : ℝ) * m * k by positivity)]
    congr 1
    ring

private theorem comparison_long (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    (Periods.ofSubgroup (Bg.periodLattice (countComparisonMatrix k m))).Long (5 * k) := by
  obtain ⟨σ, _, hmin, _, _, hortho, _⟩ :=
    Bg.LatticeShortest.proof _ (countComparisonMatrix_det k m hk hm)
  have hs : σ = 5 * (k : ℝ) := by
    rw [hortho (by simp [countComparisonMatrix, Fin.sum_univ_two]; ring)]
    rw [(comparison_lengths k m).1, (comparison_lengths k m).2]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hk' : (0 : ℝ) ≤ k := by positivity
    exact min_eq_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hm') hk'])
  intro z hz hp
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff z).mp hp
  change countComparisonMatrix k m *ᵥ y = z at hy
  have hy0 : y ≠ 0 := by
    intro h
    apply hz
    rw [← hy, h, Matrix.mulVec_zero]
  rw [← radius_eq, ← hy, ← hs]
  exact hmin y hy0

private theorem plus_shear (h k m : ℕ) :
    ((CountGridKind.plus.grid (fun _ => 0) h 0).mat * countComparisonMatrix k m) *
      !![1, 49 * (m : ℤ); 0, 1] = countShiftMatrix (k * h) m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CountGridKind.grid, inclinedGrid, StepGrid.mat, countComparisonMatrix,
      countShiftMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem plus_partition (n : ℕ) (β : ℝ) (h k m : ℕ)
    (hh : 0 < h) (hk : 0 < k) (hm : 0 < m) :
    countInclinedPartition .plus n β h (countComparisonMatrix k m) hh
      (countComparisonMatrix_det k m hk hm) =
      countShiftPartition n β (k * h) m (Nat.mul_pos hk hh) hm := by
  let E := (CountGridKind.plus.grid (fun _ => 0) h 0).mat * countComparisonMatrix k m
  have hE : E.det ≠ 0 := by
    rw [show E = _ * _ from rfl, Matrix.det_mul]
    exact mul_ne_zero (countGridMat_det_ne_zero .plus _ hh)
      (countComparisonMatrix_det k m hk hm)
  let _ := countPeriodFinite E hE
  let _ := countPeriodFinite _ (countShiftMatrix_det (k * h) m (Nat.mul_pos hk hh) hm)
  unfold countInclinedPartition countShiftPartition
  apply quotientPartition_eq
  rw [← plus_shear h k m]
  exact (periodLattice_mul E !![1, 49 * (m : ℤ); 0, 1] (by simp [Matrix.det_fin_two])).symm

private theorem minus_matrix (h k m : ℕ) :
    (CountGridKind.minus.grid (fun _ => 0) h 0).mat * countComparisonMatrix k m =
      !![0, 4200 * (m : ℤ) * (k * h : ℕ); -25 * (k * h : ℕ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CountGridKind.grid, reflectedInclinedGrid, StepGrid.swapGrid, inclinedGrid,
      StepGrid.mat, countComparisonMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def turnEquiv : Bg.Lattice ≃+ Bg.Lattice where
  toFun := quarterTurn
  invFun x := ![x 1, -x 0]
  left_inv x := by funext i; fin_cases i <;> simp [quarterTurn]
  right_inv x := by funext i; fin_cases i <;> simp [quarterTurn]
  map_add' x y := by funext i; fin_cases i <;> simp [quarterTurn, add_comm]

private theorem turn_steps (i : Fin 2) :
    turnEquiv (Bg.latticeStep i) = Bg.latticeStep (Equiv.swap 0 1 i) ∨
      turnEquiv (Bg.latticeStep i) = -Bg.latticeStep (Equiv.swap 0 1 i) := by
  fin_cases i
  · left
    funext j
    fin_cases j <;> simp [turnEquiv, quarterTurn, Bg.latticeStep]
  · right
    funext j
    fin_cases j <;> simp [turnEquiv, quarterTurn, Bg.latticeStep]

private theorem turn_mulVec (b m : ℕ) (z : Lattice) :
    turnEquiv (!![0, 4200 * (m : ℤ) * b; -25 * (b : ℤ), 0] *ᵥ z) =
      !![((25 * b : ℕ) : ℤ), 0; 0, ((4200 * m * b : ℕ) : ℤ)] *ᵥ z := by
  funext i
  fin_cases i <;>
    simp [turnEquiv, quarterTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem minus_periods (h k m : ℕ) :
    (Bg.periodLattice
      ((CountGridKind.minus.grid (fun _ => 0) h 0).mat * countComparisonMatrix k m)).map
        turnEquiv.toAddMonoidHom = (Bg.reduceSite (25 * (k * h)) (4200 * m * (k * h))).ker := by
  rw [minus_matrix, ← periodLattice_diagonal]
  ext x
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, (turn_mulVec (k * h) m z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, turn_mulVec (k * h) m z⟩

private theorem minus_partition (n : ℕ) (hn : 3 ≤ n) (β : ℝ) (h k m : ℕ)
    (hh : 0 < h) (hk : 0 < k) (hm : 0 < m)
    [NeZero (25 * (k * h))] [NeZero (4200 * m * (k * h))] :
    countInclinedPartition .minus n β h (countComparisonMatrix k m) hh
      (countComparisonMatrix_det k m hk hm) =
      partitionFn β (25 * (k * h)) (4200 * m * (k * h)) n := by
  let E := (CountGridKind.minus.grid (fun _ => 0) h 0).mat * countComparisonMatrix k m
  have hE : E.det ≠ 0 := by
    rw [show E = _ * _ from rfl, Matrix.det_mul]
    exact mul_ne_zero (countGridMat_det_ne_zero .minus _ hh)
      (countComparisonMatrix_det k m hk hm)
  let _ := countPeriodFinite E hE
  let Γ := Bg.periodLattice E
  have hmap := minus_periods h k m
  let _ : Finite (Bg.Lattice ⧸ Γ.map turnEquiv.toAddMonoidHom) := by
    change Finite (Bg.Lattice ⧸ (Bg.periodLattice E).map turnEquiv.toAddMonoidHom)
    rw [show E = _ from rfl, hmap]
    infer_instance
  have hsym := (PeriodSquareSymmetry.proof n (by omega) β Γ turnEquiv
    (Equiv.swap 0 1) turn_steps).1
  unfold countInclinedPartition
  change quotientPartition Γ n β = _
  exact hsym.symm.trans ((quotientPartition_eq hmap n β).trans
    (quotientPeriod_rectangle n _ _ β).1)

end CountRotationBasis

open CountRotationBasis in
theorem CountRotationBasis.proof : CountRotationBasis.Stmt := by
  intro n hn β h k m hh hk hm
  dsimp only
  refine ⟨comparison_long k m hk hm, ?_⟩
  let _ : NeZero (25 * (k * h)) := ⟨by positivity⟩
  let _ : NeZero (4200 * m * (k * h)) := ⟨by positivity⟩
  unfold countShiftLogDiff
  rw [plus_partition n β h k m hh hk hm, minus_partition n hn β h k m hh hk hm]

end SigmaModel
