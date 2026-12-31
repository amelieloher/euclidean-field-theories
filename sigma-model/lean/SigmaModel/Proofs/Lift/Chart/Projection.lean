module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Obs.Gaussian.Coordinates
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Obs.Window.Budget
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! Tangent compression and unit normal precision for `LiftChart` (L3868–L3875). -/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftChartBounds

open GaussianCoordinates

variable {X Y : Type} [Fintype X] {n : ℕ}

open Classical in
private theorem tangent_eq (D : LiftChart X Y n) (V : Config Y n) :
    D.tangent V = 1 - radialCols (V ∘ D.parent) * (radialCols (V ∘ D.parent))ᵀ := by
  ext i j
  simp only [LiftChart.tangent, Matrix.of_apply, radialCols, Matrix.sub_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Function.comp_apply]
  have hs : (∑ x : X, (if i.1 = x then (V (D.parent i.1) : Amb n) i.2 else 0) *
      (if j.1 = x then (V (D.parent j.1) : Amb n) j.2 else 0)) =
      if j.1 = i.1 then (V (D.parent i.1) : Amb n) i.2 *
        (V (D.parent j.1) : Amb n) j.2 else 0 := by
    rw [Finset.sum_eq_single i.1]
    · by_cases h : j.1 = i.1 <;> simp [h]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [hs]
  by_cases h : i.1 = j.1
  · simp [h, Bg.spinProj, EuclideanSpace.inner_single_right, PiLp.single_apply,
      Prod.ext_iff, mul_comm]
  · have hn : i ≠ j := fun he => h (congrArg Prod.fst he)
    simp [h, Ne.symm h, hn]

private theorem tangent_projection (D : LiftChart X Y n) (V : Config Y n) :
    (D.tangent V)ᵀ = D.tangent V ∧ D.tangent V * D.tangent V = D.tangent V := by
  classical
  let R := radialCols (V ∘ D.parent)
  have hR : Rᵀ * R = 1 := (orthogonalFrame (V ∘ D.parent)).col
  have h : D.tangent V = 1 - R * Rᵀ := tangent_eq D V
  rw [h]
  constructor
  · simp
  · have hp : (R * Rᵀ) * (R * Rᵀ) = R * Rᵀ := by
      rw [← Matrix.mul_assoc (R * Rᵀ) R Rᵀ, Matrix.mul_assoc R Rᵀ R, hR, Matrix.mul_one]
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hp, sub_self,
      sub_zero]

private theorem coord_quad (A : Matrix X X ℝ) (v : LiftChart.Coord X n → ℝ) :
    v ⬝ᵥ (Matrix.of (spinCovCoords n A) *ᵥ v) =
      ∑ j : Fin n, (fun x => v (x, j)) ⬝ᵥ (A *ᵥ fun x => v (x, j)) := by
  classical
  have h (i : LiftChart.Coord X n) :
      (Matrix.of (spinCovCoords n A) *ᵥ v) i = (A *ᵥ fun x => v (x, i.2)) i.1 := by
    change (∑ j : X × Fin n, (if i.2 = j.2 then A i.1 j.1 else 0) * v j) =
      ∑ x : X, A i.1 x * v (x, i.2)
    rw [Fintype.sum_prod_type]
    simp
  simp only [dotProduct, h, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private theorem coord_spectral (A : Matrix X X ℝ) {c C : ℝ}
    (hA : Bg.MatrixInSpectralInterval c C A) :
    Bg.MatrixInSpectralInterval c C (Matrix.of (spinCovCoords n A)) := by
  classical
  have ht : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have h := congrFun (congrFun ht i.1) j.1
    simp only [Matrix.transpose_apply] at h
    change (if j.2 = i.2 then A j.1 i.1 else 0) = if i.2 = j.2 then A i.1 j.1 else 0
    by_cases hij : i.2 = j.2 <;> simp [h, hij, eq_comm (a := j.2)]
  · intro v
    have hs : (∑ i : LiftChart.Coord X n, v i ^ 2) = ∑ j : Fin n, ∑ x : X, v (x, j) ^ 2 := by
      rw [Fintype.sum_prod_type_right]
    change _ ≤ v ⬝ᵥ (_ *ᵥ v) ∧ v ⬝ᵥ (_ *ᵥ v) ≤ _
    rw [coord_quad, hs, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j _ => (hA.2 (fun x => v (x, j))).1,
      Finset.sum_le_sum fun j _ => (hA.2 (fun x => v (x, j))).2⟩

private theorem compression_spectral {I : Type} [Fintype I] [DecidableEq I]
    (P M : Matrix I I ℝ)
    (ht : Pᵀ = P) (hp : P * P = P) {c C : ℝ}
    (hM : Bg.MatrixInSpectralInterval c C M) (hc : c ≤ 1) (hC : 1 ≤ C) :
    Bg.MatrixInSpectralInterval c C (P * M * P + (1 - P)) := by
  let N : Matrix I I ℝ := 1 - P
  have hn : Nᵀ = N := by simp [N, ht]
  have hn' : N * N = N := by
    dsimp [N]
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hp,
      sub_self, sub_zero]
  have hmn : Mᵀ = M := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1
  change Bg.MatrixInSpectralInterval c C (P * M * P + N)
  constructor
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_mul, ht, hmn, hn, Matrix.mul_assoc]
  · intro v
    let p := P *ᵥ v
    let w := N *ᵥ v
    have hd (u : I → ℝ) : u ⬝ᵥ u = ∑ i, u i ^ 2 := by simp only [dotProduct, pow_two]
    have hpp : v ⬝ᵥ p = p ⬝ᵥ p := by
      symm
      calc
        p ⬝ᵥ p = v ⬝ᵥ (Pᵀ *ᵥ p) := (Matrix.dotProduct_transpose_mulVec P v p).symm
        _ = v ⬝ᵥ p := by rw [ht, show p = P *ᵥ v from rfl, Matrix.mulVec_mulVec, hp]
    have hww : v ⬝ᵥ w = w ⬝ᵥ w := by
      symm
      calc
        w ⬝ᵥ w = v ⬝ᵥ (Nᵀ *ᵥ w) := (Matrix.dotProduct_transpose_mulVec N v w).symm
        _ = v ⬝ᵥ w := by rw [hn, show w = N *ᵥ v from rfl, Matrix.mulVec_mulVec, hn']
    have hv : p + w = v := by
      rw [← Matrix.add_mulVec]
      simp [N]
    have hv2 : (∑ i, v i ^ 2) = (∑ i, p i ^ 2) + ∑ i, w i ^ 2 := by
      rw [← hd v, ← hd p, ← hd w, ← hpp, ← hww, ← dotProduct_add, hv]
    have hquad : v ⬝ᵥ ((P * M * P + N) *ᵥ v) = p ⬝ᵥ (M *ᵥ p) + ∑ i, w i ^ 2 := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change v ⬝ᵥ (P *ᵥ (M *ᵥ p)) + v ⬝ᵥ w = _
      rw [hww, hd]
      apply congrArg (· + ∑ i, w i ^ 2)
      calc
        _ = v ⬝ᵥ (Pᵀ *ᵥ (M *ᵥ p)) := by rw [ht]
        _ = _ := (Matrix.dotProduct_transpose_mulVec P v _).trans (dotProduct_comm _ _)
    change _ ≤ v ⬝ᵥ (_ *ᵥ v) ∧ v ⬝ᵥ (_ *ᵥ v) ≤ _
    rw [hv2, hquad]
    have hw : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    obtain ⟨hl, hu⟩ := hM.2 p
    change c * (∑ i, p i ^ 2) ≤ p ⬝ᵥ (M *ᵥ p) at hl
    change p ⬝ᵥ (M *ᵥ p) ≤ C * (∑ i, p i ^ 2) at hu
    rw [mul_add, mul_add]
    exact ⟨add_le_add hl (mul_le_of_le_one_left hw hc),
      add_le_add hu (le_mul_of_one_le_left hw hC)⟩

private theorem precision_formula [Fintype Y] [DecidableEq (LiftChart.Coord X n)]
    (D : LiftChart X Y n) (V : Config Y n) :
    D.precision V = D.tangent V *
      Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg)) * D.tangent V +
      (1 - D.tangent V) := by
  ext i j
  simp only [LiftChart.precision, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

theorem precision_spectral [Fintype Y] (D : LiftChart X Y n) (V : Config Y n) {c C : ℝ}
    (h : Bg.MatrixInSpectralInterval c C (D.kinetic + D.avgᵀ * D.avg))
    (hc : c ≤ 1) (hC : 1 ≤ C) :
    Bg.MatrixInSpectralInterval c C (D.precision V) := by
  classical
  obtain ⟨ht, hp⟩ := tangent_projection D V
  rw [precision_formula D V]
  exact compression_spectral (D.tangent V) _ ht hp (coord_spectral _ h) hc hC

private theorem coord_row_budget (d : X → X → ℝ) (a B : ℝ) (A : Matrix X X ℝ)
    (hA : ObsWindow.RowBudget d a A B) :
    ObsWindow.RowBudget (fun i j : LiftChart.Coord X n => d i.1 j.1) a
      (Matrix.of (spinCovCoords n A)) B := by
  classical
  intro i
  change (∑ j : X × Fin n, Real.exp (a * d i.1 j.1) *
    |if i.2 = j.2 then A i.1 j.1 else 0|) ≤ _
  rw [Fintype.sum_prod_type]
  simpa only [apply_ite abs, abs_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using hA i.1

private theorem site_row_budget (d : X → X → ℝ) (a : ℝ) (P : Matrix (X × Fin n) (X × Fin n) ℝ)
    (hd : ∀ x, d x x = 0) (hz : ∀ i j, i.1 ≠ j.1 → P i j = 0)
    (hP : ∀ i j, |P i j| ≤ 1) :
    ObsWindow.RowBudget (fun i j => d i.1 j.1) a P n := by
  classical
  intro i
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · simp only [hd, mul_zero, Real.exp_zero, one_mul]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hP i (i.1, j)
      _ = n := by simp
  · intro x _ hx
    exact Finset.sum_eq_zero fun j _ => by simp [hz i (x, j) hx.symm]
  · simp

theorem precision_weighted [AddCommGroup X] (T : Periods X) (D : LiftChart X Y n)
    [Fintype Y] (V : Config Y n) {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (h : KernelLe T.dist a (D.kinetic + D.avgᵀ * D.avg) B B) :
    KernelLe (fun i j : LiftChart.Coord X n => T.dist i.1 j.1) a (D.precision V)
      ((n : ℝ) * B * n + (1 + n)) ((n : ℝ) * B * n + (1 + n)) := by
  classical
  let P := D.tangent V
  let A := D.kinetic + D.avgᵀ * D.avg
  let d (i j : LiftChart.Coord X n) := T.dist i.1 j.1
  have hd (x : X) : T.dist x x = 0 :=
    le_antisymm ((ObsEnergy.dist_le T (z := 0) (by simp)).trans (by simp [euclNorm]))
      (ObsEnergy.dist_nonneg T x x)
  have hA : ObsWindow.MatrixBudget T.dist a A B := by
    constructor
    · intro i
      simpa only [tsum_fintype, Real.norm_eq_abs] using (h.1 i).2
    · intro i
      simpa only [tsum_fintype, Real.norm_eq_abs, Matrix.transpose_apply,
        ObsEnergy.dist_symm T i] using (h.2 i).2
  let M : Matrix (LiftChart.Coord X n) (LiftChart.Coord X n) ℝ := Matrix.of (spinCovCoords n A)
  have hM : ObsWindow.MatrixBudget d a M B := by
    refine ⟨coord_row_budget _ _ _ _ hA.1, ?_⟩
    have ht : Mᵀ = Matrix.of (spinCovCoords n Aᵀ) := by
      ext i j
      change (if j.2 = i.2 then A j.1 i.1 else 0) = if i.2 = j.2 then A j.1 i.1 else 0
      simp only [eq_comm (a := j.2)]
    rw [ht]
    exact coord_row_budget _ _ _ _ hA.2
  have hrow : ObsWindow.RowBudget d a P n := by
    refine site_row_budget _ _ _ hd (fun i j hij => by simp [P, LiftChart.tangent, hij]) ?_
    intro i j
    by_cases hij : i.1 = j.1
    · simp only [P, LiftChart.tangent, Matrix.of_apply, hij, ite_true]
      let e := V (D.parent j.1)
      let u : Amb n := EuclideanSpace.single j.2 1
      have hn := Bg.ZonalWeighted.norm_sq_proj e u
      have hnorm : ‖Bg.spinProj (e : Amb n) u‖ ≤ ‖u‖ := by
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        linarith [sq_nonneg (Bg.ZonalWeighted.height e u)]
      have hi := PiLp.norm_apply_le (Bg.spinProj (e : Amb n) u) i.2
      have hu : ‖u‖ = 1 := by simp [u]
      exact hi.trans (hnorm.trans_eq hu)
    · simp [P, LiftChart.tangent, hij]
  have hP : ObsWindow.MatrixBudget d a P n :=
    ⟨hrow, (tangent_projection D V).1.symm ▸ hrow⟩
  have htri (i j k : LiftChart.Coord X n) : d i k ≤ d i j + d j k :=
    ObsEnergy.dist_triangle T i.1 j.1 k.1
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hProd := (hP.mul hM ha hn hB htri).mul hP ha (mul_nonneg hn hB) hn htri
  have hId := ObsWindow.matrix_one_budget d a (fun i => hd i.1)
  have hN : ObsWindow.MatrixBudget d a (1 - P) (1 + n) := by
    simpa [sub_eq_add_neg] using hId.add (hP.smul (-1))
  have hh := hProd.add hN
  rw [precision_formula D V]
  constructor
  · intro i
    exact ⟨Summable.of_finite, by simpa only [tsum_fintype, Real.norm_eq_abs] using hh.1 i⟩
  · intro i
    exact ⟨Summable.of_finite, by
      simpa only [tsum_fintype, Real.norm_eq_abs, Matrix.transpose_apply, d,
        ObsEnergy.dist_symm T i.1] using hh.2 i⟩

end SigmaModel.LiftChartBounds
