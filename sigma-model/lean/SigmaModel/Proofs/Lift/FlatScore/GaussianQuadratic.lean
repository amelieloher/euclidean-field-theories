module

public import SigmaModel.Statements.Lift.Chart

/-!
# Gaussian subtraction on the tangent product

For `LiftFlatScore` (L3870–L3878 and L3896–L3898), the chart precision and drift
give exactly the kinetic quadratic, the squared block average and the linear
term about the parents.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def flat (u : X → Amb n) : LiftChart.Coord X n → ℝ := fun i => u i.1 i.2

theorem proj_apply_of_tangent (e : Sph n) (v : Amb n) (hv : inner ℝ (e : Amb n) v = 0) :
    Bg.spinProj e v = v := by simp [Bg.spinProj, hv]

omit [Fintype X] [Fintype Y] in
private theorem tangent_symm (D : LiftChart X Y n) (V : Config Y n) :
    (D.tangent V)ᵀ = D.tangent V := by
  classical
  ext i j
  by_cases h : i.1 = j.1
  · simp [Matrix.transpose_apply, LiftChart.tangent, h, Bg.spinProj,
      EuclideanSpace.inner_single_right, mul_comm, eq_comm]
  · simp [Matrix.transpose_apply, LiftChart.tangent, h, Ne.symm h]

omit [Fintype Y] in
private theorem tangent_mulVec (D : LiftChart X Y n) (V : Config Y n) (u : X → Amb n) :
    D.tangent V *ᵥ flat u = flat (fun x => Bg.spinProj (V (D.parent x)) (u x)) := by
  classical
  ext i
  have hu : u i.1 = ∑ j : Fin n, u i.1 j • EuclideanSpace.single j 1 := by
    ext j
    simp [Pi.single_apply]
  have hproj (e : Sph n) :
      Bg.spinProj e (u i.1) = ∑ j : Fin n, u i.1 j • Bg.spinProj e (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hu]
    simp only [Bg.spinProj, inner_sum, real_inner_smul_right, Finset.sum_smul,
      smul_sub, Finset.sum_sub_distrib, smul_smul]
  change (∑ j, (D.tangent V) i j * u j.1 j.2) = _
  rw [Fintype.sum_prod_type, flat, hproj]
  simp [LiftChart.tangent, Finset.sum_apply, mul_comm]

private theorem spinCovCoords_form (A : Matrix X X ℝ) (u v : X → Amb n) :
    flat u ⬝ᵥ (Matrix.of (spinCovCoords n A) *ᵥ flat v) =
      ∑ x, ∑ y, A x y * inner ℝ (u x) (v y) := by
  classical
  have h (i : LiftChart.Coord X n) : (Matrix.of (spinCovCoords n A) *ᵥ flat v) i =
      ∑ y, A i.1 y * v y i.2 := by
    unfold Matrix.mulVec dotProduct spinCovCoords
    rw [Fintype.sum_prod_type]
    simp [flat]
  simp only [dotProduct, h, flat, Fintype.sum_prod_type, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem avg_form (Q : Matrix Y X ℝ) (u : X → Amb n) :
    (∑ x, ∑ y, (Qᵀ * Q) x y * inner ℝ (u x) (u y)) =
      ∑ j, ‖∑ x, Q j x • u x‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_right,
    real_inner_smul_left]
  have he (x : X) :
      (∑ y : X, ∑ j : Y, Q j x * Q j y * inner ℝ (u x) (u y)) =
        ∑ j : Y, ∑ y : X, Q j x * Q j y * inner ℝ (u x) (u y) := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => by rw [real_inner_comm (u x) (u y), mul_assoc]

theorem gaussian_tangent_quadratic (D : LiftChart X Y n) (V : Config Y n) (u : X → Amb n)
    (hu : ∀ x, inner ℝ (V (D.parent x) : Amb n) (u x) = 0) :
    spinChartQuadratic (D.precision V) (-D.drift V) (flat u) =
      (∑ x, ∑ y, D.kinetic x y * inner ℝ (u x) (u y)) / 2 +
      (∑ j, ‖∑ x, D.avg j x • u x‖ ^ 2) / 2 +
      (spinNoise D.strength)⁻¹ *
        ∑ x, ∑ y, D.kinetic x y * inner ℝ (u x) (V (D.parent y)) := by
  classical
  let P := D.tangent V
  let M := Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg))
  let K := Matrix.of (spinCovCoords n D.kinetic)
  let v := fun x => (V (D.parent x) : Amb n)
  let z := flat u
  have hP : P *ᵥ z = z := by
    rw [tangent_mulVec]
    simp [z, proj_apply_of_tangent _ _ (hu _)]
  have hP' (w : LiftChart.Coord X n → ℝ) : z ⬝ᵥ (P *ᵥ w) = z ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, tangent_symm, hP]
  have hQ : z ⬝ᵥ (D.precision V *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
    change z ⬝ᵥ ((P * M * P + (1 - P)) *ᵥ z) = _
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hP, sub_self, add_zero,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hP']
  have hL : z ⬝ᵥ D.drift V = (spinNoise D.strength)⁻¹ * (z ⬝ᵥ (K *ᵥ flat v)) := by
    change z ⬝ᵥ ((spinNoise D.strength)⁻¹ • (P *ᵥ (K *ᵥ flat v))) = _
    rw [dotProduct_smul, hP']
    rfl
  have hpoly : spinChartQuadratic (D.precision V) (-D.drift V) z =
      z ⬝ᵥ (D.precision V *ᵥ z) / 2 + z ⬝ᵥ D.drift V := by
    simp only [spinChartQuadratic, Matrix.mulVec, dotProduct, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, sub_neg_eq_add, Finset.mul_sum, mul_assoc]
  rw [hpoly, hQ, hL, spinCovCoords_form, spinCovCoords_form]
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, avg_form]
  ring

end SigmaModel.LiftFlatScore
