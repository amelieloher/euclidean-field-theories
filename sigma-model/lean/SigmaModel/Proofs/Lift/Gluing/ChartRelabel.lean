module

public import SigmaModel.Defs.Lift.Chart

/-! Covariance of the parent chart under lattice relabelling (L4016–L4018). -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingTools

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

/-- A relabelling which preserves the chart geometry and the two action terms. -/
structure ChartRelabel (D : LiftChart X Y n) (e : Equiv.Perm X) (p : Equiv.Perm Y) : Prop where
  parent : ∀ x, p (D.parent x) = D.parent (e x)
  kinetic : D.kinetic.submatrix e e = D.kinetic
  avg : D.avg.submatrix p e = D.avg
  action : ∀ q, D.action (q ∘ e) = D.action q
  cost : ∀ q V, D.cost (q ∘ e) (V ∘ p) = D.cost q V

namespace ChartRelabel

variable {D : LiftChart X Y n} {e : Equiv.Perm X} {p : Equiv.Perm Y}
    (h : ChartRelabel D e p)

abbrev coordsPerm (e : Equiv.Perm X) (n : ℕ) : Equiv.Perm (LiftChart.Coord X n) :=
  e.prodCongr (Equiv.refl _)

include h in
omit [Fintype X] [Fintype Y] in
theorem read (V : Config Y n) (z : LiftChart.Coord X n → ℝ) :
    D.read (V ∘ p) (z ∘ coordsPerm e n) = D.read V z ∘ e := by
  funext x
  simp only [LiftChart.read, Function.comp_apply]
  rw [h.parent x]
  rfl

include h in
omit [Fintype X] [Fintype Y] in
theorem clip (V : Config Y n) (z : LiftChart.Coord X n → ℝ) :
    D.clip (V ∘ p) (z ∘ coordsPerm e n) = D.clip V z ∘ e := by
  funext x
  simp only [LiftChart.clip, Function.comp_apply]
  rw [h.parent x]
  rfl

include h in
omit [Fintype X] [Fintype Y] in
theorem openRead (V : Config Y n) (z : LiftChart.Coord X n → ℝ) (x : X) :
    D.openRead (V ∘ p) (z ∘ coordsPerm e n) x = D.openRead V z (e x) := by
  change (fun j : Y => Bg.spinGraphChart (V j)
    (spinNoise D.strength • spinChartProject (V j) (z ∘ coordsPerm e n) x))
    (p (D.parent x)) = _
  rw [h.parent x]
  rfl

include h in
omit [Fintype X] [Fintype Y] in
theorem coordinates (q : Config X n) (V : Config Y n) :
    D.coordinates (q ∘ e) (V ∘ p) = D.coordinates q V ∘ coordsPerm e n := by
  funext ⟨x, i⟩
  simp only [LiftChart.coordinates, Function.comp_apply, h.parent]
  rfl

include h in
omit [Fintype X] [Fintype Y] in
theorem tangent (V : Config Y n) :
    D.tangent (V ∘ p) = (D.tangent V).submatrix (coordsPerm e n) (coordsPerm e n) := by
  classical
  ext ⟨x, i⟩ ⟨y, j⟩
  simp [LiftChart.tangent, h.parent, coordsPerm]

omit [Fintype X] in
private theorem spinCovCoords_submatrix (C : Matrix X X ℝ) :
    (spinCovCoords n C).submatrix (coordsPerm e n) (coordsPerm e n) =
      spinCovCoords n (C.submatrix e e) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rfl

include h in
omit [Fintype X] in
private theorem gram :
    (D.kinetic + D.avgᵀ * D.avg).submatrix e e = D.kinetic + D.avgᵀ * D.avg := by
  change D.kinetic.submatrix e e + (D.avgᵀ * D.avg).submatrix e e = _
  rw [Matrix.submatrix_mul _ _ _ _ _ p.bijective]
  change D.kinetic.submatrix e e + (D.avg.submatrix p e)ᵀ * D.avg.submatrix p e = _
  rw [h.kinetic, h.avg]

include h in
theorem precision (V : Config Y n) :
    D.precision (V ∘ p) =
      (D.precision V).submatrix (coordsPerm e n) (coordsPerm e n) := by
  classical
  let a := coordsPerm e n
  have hK : (Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg))).submatrix a a =
      Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg)) := by
    change (spinCovCoords n _).submatrix a a = spinCovCoords n _
    rw [spinCovCoords_submatrix, h.gram]
  let P := D.tangent V
  let K : Matrix (LiftChart.Coord X n) (LiftChart.Coord X n) ℝ :=
    Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg))
  change D.tangent (V ∘ p) * K * D.tangent (V ∘ p) +
    (1 - D.tangent (V ∘ p)) = (P * K * P + (1 - P)).submatrix a a
  rw [h.tangent]
  change P.submatrix a a * K * P.submatrix a a + (1 - P.submatrix a a) = _
  have hmain : (P * K * P).submatrix a a =
      P.submatrix a a * K * P.submatrix a a := by
    rw [← Matrix.submatrix_mul_equiv (P * K) P a a a,
      ← Matrix.submatrix_mul_equiv P K a a a, hK]
  ext i j
  have hm := congrArg (fun M : Matrix (LiftChart.Coord X n) (LiftChart.Coord X n) ℝ =>
    M i j) hmain
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.submatrix_apply] at hm ⊢
  rw [← hm]
  simp [Matrix.one_apply]

include h in
omit [Fintype Y] in
theorem drift (V : Config Y n) :
    D.drift (V ∘ p) = D.drift V ∘ coordsPerm e n := by
  let a := coordsPerm e n
  have hK : (Matrix.of (spinCovCoords n D.kinetic)).submatrix a a =
      Matrix.of (spinCovCoords n D.kinetic) := by
    change (spinCovCoords n _).submatrix a a = spinCovCoords n _
    rw [spinCovCoords_submatrix, h.kinetic]
  have hv : (fun i : LiftChart.Coord X n => (V (p (D.parent i.1)) : Amb n) i.2) =
      (fun i : LiftChart.Coord X n => (V (D.parent i.1) : Amb n) i.2) ∘ a := by
    funext ⟨x, i⟩
    rw [h.parent]
    rfl
  let K : Matrix (LiftChart.Coord X n) (LiftChart.Coord X n) ℝ :=
    Matrix.of (spinCovCoords n D.kinetic)
  let w : LiftChart.Coord X n → ℝ := fun i => (V (D.parent i.1) : Amb n) i.2
  have hmul (M : Matrix (LiftChart.Coord X n) (LiftChart.Coord X n) ℝ)
      (v : LiftChart.Coord X n → ℝ) :
      M.submatrix a a *ᵥ (v ∘ a) = (M *ᵥ v) ∘ a := by
    rw [Matrix.submatrix_mulVec_equiv]
    have he : (v ∘ a) ∘ a.symm = v := by funext i; simp
    rw [he]
  change (spinNoise D.strength)⁻¹ • (D.tangent (V ∘ p) *ᵥ
    (K *ᵥ (fun i => (V (p (D.parent i.1)) : Amb n) i.2))) = _
  rw [h.tangent, hv]
  change (spinNoise D.strength)⁻¹ • ((D.tangent V).submatrix a a *ᵥ
    (K *ᵥ (w ∘ a))) = _
  have hk : K *ᵥ (w ∘ a) = (K *ᵥ w) ∘ a := by
    have hh := hmul K w
    change K.submatrix a a = K at hK
    rwa [hK] at hh
  rw [hk, hmul]
  rfl

private theorem quadratic_reindex {I : Type} [Fintype I] (a : Equiv.Perm I)
    (H : Matrix I I ℝ) (b z : I → ℝ) :
    spinChartQuadratic (H.submatrix a a) (b ∘ a) (z ∘ a) = spinChartQuadratic H b z := by
  unfold spinChartQuadratic
  simp only [Function.comp_apply, Matrix.submatrix_apply]
  congr 1
  · congr 1
    exact Fintype.sum_equiv a _ _ fun i => Fintype.sum_equiv a _ _ fun _ => rfl
  · exact Fintype.sum_equiv a _ _ fun _ => rfl

include h in
theorem perturbation (V : Config Y n) (z : LiftChart.Coord X n → ℝ) :
    D.perturbation (V ∘ p) (z ∘ coordsPerm e n) = D.perturbation V z := by
  unfold LiftChart.perturbation
  rw [h.read, h.action, h.cost, h.precision, h.drift, h.clip]
  have ha : (∑ x : X, Real.log (1 - spinNoise D.strength ^ 2 *
    ‖(D.clip V z ∘ e) x‖ ^ 2) / 2) =
      ∑ x : X, Real.log (1 - spinNoise D.strength ^ 2 * ‖D.clip V z x‖ ^ 2) / 2 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [ha]
  change _ - spinChartQuadratic _ ((-D.drift V) ∘ coordsPerm e n)
    ((fun i => D.clip V z i.1 i.2) ∘ coordsPerm e n) = _
  rw [quadratic_reindex]

end ChartRelabel

end SigmaModel.LiftGluingTools
