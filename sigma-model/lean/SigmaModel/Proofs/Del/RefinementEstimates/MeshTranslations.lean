module

public import SigmaModel.Proofs.Del.RefinementEstimates.MeshMeasure

/-!
# DelRefinementEstimates: translated differences of affine fields
Translation by an integer number of cells leaves the interpolation weights fixed.
This relates directional derivatives to finite differences in P2:L4461–4464.
-/

public section

namespace SigmaModel.DelRefinementEstimates

/-- The two positive unit steps of the mesh before reducing sites on the torus. -/
@[expose] def meshStep (i : Fin 2) : ℤ × ℤ := if i = 0 then (1,0) else (0,1)

/-- The positive nodal difference in one direction. -/
@[expose] noncomputable def meshDiff (u : ℤ × ℤ → Amb 3) (i : Fin 2) (p : ℤ × ℤ) :
    Amb 3 := u (p+meshStep i)-u p

theorem meshField_const (h : ℝ) (v : Amb 3) (z : E2) :
    meshField h (fun _ => v) z = v := by
  unfold meshField
  dsimp only
  split <;> simp only [← add_smul] <;> ring_nf <;> simp

theorem meshField_sub (h : ℝ) (u v : ℤ × ℤ → Amb 3) (z : E2) :
    meshField h (fun p => u p-v p) z = meshField h u z-meshField h v z := by
  unfold meshField
  dsimp only
  split <;> simp only [smul_sub] <;> abel

theorem meshField_smul (h b : ℝ) (u : ℤ × ℤ → Amb 3) (z : E2) :
    meshField h (fun p => b • u p) z = b • meshField h u z := by
  unfold meshField
  dsimp only
  split <;> simp only [smul_add, smul_smul] <;>
    (congr 2 <;> ring_nf)

private theorem translate_coordinate {h : ℝ} (hh : 0 < h) (m : ℤ)
    (i a : Fin 2) (z : E2) :
    ((z+(h*(m : ℝ)) • EuclideanSpace.single i 1 : E2) a)/h =
      z a/h + (if a = i then (m : ℝ) else 0) := by
  by_cases ha : a = i
  · subst a
    simp [PiLp.add_apply, PiLp.smul_apply]
    field_simp [hh.ne']
  · simp [PiLp.add_apply, PiLp.smul_apply, ha]

/-- A translation by a lattice displacement commutes with taking the affine interpolant. -/
theorem meshField_translate {h : ℝ} (hh : 0 < h) (m : ℤ) (i : Fin 2)
    (u : ℤ × ℤ → Amb 3) (z : E2) :
    meshField h u (z+(h*(m : ℝ)) • EuclideanSpace.single i 1) =
      meshField h (fun p => u (p+m • meshStep i)) z := by
  unfold meshField
  dsimp only
  rw [translate_coordinate hh m i 0 z, translate_coordinate hh m i 1 z]
  fin_cases i <;> simp [meshStep, add_right_comm]

/-- Norm of an interpolated value bounded by the four norms on its cell. -/
theorem meshField_norm_le (h : ℝ) (u : ℤ × ℤ → Amb 3) (z : E2) :
    let p := meshIndex h z
    ‖meshField h u z‖ ≤
      ‖u p‖+‖u (p+(1,0))‖+‖u (p+(0,1))‖+‖u (p+(1,1))‖ := by
  let x := z 0/h-⌊z 0/h⌋
  let y := z 1/h-⌊z 1/h⌋
  have hx : 0 ≤ x ∧ x < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hy : 0 ≤ y ∧ y < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hsmul (a : ℝ) (v : Amb 3) (ha : 0 ≤ a ∧ a ≤ 1) : ‖a • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ha.2
  unfold meshField meshIndex
  dsimp only [Prod.mk_add_mk]
  simp only [add_zero]
  by_cases hs : x+y ≤ 1
  · rw [ite_eq_left hs]
    have h1 := hsmul (1-x-y) (u (⌊z 0/h⌋,⌊z 1/h⌋)) (by constructor <;> linarith [hx.1,hy.1])
    have h2 := hsmul x (u (⌊z 0/h⌋+1,⌊z 1/h⌋)) ⟨hx.1,hx.2.le⟩
    have h3 := hsmul y (u (⌊z 0/h⌋,⌊z 1/h⌋+1)) ⟨hy.1,hy.2.le⟩
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    dsimp only [x,y] at h1 h2 h3
    linarith only [h1, h2, h3, norm_nonneg (u (⌊z 0/h⌋+1,⌊z 1/h⌋+1))]
  · rw [ite_eq_right hs]
    have h1 := hsmul (x+y-1) (u (⌊z 0/h⌋+1,⌊z 1/h⌋+1)) (by constructor <;> linarith [hx.2,hy.2])
    have h2 := hsmul (1-y) (u (⌊z 0/h⌋+1,⌊z 1/h⌋)) (by constructor <;> linarith [hy.1,hy.2])
    have h3 := hsmul (1-x) (u (⌊z 0/h⌋,⌊z 1/h⌋+1)) (by constructor <;> linarith [hx.1,hx.2])
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    dsimp only [x,y] at h1 h2 h3
    linarith only [h1, h2, h3, norm_nonneg (u (⌊z 0/h⌋,⌊z 1/h⌋))]

/-- Away from grid edges, the scaled derivative is one of two nodal differences. -/
theorem ae_mesh_derivative {h : ℝ} (hh : 0 < h) (u : ℤ × ℤ → Amb 3) :
    ∀ᵐ z : E2 ∂MeasureTheory.volume, ∀ i : Fin 2,
      let p := meshIndex h z
      let e := fderiv ℝ (meshField h u) z (EuclideanSpace.single i 1)
      e = h⁻¹ • meshDiff u i p ∨ e = h⁻¹ • meshDiff u i (p+meshStep (1-i)) := by
  filter_upwards [ae_open_triangle hh] with z hz i
  let m := ⌊z 0/h⌋
  let n := ⌊z 1/h⌋
  have hm := Int.lt_floor_add_one (z 0/h)
  have hn := Int.lt_floor_add_one (z 1/h)
  rcases lt_or_gt_of_ne hz.2 with hs | hs
  · left
    rw [(hasFDerivAt_mesh_lower h u z m n (hz.1 0) hm (hz.1 1) hn hs).fderiv]
    fin_cases i <;> simp [meshDiff, meshStep, meshIndex, m, n]
  · right
    rw [(hasFDerivAt_mesh_upper h u z m n (hz.1 0) hm (hz.1 1) hn hs).fderiv]
    fin_cases i <;> simp [meshDiff, meshStep, meshIndex, m, n]

end SigmaModel.DelRefinementEstimates


