module

public import SigmaModel.Proofs.Lift.Pushforward.SphereTrace
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartMatrix
public import SigmaModel.Proofs.Tools.CommonChart.Differential
public import SigmaModel.Proofs.Lift.FlatScore.ParentGeometry

/-! Parent-chart coordinates and their differential, L3868–L3877 and L4050. -/

public section

open scoped Matrix RealInnerProductSpace Topology
open Filter ContinuousLinearMap Matrix
namespace SigmaModel.LiftPushforward

open Bg
open LiftFlatScore (siteVector)

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

abbrev Coords (X : Type) (n : ℕ) := X × Fin n → ℝ

abbrev pole (x : X) := V (D.parent x)

abbrev noise := spinNoise D.strength

abbrev scale := Real.log D.strength

/-- Constants of the open parent charts, including the radius of the clipping plateau. -/
structure ChartScale where
  log_pos : 1 < scale D
  noise_pos : 0 < noise D
  small : 2 * noise D * scale D ^ 60 < 1 / 2


omit [Fintype Y] in
theorem projection_site (z : Coords X n) (x : X) :
    siteVector x (D.tangent V *ᵥ z) = ambientProj (pole D V x) (siteVector x z) := by
  ext j
  rw [LiftFlatScore.siteVector_apply, LiftUncut.tangent_mulVec, ambientProj_apply]
  rw [show siteVector x z = (WithLp.toLp 2 fun k => z (x,k) : Amb n) from by
    ext k
    exact LiftFlatScore.siteVector_apply x z k]

omit [Fintype Y] in
theorem tangent_idem : D.tangent V * D.tangent V = D.tangent V := by
  classical
  apply LiftUncut.matrix_eq_of_mulVec
  intro z
  rw [← Matrix.mulVec_mulVec]
  funext ⟨x,j⟩
  have he : siteVector x (D.tangent V *ᵥ (D.tangent V *ᵥ z)) =
      siteVector x (D.tangent V *ᵥ z) := by
    rw [projection_site D V (D.tangent V *ᵥ z), projection_site D V z, ambientProj_idem]
  simpa only [LiftFlatScore.siteVector_apply] using congrArg (fun v : Amb n => v j) he

omit [Fintype X] [Fintype Y] in
theorem tangent_symm : (D.tangent V)ᵀ = D.tangent V := by
  classical
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : x = y
  · subst y
    simp only [Matrix.transpose_apply, LiftChart.tangent, Matrix.of_apply, ite_true]
    have he := ambientProj_symm (pole D V x) (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)
    simpa [ambientProj_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right] using he
  · simp [LiftChart.tangent, Matrix.transpose_apply, h, Ne.symm h]

omit [Fintype Y] in
theorem chartProject_eq (z : Coords X n) (x : X) :
    spinChartProject (pole D V x) z x = SpinOutput.project (pole D V x) (siteVector x z) := by
  apply Subtype.ext
  change _ = ambientProj (pole D V x) _
  rw [ambientProj_apply]
  change spinProj (pole D V x) (WithLp.toLp 2 fun j => z (x,j)) = _
  congr 1
  ext j
  exact (LiftFlatScore.siteVector_apply x z j).symm

omit [Fintype Y] in
theorem chartProject_projected (z : Coords X n) (x : X) :
    spinChartProject (pole D V x) (D.tangent V *ᵥ z) x =
      spinChartProject (pole D V x) z x := by
  rw [chartProject_eq, chartProject_eq, projection_site]
  apply Subtype.ext
  exact ambientProj_idem _ _

omit [Fintype Y] in
theorem read_projected (z : Coords X n) :
    D.read V (D.tangent V *ᵥ z) = D.read V z := by
  funext x
  simp only [LiftChart.read, chartProject_projected]

omit [Fintype Y] in
theorem clip_projected (z : Coords X n) : D.clip V (D.tangent V *ᵥ z) = D.clip V z := by
  funext x
  simp only [LiftChart.clip, chartProject_projected]

omit [Fintype Y] in
theorem project_norm_le (z : Coords X n) (x : X) :
    ‖spinChartProject (pole D V x) z x‖ ≤ ‖siteVector x z‖ := by
  rw [chartProject_eq]
  exact SpinOutput.project_norm_le _ _

omit [Fintype X] [Fintype Y] in
theorem read_open_eq (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ ≤ scale D ^ 60) (x : X) :
    (D.read V z x : Amb n) = D.openRead V z x := by
  have hs : 0 < scale D ^ 3 := pow_pos (zero_lt_one.trans S.log_pos) _
  have hsmall : noise D * (2 * (scale D ^ 3) ^ 20) < 1 := by
    rw [← pow_mul]
    norm_num
    linarith [S.small]
  rw [LiftChart.read, LiftChart.openRead, (SpinOutput.chart_point_graph _ S.noise_pos.le
    hs hsmall).1, (SpinOutput.clip_properties _ hs).2.2]
  simpa [← pow_mul] using hz x

omit [Fintype X] [Fintype Y] in
theorem openRead_height (z : Coords X n) (x : X) :
    inner ℝ (pole D V x : Amb n) (D.openRead V z x) =
      LiftFlatScore.height (noise D) (spinChartProject (pole D V x) z x : Amb n) := by
  rw [LiftChart.openRead, spinGraphChart, LiftFlatScore.height]
  have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (spinChartProject (pole D V x) z x).property
  simp [norm_smul, sq_abs, mul_pow, inner_add_right, real_inner_smul_right,
    ht]

omit [Fintype X] [Fintype Y] in
theorem openRead_graph (z : Coords X n) (x : X) :
    D.openRead V z x = LiftFlatScore.graphPoint (pole D V x) (noise D)
      (spinChartProject (pole D V x) z x : Amb n) := by
  simp [LiftChart.openRead, spinGraphChart, LiftFlatScore.graphPoint, LiftFlatScore.height,
    norm_smul, mul_pow, sq_abs]

omit [Fintype Y] in
theorem openRead_deriv (z : Coords X n) (x : X)
    (hz : |noise D| * ‖spinChartProject (pole D V x) z x‖ < 1) :
    HasFDerivAt (fun y => D.openRead V y x)
      ((Tools.graphDifferential (pole D V x) (noise D)
        (spinChartProject (pole D V x) z x)).comp
          ((SpinOutput.project (pole D V x)).comp (siteVector x))) z := by
  have he (y : Coords X n) :
      ((SpinOutput.project (pole D V x)).comp (siteVector x)) y =
        spinChartProject (pole D V x) y x := (chartProject_eq D V y x).symm
  let L := (SpinOutput.project (pole D V x)).comp (siteVector x)
  have h := Tools.hasFDerivAt_graphPoint (pole D V x) (noise D) (L z)
    (by simpa only [L, he] using hz)
  have h' := h.comp z L.hasFDerivAt
  simpa only [Function.comp_def, L, he, ← openRead_graph D V] using h'

omit [Fintype Y] in
theorem graph_deriv_horizontal (z w : Coords X n) (q : Config X n) (x : X)
    (hread : (q x : Amb n) = D.openRead V z x)
    (hz : |noise D| * ‖spinChartProject (pole D V x) z x‖ < 1)
    (hw : inner ℝ (pole D V x : Amb n) (siteVector x w) = 0) :
    fderiv ℝ (fun y => D.openRead V y x) z w =
      noise D • horizontal (pole D V x) (q x) (siteVector x w) := by
  rw [(openRead_deriv D V z x hz).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  let t := spinChartProject (pole D V x) z x
  have ht : (SpinOutput.project (pole D V x) (siteVector x w) : Amb n) = siteVector x w :=
    ambientProj_eq_self _ hw
  have hh := openRead_height D V z x
  rw [← hread] at hh
  simp only [Tools.graphDifferential, _root_.sub_apply, _root_.smul_apply, Submodule.subtypeL_apply,
    smulRight_apply, innerSL_apply_apply, Submodule.coe_inner, ht, horizontal_apply]
  have he : inner ℝ (q x : Amb n) (siteVector x w) =
      noise D * inner ℝ (t : Amb n) (siteVector x w) := by
    rw [hread, openRead_graph, LiftFlatScore.graphPoint]
    simp [t, inner_add_left, real_inner_smul_left, hw]
  rw [he, hh, smul_sub, smul_smul]
  congr 2
  ring

/-- Recover the coordinates of an ambient field using a fixed parent pole at each site. -/
@[expose] def coordMap : (X → Amb n) →L[ℝ] Coords X n :=
  ContinuousLinearMap.pi fun i =>
    (noise D)⁻¹ • ((EuclideanSpace.proj i.2).comp
      ((ambientProj (pole D V i.1)).comp (ContinuousLinearMap.proj i.1)))

omit [Fintype X] [Fintype Y] in
theorem coordinates_eq (q : Config X n) :
    D.coordinates q V = coordMap D V (ambientConfig q) := rfl

omit [Fintype Y] in
theorem coordMap_site (u : X → Amb n) (x : X) :
    siteVector x (coordMap D V u) = (noise D)⁻¹ • ambientProj (pole D V x) (u x) := by
  ext j
  simp [coordMap, LiftFlatScore.siteVector_apply]

omit [Fintype Y] in
theorem coordinates_read (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ ≤ scale D ^ 60) :
    D.coordinates (D.read V z) V = D.tangent V *ᵥ z := by
  funext ⟨x,j⟩
  rw [coordinates_eq]
  have h := congrArg (fun v : Amb n => v j) (coordMap_site D V
    (ambientConfig (D.read V z)) x)
  rw [LiftFlatScore.siteVector_apply] at h
  rw [h, show ambientConfig (D.read V z) x = (D.read V z x : Amb n) from rfl,
    read_open_eq D V S z hz, openRead_graph, LiftFlatScore.graphPoint,
    map_add, map_smul, map_smul, ambientProj_pole, smul_zero, zero_add,
    ambientProj_eq_self _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (spinChartProject (pole D V x) z x).property), smul_smul,
    inv_mul_cancel₀ S.noise_pos.ne', one_smul, chartProject_eq]
  exact (congrArg (fun v : Amb n => v j) (projection_site D V z x)).symm.trans
    (LiftFlatScore.siteVector_apply x (D.tangent V *ᵥ z) j)

omit [Fintype X] [Fintype Y] in
theorem read_height_pos (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ ≤ scale D ^ 60) (x : X) :
    0 < inner ℝ (pole D V x : Amb n) (D.read V z x : Amb n) := by
  rw [read_open_eq D V S z hz, openRead_height, LiftFlatScore.height]
  apply Real.sqrt_pos.mpr
  have he : noise D * ‖spinChartProject (pole D V x) z x‖ < 1 :=
    (mul_le_mul_of_nonneg_left (hz x) S.noise_pos.le).trans_lt (by linarith [S.small])
  have hn := norm_nonneg (spinChartProject (pole D V x) z x)
  change 0 < 1 - noise D ^ 2 * ‖spinChartProject (pole D V x) z x‖ ^ 2
  rw [← mul_pow]
  nlinarith [mul_nonneg S.noise_pos.le hn]

omit [Fintype Y] in
theorem coordMap_projected (u : X → Amb n) :
    D.tangent V *ᵥ coordMap D V u = coordMap D V u := by
  funext ⟨x,j⟩
  have he := congrArg (fun v : Amb n => v j) (projection_site D V (coordMap D V u) x)
  rw [coordMap_site, map_smul, ambientProj_idem, ← coordMap_site] at he
  simpa only [LiftFlatScore.siteVector_apply] using he

omit [Fintype Y] in
theorem coordinates_graph (S : ChartScale D) (q : Config X n) (x : X)
    (h : 0 < inner ℝ (pole D V x : Amb n) (q x : Amb n)) :
    D.openRead V (D.coordinates q V) x = q x := by
  rw [LiftChart.openRead, chartProject_eq, coordinates_eq, coordMap_site]
  have he : SpinOutput.project (pole D V x)
      ((noise D)⁻¹ • ambientProj (pole D V x) (ambientConfig q x)) =
      (noise D)⁻¹ • SpinOutput.project (pole D V x) (q x : Amb n) := by
    apply Subtype.ext
    rw [map_smul]
    change (noise D)⁻¹ • ambientProj (pole D V x)
      (ambientProj (pole D V x) (q x : Amb n)) =
      (noise D)⁻¹ • ambientProj (pole D V x) (q x : Amb n)
    rw [ambientProj_idem]
  rw [he, smul_smul, mul_inv_cancel₀ S.noise_pos.ne', one_smul]
  exact SpinOutput.graph_inverse _ _ h

omit [Fintype Y] in
theorem coordinates_open (S : ChartScale D) (q : Config X n) (x : X)
    (h : 0 < inner ℝ (pole D V x : Amb n) (q x : Amb n)) :
    |noise D| * ‖spinChartProject (pole D V x) (D.coordinates q V) x‖ < 1 := by
  rw [chartProject_eq, coordinates_eq, coordMap_site, map_smul, norm_smul,
    Real.norm_eq_abs, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr S.noise_pos.ne'),
    one_mul]
  change ‖ambientProj (pole D V x) (ambientProj (pole D V x) (q x : Amb n))‖ < 1
  rw [ambientProj_idem, ambientProj_apply]
  have he : ‖(pole D V x : Amb n)‖ = 1 := by simp
  have hq : ‖(q x : Amb n)‖ = 1 := by simp
  have hs : ‖spinProj (pole D V x) (q x : Amb n)‖ ^ 2 =
      1 - inner ℝ (pole D V x : Amb n) (q x : Amb n) ^ 2 := by
    rw [spinProj, norm_sub_sq_real, norm_smul, real_inner_smul_right, he, hq,
      real_inner_comm (q x : Amb n) (pole D V x : Amb n), mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [sq_pos_of_pos h, norm_nonneg (spinProj (pole D V x) (q x : Amb n))]

end
end SigmaModel.LiftPushforward
