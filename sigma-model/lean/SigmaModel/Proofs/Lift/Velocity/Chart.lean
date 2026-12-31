module

public import SigmaModel.Proofs.Tools.CommonChart.Differential
public import SigmaModel.Proofs.Lift.Velocity.NormalShift
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-!
Chart identities for LiftVelocityExpansion (L4011–L4013, L4022–L4040).
-/

public section

open scoped Matrix RealInnerProductSpace
open ContinuousLinearMap
namespace SigmaModel.LiftVelocity

open Bg LiftFlat LiftFlatProof
noncomputable section

variable {X Y : Type} {n : ℕ}
variable (D : LiftChart X Y n)

private theorem project_add (e : Sph n) (v w : Amb n) (t : ℝ) :
    spinProj e (v + t • w) = spinProj e v + t • spinProj e w := by
  simp only [spinProj, inner_add_right, real_inner_smul_right, add_smul, smul_sub, smul_smul]
  abel

private theorem project_idem (e : Sph n) (v : Amb n) :
    spinProj e (spinProj e v) = spinProj e v := by
  change spinProj e v - inner ℝ (e : Amb n) (spinProj e v) • (e : Amb n) = _
  rw [show inner ℝ (e : Amb n) (spinProj e v) = 0 from ZonalWeighted.height_proj e v,
    zero_smul, sub_zero]

private theorem project_coordinates (V : Config Y n)
    (z : X × Fin n → ℝ) (x : X) :
    (spinChartProject (V (D.parent x)) z x : Amb n) =
      spinProj (V (D.parent x)) (coordinatesAt z x) := rfl

private theorem coordinates_add (z v : X × Fin n → ℝ) (t : ℝ) (x : X) :
    coordinatesAt (z + t • v) x = coordinatesAt z x + t • coordinatesAt v x := rfl

/-- Normal shifts leave the parent readout unchanged, including its radial clip. -/
theorem read_shift (V : Config Y n) (z v : X × Fin n → ℝ)
    (hv : ∀ x, spinProj (V (D.parent x)) (coordinatesAt v x) = 0) (t : ℝ) :
    D.read V (z + t • v) = D.read V z := by
  have hp (x : X) : spinChartProject (V (D.parent x)) (z + t • v) x =
      spinChartProject (V (D.parent x)) z x := by
    apply Subtype.ext
    rw [project_coordinates, project_coordinates, coordinates_add, project_add, hv,
      smul_zero, add_zero]
  funext x
  simp only [LiftChart.read, hp]

/-- The perturbation is invariant along the same normal directions. -/
theorem perturbation_shift [Fintype X] [Fintype Y] (V : Config Y n) (z v : X × Fin n → ℝ)
    (hv : ∀ x, spinProj (V (D.parent x)) (coordinatesAt v x) = 0) (t : ℝ) :
    D.perturbation V (z + t • v) = D.perturbation V z := by
  have hp (x : X) : spinChartProject (V (D.parent x)) (z + t • v) x =
      spinChartProject (V (D.parent x)) z x := by
    apply Subtype.ext
    rw [project_coordinates, project_coordinates, coordinates_add, project_add, hv,
      smul_zero, add_zero]
  simp only [LiftChart.perturbation, LiftChart.clip, hp, read_shift D V z v hv t]

/-- Open graph read in a fixed frame, prior to the radial clip. -/
theorem openRead_frame [Fintype X] (e : Sph n) (w : Y × Fin n → ℝ) (z : X × Fin n → ℝ) (x : X)
    (hu : |spinNoise D.strength| * ‖spinProj e (coordinatesAt w (D.parent x))‖ < 1) :
    D.openRead (D.outputAt e w) (D.commonFrame e (D.outputAt e w) *ᵥ z) x =
      commonPoint (e, spinNoise D.strength • coordinatesAt w (D.parent x),
        spinNoise D.strength • coordinatesAt z x) := by
  let V := D.outputAt e w
  let v := V (D.parent x)
  let g := spinNoise D.strength
  let R := shortestRotation (e : Amb n) v
  have hv : (v : Amb n) = graphPoint e (g • coordinatesAt w (D.parent x)) := by
    rw [graphPoint, ZonalWeighted.proj_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact output_graph D e w (D.parent x) hu.le
  have hanti : -1 < inner ℝ (e : Amb n) (v : Amb n) := by
    rw [hv, graphPoint, inner_add_right, real_inner_smul_right,
      show inner ℝ (e : Amb n) (spinProj e (g • coordinatesAt w (D.parent x))) = 0 from
        ZonalWeighted.height_proj e _]
    rw [real_inner_self_eq_norm_sq, show ‖(e : Amb n)‖ = 1 by simp, one_pow, mul_one, add_zero]
    linarith [Real.sqrt_nonneg (1 - ‖spinProj e (g • coordinatesAt w (D.parent x))‖ ^ 2)]
  obtain ⟨hR, hRe, _⟩ := ShortestRotation.proof n e v hanti
  change R (e : Amb n) = (v : Amb n) at hRe
  have hp : (spinChartProject v (D.commonFrame e V *ᵥ z) x : Amb n) =
      R (spinProj e (coordinatesAt z x)) := by
    change spinProj v (coordinatesAt (D.commonFrame e V *ᵥ z) x) = _
    rw [coordinatesAt_frame, rotation_proj e v hanti]
  change Bg.spinGraphChart v (g • spinChartProject v (D.commonFrame e V *ᵥ z) x) = _
  change Real.sqrt (1 - ‖g • (spinChartProject v (D.commonFrame e V *ᵥ z) x : Amb n)‖ ^ 2) •
      (v : Amb n) + g • (spinChartProject v (D.commonFrame e V *ᵥ z) x : Amb n) = _
  rw [hp, ← map_smul, hR]
  change _ = shortestRotation e (graphPoint e (g • coordinatesAt w (D.parent x)))
    (graphPoint e (g • coordinatesAt z x))
  rw [← hv]
  change _ = R (graphPoint e (g • coordinatesAt z x))
  rw [graphPoint, ZonalWeighted.proj_smul, map_add, map_smul, map_smul, hRe]

/-- The open parent chart recovers projected ambient coordinates. -/
theorem coordinates_openRead (V : Config Y n) (z : X × Fin n → ℝ) (q : Config X n)
    (hq : ∀ x, (q x : Amb n) = D.openRead V z x) (hg : spinNoise D.strength ≠ 0)
    (x : X) :
    coordinatesAt (D.coordinates q V) x =
      spinProj (V (D.parent x)) (coordinatesAt z x) := by
  let v := V (D.parent x)
  let g := spinNoise D.strength
  change g⁻¹ • spinProj v (q x : Amb n) = _
  rw [hq x]
  change g⁻¹ • spinProj v (Real.sqrt (1 - ‖g •
    (spinChartProject v z x : Amb n)‖ ^ 2) • (v : Amb n) +
      g • (spinChartProject v z x : Amb n)) = _
  rw [project_add, ZonalWeighted.proj_smul,
    show spinProj v (v : Amb n) = 0 by simp [spinProj], smul_zero, zero_add,
    project_coordinates D V, project_idem, smul_smul, inv_mul_cancel₀ hg, one_smul]

/-- Recovered coordinates differ from unprojected coordinates only in normal directions. -/
theorem coordinates_normal_shift (V : Config Y n) (z : X × Fin n → ℝ) (q : Config X n)
    (hq : ∀ x, (q x : Amb n) = D.openRead V z x) (hg : spinNoise D.strength ≠ 0) :
    ∀ x, spinProj (V (D.parent x)) (coordinatesAt (D.coordinates q V - z) x) = 0 := by
  intro x
  simp only [show D.coordinates q V - z = D.coordinates q V + (-1 : ℝ) • z by
    ext i; simp [sub_eq_add_neg]]
  rw [coordinates_add, project_add, coordinates_openRead D V z q hq hg, project_idem]
  simp

/-- The open differential is independent of the unused normal coordinates. -/
theorem openRead_fderiv_shift [Fintype X] (V : Config Y n) (z v : X × Fin n → ℝ)
    (hv : ∀ x, spinProj (V (D.parent x)) (coordinatesAt v x) = 0) (x : X) :
    fderiv ℝ (fun y => D.openRead V y x) (z + v) =
      fderiv ℝ (fun y => D.openRead V y x) z := by
  have he : (fun y => D.openRead V (y + v) x) = fun y => D.openRead V y x := by
    funext y
    have hp : spinChartProject (V (D.parent x)) (y + v) x =
        spinChartProject (V (D.parent x)) y x := by
      apply Subtype.ext
      rw [project_coordinates, project_coordinates, ← one_smul ℝ v,
        coordinates_add, project_add, hv, smul_zero, add_zero]
    simp [LiftChart.openRead, hp]
  rw [← fderiv_comp_add_right, he]

/-- Transposed frame multiplication is the reversed shortest rotation at each site. -/
theorem coordinatesAt_frame_transpose [Fintype X] (e : Sph n) (V : Config Y n)
    (z : X × Fin n → ℝ) (x : X) :
    coordinatesAt ((D.commonFrame e V)ᵀ *ᵥ z) x =
      shortestRotation (V (D.parent x)) e (coordinatesAt z x) := by
  classical
  let R := shortestRotation (e : Amb n) (V (D.parent x))
  ext j
  have h := Tools.shortestRotation_inner_reverse (e : Amb n) (V (D.parent x))
    (coordinatesAt z x) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [one_mul, RCLike.conj_to_real] at h
  change (∑ i : X × Fin n, (D.commonFrame e V) i (x, j) * z i) = _
  rw [Fintype.sum_prod_type]
  simp only [LiftChart.commonFrame, Matrix.of_apply, ite_mul, zero_mul,
    spinMatrix]
  simpa [dotProduct, coordinatesAt, mul_comm] using h.symm

/-- The frame multiplied by its transpose acts as the identity on all ambient arrays. -/
theorem frame_mul_transpose [Fintype X] (e : Sph n) (V : Config Y n)
    (h : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n))
    (z : X × Fin n → ℝ) :
    D.commonFrame e V *ᵥ ((D.commonFrame e V)ᵀ *ᵥ z) = z := by
  ext i
  have he := coordinatesAt_frame D e V ((D.commonFrame e V)ᵀ *ᵥ z) i.1
  rw [coordinatesAt_frame_transpose, Tools.shortestRotation_reverse _ _
    (by rw [real_inner_comm]; exact h i.1)] at he
  exact congrArg (fun v : Amb n => v i.2) he

/-- A column of the scaled chart-to-rotation map. -/
@[expose] def chartColumn (p : Amb n × (Amb n × Amb n)) (τ : RotPlane n) (j : Fin n) : ℝ :=
  let v := fderiv ℝ commonPoint p (0, 0, EuclideanSpace.single j 1)
  liftPlaneCoord τ (spinGenerator (commonPoint p) (-v))

private theorem input_basis (v : Amb n) :
    v = ∑ j : Fin n, v j • EuclideanSpace.single j 1 := by
  ext i
  simp [Pi.single_apply]

/-- The chart-to-rotation differential is a linear combination of local columns, evaluated
at physical coordinates. The common-frame inverse supplies their coefficients. -/
theorem openRead_rotation [Fintype X] (e : Sph n) (w : Y × Fin n → ℝ)
    (z a : X × Fin n → ℝ) (x : X) (τ : RotPlane n)
    (hu : ∀ x, ‖spinNoise D.strength • coordinatesAt w (D.parent x)‖ < 1)
    (hz : ‖spinNoise D.strength • coordinatesAt z x‖ < 1)
    (hanti : ∀ x, -1 < inner ℝ (e : Amb n) (D.outputAt e w (D.parent x) : Amb n)) :
    let V := D.outputAt e w
    let R := D.commonFrame e V
    let g := spinNoise D.strength
    let p := ((e : Amb n), g • coordinatesAt w (D.parent x), g • coordinatesAt z x)
    liftPlaneCoord τ (spinGenerator (commonPoint p)
      (-(fderiv ℝ (fun y => D.openRead V y x) (R *ᵥ z) a))) =
      g * ∑ j : Fin n, chartColumn p τ j * (Rᵀ *ᵥ a) (x, j) := by
  dsimp only
  let V := D.outputAt e w
  let R := D.commonFrame e V
  let g := spinNoise D.strength
  let p := ((e : Amb n), g • coordinatesAt w (D.parent x), g • coordinatesAt z x)
  let T := (Rᵀ.mulVecLin).toContinuousLinearMap
  let U : (X × Fin n → ℝ) →L[ℝ] Amb n × (Amb n × Amb n) :=
    (0 : (X × Fin n → ℝ) →L[ℝ] Amb n).prod
      ((0 : (X × Fin n → ℝ) →L[ℝ] Amb n).prod (g • (LiftFlatScore.siteVector x).comp T))
  let b : Amb n × (Amb n × Amb n) := (e, g • coordinatesAt w (D.parent x), 0)
  have hform (y : X × Fin n → ℝ) :
      b + U y = ((e : Amb n), g • coordinatesAt w (D.parent x),
        g • coordinatesAt (Rᵀ *ᵥ y) x) := by
    simp only [b, U, prod_apply, zero_apply, smul_apply, comp_apply, Prod.mk_add_mk,
      add_zero, zero_add]
    congr 2
    congr 1
    ext i
    simp only [LiftFlatScore.siteVector_apply]
    change T _ (x, i) = _
    simp only [T]
    rfl
  have he : (fun y => D.openRead V y x) = fun y => commonPoint (b + U y) := by
    funext y
    rw [hform, ← openRead_frame D e w (Rᵀ *ᵥ y) x]
    · rw [frame_mul_transpose D e V hanti]
    · exact (mul_le_mul_of_nonneg_left (projection_norm e _) (abs_nonneg g)).trans_lt
        (by simpa [norm_smul, Real.norm_eq_abs] using hu x)
  have hRT (y : X × Fin n → ℝ) : Rᵀ *ᵥ (R *ᵥ y) = y := by
    ext i
    have hh := coordinatesAt_frame_transpose D e V (R *ᵥ y) i.1
    rw [coordinatesAt_frame, Tools.shortestRotation_reverse _ _ (hanti i.1)] at hh
    exact congrArg (fun v : Amb n => v i.2) hh
  have hp : b + U (R *ᵥ z) = p := by rw [hform, hRT]
  have hd := (commonPoint_contDiffAt e (hu x) hz).differentiableAt (by simp)
  have hinner : HasFDerivAt (fun y => b + U y) U (R *ᵥ z) :=
    U.hasFDerivAt.const_add b
  have hd' : HasFDerivAt commonPoint (fderiv ℝ commonPoint p) (b + U (R *ᵥ z)) := by
    rw [hp]
    exact hd.hasFDerivAt
  have hder := hd'.comp (R *ᵥ z) hinner
  have hf : fderiv ℝ (fun y => D.openRead V y x) (R *ᵥ z) =
      (fderiv ℝ commonPoint p).comp U := by
    rw [he]
    exact hder.fderiv
  change liftPlaneCoord τ (spinGenerator (commonPoint p)
    (-(fderiv ℝ (fun y => D.openRead V y x) (R *ᵥ z) a))) = _
  rw [hf, comp_apply]
  have ha : U a = g • (0, 0, coordinatesAt (Rᵀ *ᵥ a) x) := by
    simp only [U, prod_apply, zero_apply, smul_apply, comp_apply, Prod.smul_mk, smul_zero]
    congr 2
    congr 1
    ext i
    simp only [LiftFlatScore.siteVector_apply]
    change T _ (x, i) = _
    simp only [T]
    rfl
  rw [ha, map_smul, ← smul_neg]
  have hsum : (0, 0, coordinatesAt (Rᵀ *ᵥ a) x) =
      ∑ j : Fin n, (Rᵀ *ᵥ a) (x, j) •
        ((0 : Amb n), (0 : Amb n), EuclideanSpace.single j 1) := by
    rw [input_basis (coordinatesAt (Rᵀ *ᵥ a) x)]
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · simp [Prod.snd_sum, Prod.fst_sum]
      · simp only [Prod.snd_sum]
        rfl
  rw [hsum, map_sum]
  simp only [map_smul]
  change liftPlaneCoord τ (spinGenerator (commonPoint p) _) =
    g * ∑ j, chartColumn p τ j * (Rᵀ *ᵥ a) (x, j)
  simp [chartColumn, liftPlaneCoord, spinGenerator, spinMatrix,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, EuclideanSpace.inner_single_right]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- On the clipping plateau the spin read agrees with the open graph. -/
theorem read_eq_openRead (D : LiftChart X Y n) (V : Config Y n)
    (z : X × Fin n → ℝ) (x : X) (hs : 0 < Real.log D.strength)
    (hc : ‖spinChartProject (V (D.parent x)) z x‖ ≤ Real.log D.strength ^ 60)
    (hg : |spinNoise D.strength| * ‖spinChartProject (V (D.parent x)) z x‖ ≤ 1) :
    (D.read V z x : Amb n) = D.openRead V z x := by
  let v := V (D.parent x)
  let t := spinChartProject v z x
  let g := spinNoise D.strength
  have hclip := (SpinOutput.clip_properties v (pow_pos hs 3)).2.2 t
    (by rw [← pow_mul]; exact hc)
  have hmem : Bg.spinGraphChart v (g • t) ∈ Metric.sphere (0 : Amb n) 1 :=
    mem_sphere_zero_iff_norm.mpr (SpinOutput.norm_graph v _ (by
      rw [norm_smul, Real.norm_eq_abs]
      exact hg))
  change (spinChartPoint v g (Real.log D.strength ^ 3) t : Amb n) =
    Bg.spinGraphChart v (g • t)
  unfold spinChartPoint
  dsimp only
  rw [hclip, dite_eq_left hmem]

section Correction

variable {L : ℕ} [NeZero L]

/-- The scalar inverse in fixed common coordinates, prior to the chart differential. -/
@[expose] def commonInverse (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) (p : D.CommonCoords) :
    D.InputCoord → ℝ :=
  let V := D.chart.outputAt e p.1
  let R := D.chart.commonFrame e V
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  let f := fun y => D.uncutSource V α y - D.uncutSource V α 0
  Rᵀ *ᵥ liftInverseScalar P m (D.chart.perturbation V) f D.order (R *ᵥ p.2)

/-- Exact reduction of the uncut correction to the fixed-frame inverse and local columns. -/
theorem correction_columns (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) (p : D.CommonCoords)
    (hs : 0 < Real.log D.strength) (hg : spinNoise D.strength ≠ 0)
    (hu : ∀ y, ‖spinNoise D.strength • coordinatesAt p.1 y‖ < 1)
    (hv : ∀ x, ‖spinNoise D.strength • coordinatesAt p.2 x‖ < 1)
    (hc : ∀ x, ‖coordinatesAt p.2 x‖ ≤ Real.log D.strength ^ 60)
    (x : LiftLabel ((liftAux L D.strength).Grp 0) n) :
    let qV := D.commonRead e p
    let g := spinNoise D.strength
    D.uncutCorrection qV.1 qV.2 x α =
      g * ∑ j : Fin n, chartColumn
        (e, g • coordinatesAt p.1 (D.chart.parent x.1), g • coordinatesAt p.2 x.1) x.2 j *
        commonInverse D e α p (x.1, j) := by
  dsimp only
  let g := spinNoise D.strength
  let V := D.chart.outputAt e p.1
  let R := D.chart.commonFrame e V
  let z := R *ᵥ p.2
  let q := D.chart.read V z
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  let f := fun y => D.uncutSource V α y - D.uncutSource V α 0
  let v := D.chart.coordinates q V - z
  have hsmall (i : (liftAux L D.strength).Grp 0) :
      |g| * ‖spinProj e (coordinatesAt p.1 (D.chart.parent i))‖ < 1 :=
    (mul_le_mul_of_nonneg_left (projection_norm e _) (abs_nonneg g)).trans_lt
      (by simpa [norm_smul, Real.norm_eq_abs] using hu (D.chart.parent i))
  have hanti (i : (liftAux L D.strength).Grp 0) :
      -1 < inner ℝ (e : Amb n) (V (D.chart.parent i) : Amb n) := by
    rw [show V = D.chart.outputAt e p.1 from rfl, output_graph _ _ _ _ (hsmall i).le]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      show inner ℝ (e : Amb n) (spinProj e (coordinatesAt p.1 (D.chart.parent i))) = 0 from
        ZonalWeighted.height_proj e _, real_inner_self_eq_norm_sq]
    simp only [show ‖(e : Amb n)‖ = 1 by simp, one_pow, mul_one, mul_zero, add_zero]
    exact (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)
  have hqo (i : (liftAux L D.strength).Grp 0) :
      (q i : Amb n) = D.chart.openRead V z i := by
    have hproj : ‖spinChartProject (V (D.chart.parent i)) z i‖ ≤
        ‖coordinatesAt p.2 i‖ := by
      change ‖spinProj (V (D.chart.parent i)) (coordinatesAt z i)‖ ≤ _
      rw [show z = R *ᵥ p.2 from rfl, coordinatesAt_frame, rotation_proj _ _ (hanti i),
        (ShortestRotation.proof n e (V (D.chart.parent i)) (hanti i)).1]
      exact projection_norm e _
    apply read_eq_openRead D.chart V z i hs (hproj.trans (hc i))
    exact (mul_le_mul_of_nonneg_left hproj (abs_nonneg g)).trans
      (by simpa [norm_smul, Real.norm_eq_abs] using (hv i).le)
  have hq (i : (liftAux L D.strength).Grp 0) :
      (q i : Amb n) = commonPoint (e, g • coordinatesAt p.1 (D.chart.parent i),
        g • coordinatesAt p.2 i) :=
    (hqo i).trans (openRead_frame D.chart e p.1 p.2 i (hsmall i))
  have hn := coordinates_normal_shift D.chart V z q hqo hg
  have hW (t : ℝ) y : D.chart.perturbation V (y + t • v) =
      D.chart.perturbation V y := perturbation_shift D.chart V y v hn t
  have hf (t : ℝ) y : f (y + t • v) = f y := by
    simp only [f, LiftStepData.uncutSource, read_shift D.chart V y v hn t]
  have ha := spinInverse_shift P m v (D.chart.perturbation V) f hW hf D.order 1 z
  have he : z + v = D.chart.coordinates q V := by simp [v]
  rw [one_smul, he] at ha
  have hd := openRead_fderiv_shift D.chart V z v hn x.1
  rw [he] at hd
  change liftPlaneCoord x.2 (spinGenerator (q x.1 : Amb n)
    (-(fderiv ℝ (fun y => D.chart.openRead V y x.1) (D.chart.coordinates q V)
      (spinInverse P m (D.chart.perturbation V) f D.order (D.chart.coordinates q V))))) = _
  rw [ha, hd, hq]
  exact openRead_rotation D.chart e p.1 p.2 _ x.1 x.2 (fun i => hu _) (hv _) hanti

end Correction

end
end SigmaModel.LiftVelocity




