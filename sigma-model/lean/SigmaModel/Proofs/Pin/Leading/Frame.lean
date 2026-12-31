module

public import SigmaModel.Statements.Pin.Auxiliary
public import SigmaModel.Proofs.Lift.InverseSource.FrameInverse
public import SigmaModel.Proofs.Lift.Velocity.Columns
public import SigmaModel.Proofs.Lift.Velocity.Box
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-! PinTensorLeading, L4485–L4487. The two indices use the same local
chart multiplier as the scalar correction. -/

public section

namespace SigmaModel.PinLeading

open Bg LiftInverseSource LiftVelocity LiftFlat LiftFlatProof
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

@[expose] def commonPinSource (e : Sph n) (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (w : D.OutputCoord → ℝ) (z : D.InputCoord → ℝ) : D.InputCoord → ℝ :=
  let V := D.chart.outputAt e w
  let R := D.chart.commonFrame e V
  Rᵀ *ᵥ D.pinChartSource V S (R *ᵥ z)

/-- The coordinate expression of the full source transforms as a vector. -/
theorem inverse_frame (e : Sph n) (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (w : D.OutputCoord → ℝ) (z : D.InputCoord → ℝ)
    (J : ℕ) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hupper : D.upper = C)
    (hprec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (hw : w ∈ outputDomain D.chart e)
    (hW : HasPolynomialJets (D.chart.perturbation (D.chart.outputAt e w)))
    (hf : ∀ i, HasPolynomialJets (fun z => D.pinChartSource (D.chart.outputAt e w) S z i)) :
    let V := D.chart.outputAt e w
    let R := D.chart.commonFrame e V
    Rᵀ * D.pinChartInverse J V S z * R =
      Matrix.of (liftInverseVector (commonCovariance D e C w) (commonMean D e C w)
        (fun y => commonPerturbation D e (w,y)) (commonPinSource D e S w) J (Rᵀ *ᵥ z)) := by
  classical
  intro V R
  let P := liftGaussianCov (Real.log D.strength) C (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  have hR := commonFrame_orthogonal D.chart e V
    (fun x => lt_of_lt_of_le (by norm_num) (output_inner_nonneg D.chart e hw _))
  have hR₁ : Rᵀ * R = 1 := by
    ext i j
    have hh := congr_fun (congr_fun hR.1 i) j
    by_cases hij : i = j <;> simpa [Matrix.one_apply, R, hij] using hh
  have hR₂ : R * Rᵀ = 1 := by
    ext i j
    have hh := congr_fun (congr_fun hR.2 i) j
    by_cases hij : i = j <;> simpa [Matrix.one_apply, R, hij] using hh
  have hpos : P.PosDef :=
    (LiftGaussian.proof c C hc hcC (D.chart.precision V) (Real.log D.strength) (hprec V)).1
  have h := (LiftInverseFrame.proof P Rᵀ m (D.chart.perturbation V) (fun _ => 0)
    (D.pinChartSource V S) hpos
    (by simpa only [Matrix.transpose_transpose] using hR₁)
    (by simpa only [Matrix.transpose_transpose] using hR₂) hW
    (Bg.Homotopy.jets_const 0) hf J z).2
  have hcov : commonCovariance D e C w = Rᵀ * P * R :=
    covariance_conjugate _ _ _ R hR₁ hR₂
  have hmean : commonMean D e C w = Rᵀ *ᵥ m := by
    unfold commonMean liftGaussianMean
    rw [hcov]
    change -((Rᵀ * P * R) *ᵥ (Rᵀ *ᵥ D.chart.drift V)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      hR₂, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    change _ = Rᵀ *ᵥ -(P *ᵥ D.chart.drift V)
    rw [Matrix.mulVec_neg]
  rw [hcov, hmean]
  unfold LiftStepData.pinChartInverse
  rw [hupper]
  change Rᵀ * Matrix.of (liftInverseVector P m (D.chart.perturbation V)
    (D.pinChartSource V S) J z) * R = _
  rw [show commonPinSource D e S w = fun x => Rᵀ *ᵥ D.pinChartSource V S (R *ᵥ x) from rfl]
  rw [show (fun y => commonPerturbation D e (w, y)) =
    D.chart.perturbation V ∘ fun x => R *ᵥ x from rfl]
  simpa only [Matrix.transpose_transpose] using h.symm

/-- A site vector has Euclidean norm at most n times the coordinate sup norm. -/
theorem site_norm_le {I : Type} [Fintype I] (p : I × Fin n → ℝ) (i : I) :
    ‖coordinatesAt p i‖ ≤ n * ‖p‖ := by
  have he : coordinatesAt p i = LiftFlatScore.siteVector i p := by
    ext k
    simp [coordinatesAt]
  rw [he]
  exact ((LiftFlatScore.siteVector i).le_opNorm p).trans
    (mul_le_mul_of_nonneg_right (LiftFlatScore.siteVector_norm i) (norm_nonneg _))

/-- Readout data for the open differential at a point of the common box. -/
structure ReadData (e : Sph n) (p : D.CommonCoords) : Prop where
  hs : 0 < Real.log D.strength
  hg : 0 < spinNoise D.strength
  output : ∀ y, ‖spinNoise D.strength • coordinatesAt p.1 y‖ < 1
  input : ∀ x, ‖spinNoise D.strength • coordinatesAt p.2 x‖ < 1
  clip : ∀ x, ‖coordinatesAt p.2 x‖ ≤ Real.log D.strength ^ 60

/-- The readout is the open graph, and the recovered coordinates lie in the
same normal-coordinate fibre. -/
theorem read_open (e : Sph n) (p : D.CommonCoords) (h : ReadData D e p) :
    let V := D.chart.outputAt e p.1
    let R := D.chart.commonFrame e V
    let q := (D.commonRead e p).1
    (∀ x, -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n)) ∧
    (∀ x, (q x : Amb n) = D.chart.openRead V (R *ᵥ p.2) x) := by
  intro V R q
  let g := spinNoise D.strength
  have hsmall (x : (liftAux L D.strength).Grp 0) :
      |g| * ‖spinProj e (coordinatesAt p.1 (D.chart.parent x))‖ < 1 :=
    (mul_le_mul_of_nonneg_left (projection_norm e _) (abs_nonneg g)).trans_lt
      (by simpa [norm_smul, Real.norm_eq_abs] using h.output (D.chart.parent x))
  have hanti (x : (liftAux L D.strength).Grp 0) :
      -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) := by
    rw [show V = D.chart.outputAt e p.1 from rfl, output_graph _ _ _ _ (hsmall x).le]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      show inner ℝ (e : Amb n) (spinProj e (coordinatesAt p.1 (D.chart.parent x))) = 0 from
        ZonalWeighted.height_proj e _, real_inner_self_eq_norm_sq]
    simp only [show ‖(e : Amb n)‖ = 1 by simp, one_pow, mul_one, mul_zero, add_zero]
    exact (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)
  refine ⟨hanti, fun x => ?_⟩
  have hproj : ‖spinChartProject (V (D.chart.parent x)) (R *ᵥ p.2) x‖ ≤
      ‖coordinatesAt p.2 x‖ := by
    change ‖spinProj (V (D.chart.parent x)) (coordinatesAt (R *ᵥ p.2) x)‖ ≤ _
    rw [coordinatesAt_frame, rotation_proj e _ (hanti x)]
    exact ((ShortestRotation.proof n e (V (D.chart.parent x)) (hanti x)).1 _).trans_le
      (projection_norm e _)
  apply read_eq_openRead D.chart V _ x h.hs (hproj.trans (h.clip x))
  change |g| * ‖spinChartProject (V (D.chart.parent x)) (R *ᵥ p.2) x‖ ≤ 1
  exact (mul_le_mul_of_nonneg_left hproj (abs_nonneg _)).trans
    (by simpa [norm_smul, Real.norm_eq_abs, g] using (h.input x).le)

/-- Both tensor multipliers are site-diagonal in the common frame. -/
@[expose] def columnMatrix (e : Sph n) (p : D.CommonCoords) :
    Matrix (LiftLabel ((liftAux L D.strength).Grp 0) n) D.InputCoord ℝ :=
  open Classical in Matrix.of fun i j =>
    if i.1 = j.1 then columnFun D e i j.2 p else 0

theorem projected_coordinate_norm (e : Sph n) (p : D.CommonCoords)
    (h : ReadData D e p) :
    let V := (D.commonRead e p).2
    let q := (D.commonRead e p).1
    let R := D.chart.commonFrame e V
    ‖Rᵀ *ᵥ D.chart.coordinates q V‖ ≤ n * ‖p.2‖ := by
  classical
  intro V q R
  obtain ⟨hanti, hq⟩ := read_open D e p h
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hrot := coordinatesAt_frame_transpose D.chart e V (D.chart.coordinates q V) i.1
  have hp := coordinates_openRead D.chart V (R *ᵥ p.2) q hq h.hg.ne' i.1
  change ∀ x, -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) at hanti
  rw [hp, coordinatesAt_frame, rotation_proj e _ (hanti i.1),
    Tools.shortestRotation_reverse _ _ (hanti i.1)] at hrot
  have hn := (projection_norm e (coordinatesAt p.2 i.1)).trans (site_norm_le p.2 i.1)
  change ‖coordinatesAt (Rᵀ *ᵥ D.chart.coordinates q V) i.1 i.2‖ ≤ _
  rw [hrot]
  exact (PiLp.norm_apply_le _ i.2).trans hn

theorem tensor_columns (e : Sph n) (p : D.CommonCoords)
    (h : ReadData D e p) (J : ℕ) (S : PinSource ((liftAux L D.strength).Grp 1) n) :
    let V := (D.commonRead e p).2
    let q := (D.commonRead e p).1
    let R := D.chart.commonFrame e V
    let T := Rᵀ * D.pinChartInverse J V S (D.chart.coordinates q V) * R
    D.pinUncutTensor J q V S =
      spinNoise D.strength ^ 2 • (columnMatrix D e p * T * (columnMatrix D e p)ᵀ) := by
  classical
  intro V q R T
  let g := spinNoise D.strength
  let z := R *ᵥ p.2
  let v := D.chart.coordinates q V - z
  let U : Matrix (LiftLabel ((liftAux L D.strength).Grp 0) n) D.InputCoord ℝ :=
    Matrix.of fun a j => liftPlaneCoord a.2 (spinGenerator (q a.1)
      (fderiv ℝ (fun w => D.chart.openRead V w a.1) (D.chart.coordinates q V) (Pi.single j 1)))
  obtain ⟨hanti, hq⟩ := read_open D e p h
  have hv := coordinates_normal_shift D.chart V z q hq h.hg.ne'
  have hzv : D.chart.coordinates q V = z + v := by dsimp [v]; abel
  have hU : U = (-g) • (columnMatrix D e p * Rᵀ) := by
    ext a j
    have hrot := openRead_rotation D.chart e p.1 p.2 (Pi.single j 1) a.1 a.2
      (fun x => h.output _) (h.input a.1) hanti
    have hsmall : |g| * ‖spinProj e (coordinatesAt p.1 (D.chart.parent a.1))‖ < 1 :=
      (mul_le_mul_of_nonneg_left (projection_norm e _) (abs_nonneg g)).trans_lt
        (by simpa [norm_smul, Real.norm_eq_abs] using h.output (D.chart.parent a.1))
    have hpoint := (hq a.1).trans (openRead_frame D.chart e p.1 p.2 a.1 hsmall)
    dsimp only at hrot
    rw [← hpoint] at hrot
    have hneg (w : Amb n) :
        liftPlaneCoord a.2 (spinGenerator (q a.1) (-w)) =
          -liftPlaneCoord a.2 (spinGenerator (q a.1) w) := by
      simp [liftPlaneCoord, spinGenerator, spinMatrix]
      ring
    rw [hneg] at hrot
    change liftPlaneCoord a.2 (spinGenerator (q a.1)
      (fderiv ℝ (fun w => D.chart.openRead V w a.1) (D.chart.coordinates q V)
        (Pi.single j 1))) = _
    rw [hzv, openRead_fderiv_shift D.chart V z v hv]
    have hh : (Rᵀ *ᵥ Pi.single j (1 : ℝ)) = fun i => Rᵀ i j := by
      ext i
      simp [Matrix.mulVec_single, Matrix.col]
    change -(liftPlaneCoord a.2 (spinGenerator (q a.1)
      (fderiv ℝ (fun w => D.chart.openRead V w a.1) z (Pi.single j 1)))) =
      g * ∑ k : Fin n, columnFun D e a k p * (Rᵀ *ᵥ Pi.single j 1) (a.1,k) at hrot
    rw [hh] at hrot
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [columnMatrix, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change _ = -g * ∑ k : Fin n, _
    linarith only [hrot]
  change liftTensor U (D.pinChartInverse J V S (D.chart.coordinates q V)) = _
  rw [hU, liftTensor, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, neg_mul_neg]
  rw [← sq]
  congr 1
  dsimp only [T]
  simp only [Matrix.mul_assoc]

@[expose] def frozenColumns (e : Sph n) :
    Matrix (LiftLabel ((liftAux L D.strength).Grp 0) n) D.InputCoord ℝ :=
  open Classical in Matrix.of fun i j =>
    if i.1 = j.1 then columnConst e i.2 j.2 else 0

theorem column_product (e : Sph n) (p : D.CommonCoords)
    (T : Matrix D.InputCoord D.InputCoord ℝ)
    (x y : LiftLabel ((liftAux L D.strength).Grp 0) n) :
    (columnMatrix D e p * T * (columnMatrix D e p)ᵀ) x y =
      ∑ j : Fin n, ∑ k : Fin n,
        columnFun D e x j p * T (x.1,j) (y.1,k) * columnFun D e y k p := by
  classical
  have h (a : D.InputCoord) : (columnMatrix D e p * T) x a =
      ∑ j : Fin n, columnFun D e x j p * T (x.1,j) a := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [columnMatrix, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.transpose_apply, columnMatrix, Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (∑ k : Fin n, (columnMatrix D e p * T) x (y.1,k) * columnFun D e y k p) = _
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem frozen_product (e : Sph n) (T : Matrix D.InputCoord D.InputCoord ℝ)
    (x y : LiftLabel ((liftAux L D.strength).Grp 0) n) :
    (frozenColumns D e * T * (frozenColumns D e)ᵀ) x y =
      ∑ j : Fin n, ∑ k : Fin n,
        columnConst e x.2 j * T (x.1,j) (y.1,k) * columnConst e y.2 k := by
  have h0 {I : Type} (i : I) : coordinatesAt (0 : I × Fin n → ℝ) i = 0 := by
    ext j
    rfl
  have h : frozenColumns D e = columnMatrix D e 0 := by
    classical
    ext i j
    simp [frozenColumns, columnMatrix, columnConst, columnFun, h0]
  rw [h, column_product]
  simp [columnFun, columnConst, h0]

end

end SigmaModel.PinLeading
