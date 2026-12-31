module

public import SigmaModel.Proofs.Pin.RotationSource.Derivative

/-! The scaled physical velocity in its local input and parent contributions
(L4413–L4423). -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open LiftSource Bg ContinuousLinearMap
open scoped RealInnerProductSpace Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

def fineMultiplierValue (e : Sph n) (x : LiftSource.Fine D) (τ : RotPlane n) (j : Fin n)
    (parent : Bool) (p : D.CommonCoords) : ℝ :=
  localScalar (inputMultiplier τ j parent) e
    (spinNoise D.strength • (args D p ∘ selectFine D x))

def coarseMultiplierValue (e : Sph n) (Y : LiftSource.Coarse D) (τ : RotPlane n) (j : Fin n)
    (p : D.CommonCoords) : ℝ :=
  localScalar (outputMultiplier τ j) e (spinNoise D.strength • (args D p ∘ selectCoarse D Y))

theorem fineMultiplier_eq (e : Sph n) (x : LiftSource.Fine D) (τ : RotPlane n) (j : Fin n)
    (parent : Bool) (p : D.CommonCoords) :
    fineMultiplierValue e x τ j parent p =
      inputMultiplier τ j parent (e, spinNoise D.strength •
        LiftFlat.coordinatesAt p.1 (D.chart.parent x),
        spinNoise D.strength • LiftFlat.coordinatesAt p.2 x) := by
  unfold fineMultiplierValue
  rw [localScalar_eq]
  congr 2

theorem coarseMultiplier_eq (e : Sph n) (Y : LiftSource.Coarse D) (τ : RotPlane n) (j : Fin n)
    (p : D.CommonCoords) :
    coarseMultiplierValue e Y τ j p =
      outputMultiplier τ j (e, spinNoise D.strength • LiftFlat.coordinatesAt p.1 Y, 0) := by
  unfold coarseMultiplierValue
  rw [localScalar_eq]
  have he : (WithLp.toLp 2 (fun j : Fin n =>
      (spinNoise D.strength • (args D p ∘ selectCoarse D Y)) (Sum.inl j)) : Amb n) =
      spinNoise D.strength • LiftFlat.coordinatesAt p.1 Y := by
    ext k
    simp [args, selectCoarse, LiftFlat.coordinatesAt]
  rw [he]
  rfl

/-- Multiplication by the noise cancels the inverse differential factor. -/
theorem scaled_inverseDifferential (e : Sph n) {g : ℝ} (hg : g ≠ 0)
    (q v : Amb n × Amb n) (hq : -1 < inner ℝ q.1 (e : Amb n)) :
    g • (↑(Tools.jointGraphInverseDifferential e g q v).2 : Amb n) =
      fderiv ℝ inverseRead (e,q) (0,v) := by
  rw [inverseRead_deriv e q v hq]
  simp [Tools.jointGraphInverseDifferential, smul_smul, mul_inv_cancel₀ hg]

theorem scaled_coord_input (H : BoxReady D) (e : Sph n) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) (τ : RotPlane n)
    (P : LiftSource.Fine D → ℝ) (B : LiftSource.Coarse D → ℝ) (i : D.InputCoord) :
    spinNoise D.strength *
      (coordField e (spinNoise D.strength) D.chart.parent (planeGenerator τ) P B p).2 i =
      P i.1 * fineMultiplierValue e i.1 τ i.2 false p +
        B (D.chart.parent i.1) * fineMultiplierValue e i.1 τ i.2 true p := by
  let qV := D.commonRead e p
  let Y := D.chart.parent i.1
  let q : Amb n × Amb n := (qV.2 Y, qV.1 i.1)
  let A := planeGenerator τ
  let v := (B Y • A q.1, P i.1 • A q.2)
  have he := (graphRead_germ D e p H.ready.hs H.wide H.small (H.box58 hp)).eq_of_nhds
  have hpos := (H.positive_pair e p hp).1 Y
  have hh : -1 < inner ℝ q.1 (e : Amb n) := by
    rw [real_inner_comm]
    exact lt_trans (by norm_num) hpos
  have hd := scaled_inverseDifferential e H.noise_pos.ne' q v hh
  have hcoord := congrArg (fun z : Amb n => z i.2) hd
  have hvel : spinNoise D.strength *
      (coordField e (spinNoise D.strength) D.chart.parent A P B p).2 i =
      (fderiv ℝ inverseRead (e,q) (0,v)) i.2 := by
    unfold coordField
    rw [he]
    exact hcoord
  rw [hvel, fineMultiplier_eq, fineMultiplier_eq]
  unfold inputMultiplier
  dsimp only
  rw [← H.output_read e p hp Y, ← H.input_read e p hp i.1]
  change (fderiv ℝ inverseRead (e,q) (0,v)) i.2 =
    P i.1 * (fderiv ℝ inverseRead (e,q) (0,0,A q.2)) i.2 +
      B Y * (fderiv ℝ inverseRead (e,q) (0,A q.1,0)) i.2
  have hv : ((0 : Amb n),v) = P i.1 • ((0 : Amb n), (0 : Amb n), A q.2) +
      B Y • ((0 : Amb n), A q.1, (0 : Amb n)) := by
    simp [v]
  rw [hv, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  rfl

theorem scaled_coord_output (H : BoxReady D) (e : Sph n) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) (τ : RotPlane n)
    (P : LiftSource.Fine D → ℝ) (B : LiftSource.Coarse D → ℝ) (i : D.OutputCoord) :
    spinNoise D.strength *
      (coordField e (spinNoise D.strength) D.chart.parent (planeGenerator τ) P B p).1 i =
      B i.1 * coarseMultiplierValue e i.1 τ i.2 p := by
  unfold coordField physicalField
  rw [(graphRead_germ D e p H.ready.hs H.wide H.small (H.box58 hp)).eq_of_nhds,
    coarseMultiplier_eq, outputMultiplier, ← H.output_read e p hp i.1]
  simp only [SpinOutput.project_coe, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul,
    Bg.ZonalWeighted.proj_smul]
  rw [mul_inv_cancel_left₀ H.noise_pos.ne']
  rfl

open Classical in
theorem scaled_direction_input (H : BoxReady D) (e : Sph n) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) (α : CoarseLabel D) (i : D.InputCoord) :
    args D (scaledDirection e α p) (Sum.inl i) =
      (∑ τ : RotPlane n, D.uncut (D.commonRead e p).1 (D.commonRead e p).2 (i.1,τ) α *
        fineMultiplierValue e i.1 τ i.2 false p) +
        if D.chart.parent i.1 = α.1 then fineMultiplierValue e i.1 α.2 i.2 true p else 0 := by
  classical
  change spinNoise D.strength * (((∑ b : FineLabel D,
    D.uncut (D.commonRead e p).1 (D.commonRead e p).2 b α • fineDirection e b p) +
    coarseDirection e α p).2 i) = _
  simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
    mul_add, Finset.mul_sum]
  change (∑ b : FineLabel D, spinNoise D.strength *
    (D.uncut (D.commonRead e p).1 (D.commonRead e p).2 b α *
      (fineDirection e b p).2 i)) + spinNoise D.strength * (coarseDirection e α p).2 i = _
  simp_rw [show ∀ b : FineLabel D,
    spinNoise D.strength * (D.uncut (D.commonRead e p).1 (D.commonRead e p).2 b α *
      (fineDirection e b p).2 i) =
      D.uncut (D.commonRead e p).1 (D.commonRead e p).2 b α *
        (spinNoise D.strength * (fineDirection e b p).2 i) from fun b => by ring,
    fineDirection, coarseDirection, scaled_coord_input H e p hp]
  simp only [Pi.zero_apply, zero_mul, add_zero, zero_add]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · simp [Pi.single_apply]
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro τ _
    simp [Ne.symm hy]
  · simp

open Classical in
theorem scaled_direction_output (H : BoxReady D) (e : Sph n) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) (α : CoarseLabel D) (i : D.OutputCoord) :
    args D (scaledDirection e α p) (Sum.inr i) =
      if i.1 = α.1 then coarseMultiplierValue e i.1 α.2 i.2 p else 0 := by
  classical
  change spinNoise D.strength * (((∑ b : FineLabel D,
    D.uncut (D.commonRead e p).1 (D.commonRead e p).2 b α • fineDirection e b p) +
    coarseDirection e α p).1 i) = _
  simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
    mul_add, Finset.mul_sum]
  change (∑ b : FineLabel D, spinNoise D.strength *
    (D.uncut (D.commonRead e p).1 (D.commonRead e p).2 b α *
      (fineDirection e b p).1 i)) + spinNoise D.strength * (coarseDirection e α p).1 i = _
  simp_rw [show ∀ b : FineLabel D,
    spinNoise D.strength * (D.uncut (D.commonRead e p).1 (D.commonRead e p).2 b α *
      (fineDirection e b p).1 i) =
      D.uncut (D.commonRead e p).1 (D.commonRead e p).2 b α *
        (spinNoise D.strength * (fineDirection e b p).1 i) from fun b => by ring,
    fineDirection, coarseDirection, scaled_coord_output H e p hp]
  simp [Pi.single_apply]

end

end SigmaModel.PinRotationSource
