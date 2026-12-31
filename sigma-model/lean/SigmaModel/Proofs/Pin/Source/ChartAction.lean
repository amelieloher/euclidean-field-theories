module

public import SigmaModel.Statements.Pin.Auxiliary
public import SigmaModel.Proofs.Lift.Velocity.Columns
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import SigmaModel.Proofs.Cost.FixedRotation.RotationAlgebra
import SigmaModel.Proofs.Lift.UncutEquivariance.ScoreAlgebra

/-! PinSourceAffine, L4407–L4410 and L4430–L4434: the local multiplier
converting a rotation coefficient into a common-frame coordinate velocity. -/

public section

open scoped Matrix RealInnerProductSpace
open ContinuousLinearMap

namespace SigmaModel.PinSourceChart

open Bg LiftFlatProof LiftFlat LiftVelocity
open LiftFlatScore (JetAt)

noncomputable section

variable {n : ℕ}

abbrev Triple (n : ℕ) := Amb n × (Amb n × Amb n)

/-- The unscaled chart velocity multiplier of a single rotation plane. -/
@[expose] def actionCoeff (p : Triple n) (τ : RotPlane n) (i : Fin n) : ℝ :=
  let v := LiftFlatProof.graphPoint p.1 p.2.1
  (shortestRotation v p.1 (spinProj v (planeGenerator τ (commonPoint p)))) i

private theorem graph_smooth (e : Sph n) {u v : Amb n} (hu : ‖u‖ < 1) :
    ContDiffAt ℝ (⊤ : ENat) (fun p : Triple n => LiftFlatProof.graphPoint p.1 p.2.1) (e, u, v) := by
  let P : Triple n → Amb n := fun p => spinProj p.1 p.2.1
  have hP : ContDiff ℝ (⊤ : ENat) P :=
    contDiff_snd.fst.sub ((contDiff_fst.inner ℝ contDiff_snd.fst).smul contDiff_fst)
  have hr : ContDiff ℝ (⊤ : ENat) (fun p => 1 - ‖P p‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact contDiff_const.sub (hP.inner ℝ hP)
  have hpos : 0 < 1 - ‖P (e, u, v)‖ ^ 2 := by
    have h := (LiftFlatProof.projection_norm e u).trans_lt hu
    change 0 < 1 - ‖spinProj e u‖ ^ 2
    nlinarith [norm_nonneg (spinProj (e : Amb n) u)]
  exact ((hr.contDiffAt.sqrt hpos.ne').smul contDiffAt_fst).add hP.contDiffAt

private theorem graph_inner (e : Sph n) (u : Amb n) :
    inner ℝ (LiftFlatProof.graphPoint e u) (e : Amb n) = Real.sqrt (1 - ‖spinProj e u‖ ^ 2) := by
  rw [real_inner_comm]
  simp only [LiftFlatProof.graphPoint, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
  rw [show inner ℝ (e : Amb n) (spinProj e u) = 0 from ZonalWeighted.height_proj e u,
    add_zero]

private theorem actionCoeff_smooth (e : Sph n) {u v : Amb n}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (τ : RotPlane n) (i : Fin n) :
    ContDiffAt ℝ 2 (fun p => actionCoeff p τ i) (e, u, v) := by
  let p : Triple n := (e, u, v)
  let G : Triple n → Amb n := fun p => LiftFlatProof.graphPoint p.1 p.2.1
  let R : Triple n → Amb n →L[ℝ] Amb n := fun p => shortestRotation (G p) p.1
  let W : Triple n → Amb n := fun p => planeGenerator τ (commonPoint p)
  have hG : ContDiffAt ℝ (⊤ : ENat) G p := graph_smooth e hu
  have hW : ContDiffAt ℝ (⊤ : ENat) W p :=
    (planeGenerator τ).contDiff.contDiffAt.comp p (commonPoint_contDiffAt e hu hv)
  have hpr : ContDiffAt ℝ (⊤ : ENat) (fun q => spinProj (G q) (W q)) p :=
    hW.sub ((hG.inner ℝ hW).smul hG)
  have hn : -1 < inner ℝ (G p) p.1 := by
    change -1 < inner ℝ (LiftFlatProof.graphPoint e u) (e : Amb n)
    rw [graph_inner]
    linarith [Real.sqrt_nonneg (1 - ‖spinProj (e : Amb n) u‖ ^ 2)]
  have hR : ContDiffAt ℝ (⊤ : ENat) R p := by
    let U : Set (Amb n × Amb n) := {q | -1 < inner ℝ q.1 q.2}
    have ho : IsOpen U := isOpen_lt continuous_const (continuous_fst.inner continuous_snd)
    have h := (ShortestRotationSmooth.proof n (G p, p.1) hn).contDiffAt
      (ho.mem_nhds hn)
    exact h.comp p (hG.prodMk contDiffAt_fst)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p
    (hR.clm_apply hpr)).of_le (by simp)

/-- The multiplier has a common bound on its derivatives through order two,
uniform over the pole and the plane labels. -/
theorem actionCoeff_jets (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (e : Sph n) (u v : Amb n),
      ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 → ∀ τ i,
      LiftFlatScore.JetAt 2 (fun p => actionCoeff p τ i) (e, u, v) B := by
  classical
  let S := Metric.sphere (0 : Amb n) 1 ×ˢ
    (Metric.closedBall (0 : Amb n) (1 / 2) ×ˢ Metric.closedBall (0 : Amb n) (1 / 2))
  have hS : IsCompact S := (isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hcd (k : RotPlane n × Fin n) : ∀ p ∈ S,
      ContDiffAt ℝ 2 (fun q => actionCoeff q k.1 k.2) p := by
    intro p hp
    apply actionCoeff_smooth ⟨p.1, hp.1⟩
    · have hu : ‖p.2.1‖ ≤ 1 / 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1
      exact hu.trans_lt (by norm_num)
    · have hv : ‖p.2.2‖ ≤ 1 / 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.2
      exact hv.trans_lt (by norm_num)
  choose B hB hjet using fun k => LiftFlatScore.JetAt.compact hS (hcd k)
  refine ⟨1 + ∑ k, B k, le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => by linarith [hB k]), ?_⟩
  intro e u v hu hv τ i
  have hp : ((e : Amb n), u, v) ∈ S :=
    ⟨e.property, by simpa [Metric.mem_closedBall, dist_zero_right] using hu,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩
  exact (hjet (τ,i) _ hp).mono
    ((Finset.single_le_sum (fun k _ => (zero_le_one.trans (hB k)))
      (Finset.mem_univ (τ,i))).trans (le_add_of_nonneg_left zero_le_one))

/-- In one common chart the transpose frame and tangent projection are sitewise. -/
theorem chartSource_eq {L : ℕ} [NeZero L] (D : LiftStepData n L)
    (e : Sph n) (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (p : D.CommonCoords) (hs : 0 < Real.log D.strength)
    (hu : ∀ x, ‖spinNoise D.strength • coordinatesAt p.1 (D.chart.parent x)‖ ≤ 1 / 4)
    (hv : ∀ x, ‖spinNoise D.strength • coordinatesAt p.2 x‖ ≤ 1 / 4)
    (hc : ∀ x, ‖coordinatesAt p.2 x‖ ≤ Real.log D.strength ^ 60)
    (a : D.InputCoord) :
    let V := D.chart.outputAt e p.1
    let R := D.chart.commonFrame e V
    let q := D.chart.read V (R *ᵥ p.2)
    let F := pinSource D.uncut q V S
    let g := spinNoise D.strength
    (Rᵀ *ᵥ D.pinChartSource V S (R *ᵥ p.2)) a =
      g⁻¹ * ∑ τ : RotPlane n,
        actionCoeff (e, g • coordinatesAt p.1 (D.chart.parent a.1),
          g • coordinatesAt p.2 a.1) τ a.2 * F (a.1, τ) := by
  classical
  dsimp only
  let V := D.chart.outputAt e p.1
  let R := D.chart.commonFrame e V
  let q := D.chart.read V (R *ᵥ p.2)
  let F := pinSource D.uncut q V S
  let g := spinNoise D.strength
  let x := a.1
  let v := V (D.chart.parent x)
  let z := D.pinChartSource V S (R *ᵥ p.2)
  have hcoord : coordinatesAt z x =
      g⁻¹ • spinProj v (liftGenerator F x (q x)) := rfl
  have hsmall (w : Amb n) (hw : ‖g • w‖ ≤ 1 / 4) :
      |g| * ‖spinProj e w‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs] at hw
    exact (mul_le_mul_of_nonneg_left (LiftFlatProof.projection_norm e _) (abs_nonneg g)).trans hw
  have hU := hsmall _ (hu x)
  have hZ := hsmall _ (hv x)
  have hq : (q x : Amb n) = commonPoint (e, g • coordinatesAt p.1 (D.chart.parent x),
      g • coordinatesAt p.2 x) := by
    rw [Tools.commonPoint_eq_flatGraph e g _ _ hU hZ]
    exact Tools.read_eq_flatGraph D.chart e p.1 p.2 x hs
      ((LiftFlatProof.projection_norm e _).trans (hc x)) hU hZ
  have hv' : (v : Amb n) =
      LiftFlatProof.graphPoint e (g • coordinatesAt p.1 (D.chart.parent x)) := by
    rw [LiftFlatProof.graphPoint, ZonalWeighted.proj_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    exact output_graph D.chart e p.1 (D.chart.parent x) (hU.trans (by norm_num))
  have he : (Rᵀ *ᵥ z) a = (shortestRotation v e (coordinatesAt z x)) a.2 := by
    exact congrArg (fun w : Amb n => w a.2) (coordinatesAt_frame_transpose D.chart e V z x)
  change (Rᵀ *ᵥ z) a = _
  rw [he, hcoord, map_smul]
  let P := (ContinuousLinearMap.id ℝ (Amb n)) - (innerSL ℝ (v : Amb n)).smulRight (v : Amb n)
  have hP (w : Amb n) : P w = spinProj v w := rfl
  rw [← hP]
  simp only [liftGenerator, sum_apply, smul_apply, map_sum, map_smul]
  change g⁻¹ * _ = _
  congr 1
  change ((∑ τ : RotPlane n, F (x, τ) •
    shortestRotation v e (P (planeGenerator τ (q x)))) : Amb n) a.2 =
      ∑ τ : RotPlane n, actionCoeff _ τ a.2 * F (x, τ)
  rw [show ((∑ τ : RotPlane n, F (x, τ) •
    shortestRotation v e (P (planeGenerator τ (q x)))) : Amb n) a.2 =
      ∑ τ : RotPlane n, F (x, τ) * (shortestRotation v e (P (planeGenerator τ (q x)))) a.2
        by simp]
  apply Finset.sum_congr rfl
  intro τ _
  rw [hP, hq, hv']
  simp only [actionCoeff, mul_comm]
  rfl

/-- First-order expansion of the local chart multiplier, with a quadratic error. -/
theorem actionCoeff_taylor (e : Sph n) (τ : RotPlane n) (i : Fin n)
    {B : ℝ} (hB : 1 ≤ B)
    (hjet : ∀ u v : Amb n, ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 →
      LiftFlatScore.JetAt 2 (fun p => actionCoeff p τ i) (e, u, v) B)
    (u v : Amb n) (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    let f := fun p => actionCoeff p τ i
    let a : Triple n := (e, 0, 0)
    let w : Triple n := (0, u, v)
    |f a| ≤ B ∧ ‖fderiv ℝ f a‖ ≤ B ∧ |f (e, u, v)| ≤ B ∧
      |f (e, u, v) - f a - fderiv ℝ f a w| ≤ B * (max ‖u‖ ‖v‖) ^ 2 := by
  dsimp only
  let f := fun p => actionCoeff p τ i
  let a : Triple n := (e, 0, 0)
  let w : Triple n := (0, u, v)
  let T : ℝ →L[ℝ] Triple n := (1 : ℝ →L[ℝ] ℝ).smulRight w
  let F := fun t : ℝ => f (a + T t)
  have hT : ∀ t : ℝ, T t = t • w := by
    intro t
    simp [T]
  have hn : ‖T‖ ≤ max ‖u‖ ‖v‖ := by
    apply opNorm_le_bound _ (le_trans (norm_nonneg u) (le_max_left _ _))
    intro t
    rw [hT, norm_smul]
    change ‖t‖ * max ‖(0 : Amb n)‖ (max ‖u‖ ‖v‖) ≤ _
    rw [norm_zero, max_eq_right (le_trans (norm_nonneg u) (le_max_left _ _)), mul_comm]
  have ha : ∀ t : ℝ, a + T t = ((e : Amb n), t • u, t • v) := by
    intro t
    rw [hT]
    simp [a, w, Prod.smul_mk]
  have hJ (t : ℝ) (ht : ‖t‖ ≤ 1) : LiftFlatScore.JetAt 2 f (a + T t) B := by
    rw [ha]
    apply hjet <;> rw [norm_smul]
    · exact (mul_le_of_le_one_left (norm_nonneg u) ht).trans hu
    · exact (mul_le_of_le_one_left (norm_nonneg v) ht).trans hv
  have hf (t : ℝ) (ht : t ∈ Metric.closedBall (0 : ℝ) 1) :
      ContDiffAt ℝ 2 F t ∧
        ‖iteratedFDeriv ℝ 2 F t‖ ≤ B * (max ‖u‖ ‖v‖) ^ 2 := by
    have ht' : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
    have h := hJ t ht'
    refine ⟨h.smooth.comp t ((contDiff_const.add T.contDiff).contDiffAt), ?_⟩
    exact (norm_jet_affine T a t 2 h.smooth).trans
      (mul_le_mul (h.norm_le 2 le_rfl)
        (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity) (by linarith))
  have h0 := hjet 0 0 (by simp) (by simp)
  have h1 := hjet u v hu hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [f, a, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0.norm_le 0 (by omega)
  · simpa only [f, a, norm_iteratedFDeriv_one] using h0.norm_le 1 (by omega)
  · simpa only [f, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h1.norm_le 0 (by omega)
  have hder : fderiv ℝ F 0 1 = fderiv ℝ f a w := by
    have hd := h0.smooth.differentiableAt (by norm_num)
    have hd' : HasFDerivAt f (fderiv ℝ f a) (a + T 0) := by
      simpa only [map_zero, add_zero] using hd.hasFDerivAt
    have hcomp := hd'.comp 0 (T.hasFDerivAt.const_add a)
    change fderiv ℝ (f ∘ fun t => a + T t) 0 1 = _
    rw [hcomp.fderiv, comp_apply, hT, one_smul]
  have hrem := affine_remainder_jet (f := F) (R := 1) le_rfl
    (A := B * (max ‖u‖ ‖v‖) ^ 2) (by positivity) hf
    (x := 1) (by simp)
  have hb := hrem.norm_le 0 (by omega)
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hder, show F 1 = f (e, u, v) by
    simp [F, ha], show F 0 = f a by simp [F], one_pow, mul_one] using hb

/-- At a constant spin the multiplier acts by ordinary tangent projection. -/
theorem actionCoeff_zero (e : Sph n) (τ : RotPlane n) (i : Fin n) :
    actionCoeff (e, 0, 0) τ i = spinProj e (planeGenerator τ e) i := by
  have he : LiftFlatProof.graphPoint (e : Amb n) 0 = e := by
    simp [LiftFlatProof.graphPoint, spinProj]
  unfold actionCoeff commonPoint
  dsimp only
  rw [he, Shortest.rotation_self]
  rfl


/-- A predicted vertical generator annihilates the constant spin, as in L4430. -/
theorem vertical_base_zero {X Y : Type} [Fintype X] [Fintype Y]
    (P : X → Y → ℝ) (e : Sph n) (A : LiftLabel Y n → ℝ) (x : X) (i : Fin n) :
    ∑ τ : RotPlane n, actionCoeff (e, 0, 0) τ i *
      (liftPlaneKernel P *ᵥ pinVertical (fun _ => e) A) (x, τ) = 0 := by
  classical
  let U := liftPlaneKernel P *ᵥ pinVertical (fun _ => e) A
  have h : liftGenerator U x (e : Amb n) = 0 := by
    rw [LiftUncut.generator_pred]
    simp only [sum_apply, smul_apply]
    apply Finset.sum_eq_zero
    intro y _
    rw [show liftGenerator (pinVertical (fun _ => e) A) y (e : Amb n) = 0 from
      (CostFixedRotation.vertical_properties (fun _ => e) A y).1, smul_zero]
  let Q := (ContinuousLinearMap.id ℝ (Amb n)) - (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)
  have he (z : Amb n) : Q z = spinProj e z := rfl
  have h' : Q (liftGenerator U x e) = 0 := by rw [h, map_zero]
  change ∑ τ : RotPlane n, actionCoeff (e, 0, 0) τ i * U (x, τ) = 0
  calc
    _ = (Q (liftGenerator U x e)) i := by
      rw [liftGenerator, sum_apply, map_sum]
      simp only [smul_apply, map_smul]
      change _ = ((∑ τ : RotPlane n, U (x, τ) • Q (planeGenerator τ e)) : Amb n) i
      rw [show ((∑ τ : RotPlane n, U (x, τ) • Q (planeGenerator τ e)) : Amb n) i =
        ∑ τ : RotPlane n, U (x, τ) * (Q (planeGenerator τ e)) i by simp]
      apply Finset.sum_congr rfl
      intro τ _
      rw [actionCoeff_zero, he, mul_comm]
    _ = 0 := by rw [h']; rfl

end

end SigmaModel.PinSourceChart
