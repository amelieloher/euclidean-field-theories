module

public import SigmaModel.Proofs.Pin.RotationSource.Setup

/-! Smooth local trace of the uncut kernel on the common comparison box, including
its boundary, for the physical derivative in L4423–L4427. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open Bg LiftSource LiftUncutSmoothProof
open Filter
open scoped RealInnerProductSpace Topology Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

def joint (q : Config (LiftSource.Fine D) n) (V : Config (LiftSource.Coarse D) n) :
    Config (JointSite D) n := Sum.elim q V

theorem BoxReady.positive_pair (H : BoxReady D) (e : Sph n) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) :
    let qV := D.commonRead e p
    (∀ Y, 0 < inner ℝ (e : Amb n) (qV.2 Y : Amb n)) ∧
      ∀ x, 0 < inner ℝ (qV.2 (D.chart.parent x) : Amb n) (qV.1 x : Amb n) := by
  intro qV
  have hV Y : 0 < inner ℝ (e : Amb n) (qV.2 Y : Amb n) := by
    change 0 < inner ℝ (e : Amb n) ((D.commonRead e p).2 Y : Amb n)
    rw [H.output_read e p hp]
    exact (graphPoint_unit_pos e (((H.coord_small hp).1 Y).trans (by norm_num))).2
  refine ⟨hV, fun x => ?_⟩
  let v := qV.2 (D.chart.parent x)
  have hv := hV (D.chart.parent x)
  have hq := H.input_read e p hp x
  rw [LiftFlatProof.commonPoint, ← H.output_read e p hp (D.chart.parent x)] at hq
  have hanti : -1 < inner ℝ (e : Amb n) (v : Amb n) := by linarith
  obtain ⟨hR,hRe,_⟩ := ShortestRotation.proof n e v hanti
  change 0 < inner ℝ (v : Amb n) (qV.1 x : Amb n)
  rw [show (qV.1 x : Amb n) =
    shortestRotation (e : Amb n) v
      (LiftFlatProof.graphPoint e (spinNoise D.strength • LiftFlat.coordinatesAt p.2 x)) from hq]
  let u := LiftFlatProof.graphPoint e (spinNoise D.strength • LiftFlat.coordinatesAt p.2 x)
  change 0 < inner ℝ (v : Amb n) (shortestRotation (e : Amb n) v u)
  rw [congrArg (fun w : Amb n => inner ℝ w (shortestRotation (e : Amb n) v u)) hRe.symm,
    (LinearMap.norm_map_iff_inner_map_map _).mp hR]
  exact (graphPoint_unit_pos e (((H.coord_small hp).2 x).trans (by norm_num))).2

theorem BoxReady.output_coord_norm (H : BoxReady D) (e : Sph n) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) :
    ‖ambientOutput D e (ambientConfig (joint (D.commonRead e p).1 (D.commonRead e p).2))‖ <
      LiftFlatScore.radius D := by
  have hpn := LiftVelocity.box_norm D H.ready.hs hp
  have hs := H.ready.hs
  have hlog := H.ready.log_ge
  have hwide : (n+1 : ℝ)*Real.log D.strength^55 < LiftFlatScore.radius D := by
    have hpow : Real.log D.strength^55 ≤ Real.log D.strength^58 :=
      pow_le_pow_right₀ hs (by decide)
    have hh := H.wide
    change (2*(n+1):ℝ)*Real.log D.strength^58 ≤ Real.log D.strength^60 at hh
    change _ < Real.log D.strength^60
    nlinarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ (n+1:ℝ) by positivity),
      hh, mul_pos (show 0 < (n+1:ℝ) by positivity) (pow_pos (by linarith) 58)]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_) hwide
  change |((spinNoise D.strength)⁻¹ • spinProj (e : Amb n)
    ((D.commonRead e p).2 i.1 : Amb n) : Amb n) i.2| ≤ _
  rw [H.output_read e p hp]
  have hproj : spinProj (e : Amb n)
      (LiftFlatProof.graphPoint e (spinNoise D.strength • LiftFlat.coordinatesAt p.1 i.1)) =
    spinNoise D.strength • spinProj (e : Amb n) (LiftFlat.coordinatesAt p.1 i.1) := by
    rw [LiftFlatProof.graphPoint, ← LiftFlatScore.projection_apply, map_add, map_smul,
      show LiftFlatScore.projection e e = 0 by simp [LiftFlatScore.projection_apply, spinProj],
      smul_zero, zero_add, LiftFlatScore.projection_apply]
    rw [show spinProj (e : Amb n) (spinProj e (spinNoise D.strength •
        LiftFlat.coordinatesAt p.1 i.1)) =
        spinProj e (spinNoise D.strength • LiftFlat.coordinatesAt p.1 i.1) by
      let u := spinNoise D.strength • LiftFlat.coordinatesAt p.1 i.1
      change spinProj e u - inner ℝ (e : Amb n) (spinProj e u) • (e : Amb n) = spinProj e u
      rw [show inner ℝ (e : Amb n) (spinProj e u) = 0 from Bg.ZonalWeighted.height_proj e u,
        zero_smul, sub_zero]]
    exact Bg.ZonalWeighted.proj_smul _ _ _
  rw [hproj, smul_smul, inv_mul_cancel₀ H.noise_pos.ne', one_smul]
  refine (PiLp.norm_apply_le _ _).trans ((LiftFlatProof.projection_norm e _).trans ?_)
  have he : LiftFlat.coordinatesAt p.1 i.1 = LiftFlatScore.siteVector i.1 p.1 := by
    ext j
    simp [LiftFlat.coordinatesAt, LiftFlatScore.siteVector_apply]
  rw [he]
  exact ((LiftFlatScore.siteVector i.1).le_opNorm p.1).trans
    (mul_le_mul ((LiftFlatScore.siteVector_norm i.1).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      ((norm_fst_le p).trans hpn) (norm_nonneg _) (by positivity))

/-- The local extension of the uncut kernel works throughout the common box,
even if a coordinate vector lies on its boundary. -/
theorem ambient_smooth (H : BoxReady D) (hn : 3 ≤ n)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (p : D.CommonCoords) (hp : p ∈ D.commonBox 55)
    (x : FineLabel D) (α : CoarseLabel D) :
    let v := joint (D.commonRead e p).1 (D.commonRead e p).2
    ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e x α) (ambientConfig v) := by
  intro v
  obtain ⟨hV,hq⟩ := H.positive_pair e p hp
  obtain ⟨hu,hv⟩ := positive_physical D e v hV hq
  have hcoord := ambientCoords_smooth D e v hV
  have hvel := velocity_smooth hn φ A F σpoly Bpoly d c C hc hcC Cjet D H.ready hl hupper
    hspec e α (ambientCoords D e (ambientConfig v)) (H.output_coord_norm e p hp)
  have hcomp := hvel.comp (ambientConfig v) hcoord
  have hcol j := ambientColumn_smooth D e x j v
    (by rw [real_inner_comm]; exact lt_trans (by norm_num) (hV _))
    (hu _) (hv _)
  unfold ambientUncut
  exact contDiffAt_const.add (contDiffAt_const.mul
    (ContDiffAt.sum fun j _ => (hcol j).mul (contDiffAt_pi.mp hcomp (x.1,j))))

end

end SigmaModel.PinRotationSource
