module

public import SigmaModel.Proofs.Pin.RotationSource.LocalAffine
public import SigmaModel.Proofs.Lift.SourceExpansion.StepChart
public import SigmaModel.Proofs.Lift.Uncut.Extension
public import SigmaModel.Proofs.Pin.RotationSource.SourceAlgebra

/-! The common chart and physical differentiation of its readout, L4413–L4427. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open Bg LiftSource LiftUncutSmoothProof
open scoped RealInnerProductSpace Matrix
open Filter

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

/-- The geometric scale assumptions shared by the local models. -/
structure BoxReady : Prop where
  ready : ChartReady D
  wide : sourceRadius D ≤ Real.log D.strength ^ 60
  small : |spinNoise D.strength| * sourceRadius D ≤ 1/64

theorem box_threshold (n : ℕ) :
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧ ∀ L [NeZero L] (D : LiftStepData n L),
      b₀ ≤ D.strength → BoxReady D := by
  obtain ⟨B,hB,hf⟩ := LiftFlat.flat_threshold n
  obtain ⟨C,hC,hc⟩ := LiftFlatScore.chart_threshold n
  refine ⟨max (max B C) (Real.exp 3), hB.trans_le
    ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L _ D hb
  have h := hf D.strength ((le_max_left _ _).trans ((le_max_left _ _).trans hb))
  have hc' := hc D.strength ((le_max_right _ _).trans ((le_max_left _ _).trans hb))
  have hb' := (le_max_right _ _).trans hb
  have hlog := Real.log_le_log (Real.exp_pos 3) hb'
  rw [Real.log_exp] at hlog
  exact ⟨⟨(Real.exp_pos 3).trans_le hb', hlog, hc'.2⟩, h.2.2.1, h.2.2.2⟩

namespace BoxReady

variable {D} (H : BoxReady D)

include H

omit [NeZero L] in
theorem noise_pos : 0 < spinNoise D.strength := LiftUncutSmoothProof.noise_pos H.ready

omit [NeZero L] in
theorem noise_le_one : spinNoise D.strength ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr H.ready.hb)

omit [NeZero L] in
theorem local_small : spinNoise D.strength * Real.log D.strength ^ 55 ≤
    (2 * (n + 1 : ℝ))⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (by positivity : 0 < 2 * (n + 1 : ℝ))).2
  have hh : (2 * (n + 1 : ℝ)) * Real.log D.strength ^ 55 ≤ sourceRadius D :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.ready.hs (by decide)) (by positivity)
  have hs := mul_le_mul_of_nonneg_left hh H.noise_pos.le
  have hs' := H.small
  rw [abs_of_pos H.noise_pos] at hs'
  nlinarith only [hs, hs']

theorem box58 {p : D.CommonCoords} (hp : p ∈ D.commonBox 55) : p ∈ D.commonBox 58 := by
  refine ⟨hp.1, hp.2.trans ?_⟩
  rw [show (55 : ℝ) = (55 : ℕ) by norm_num, show (58 : ℝ) = (58 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  exact pow_le_pow_right₀ H.ready.hs (by decide)

/-- All local unscaled coordinate vectors are in the small graph domain. -/
theorem coord_small {p : D.CommonCoords} (hp : p ∈ D.commonBox 55) :
    (∀ Y : LiftSource.Coarse D, ‖spinNoise D.strength • LiftFlat.coordinatesAt p.1 Y‖ < 1/2) ∧
    (∀ x : LiftSource.Fine D, ‖spinNoise D.strength • LiftFlat.coordinatesAt p.2 x‖ < 1/2) := by
  have hpn := LiftVelocity.box_norm D H.ready.hs hp
  have hR : (n : ℝ) * Real.log D.strength ^ 55 ≤ sourceRadius D := by
    have hh := pow_le_pow_right₀ H.ready.hs (by decide : 55 ≤ 58)
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n),
      pow_nonneg (by linarith [H.ready.hs] : 0 ≤ Real.log D.strength) 58]
  have hsite {I : Type} [Fintype I] (v : I × Fin n → ℝ) (i : I)
      (hv : ‖v‖ ≤ Real.log D.strength ^ 55) :
      ‖spinNoise D.strength • LiftFlat.coordinatesAt v i‖ < 1/2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have he : LiftFlat.coordinatesAt v i = LiftFlatScore.siteVector i v := by
      ext j
      simp [LiftFlat.coordinatesAt, LiftFlatScore.siteVector_apply]
    rw [he]
    refine ((mul_le_mul_of_nonneg_left
      (((LiftFlatScore.siteVector i).le_opNorm v).trans
        (mul_le_mul (LiftFlatScore.siteVector_norm i) hv (norm_nonneg _) (Nat.cast_nonneg _)))
      (abs_nonneg _)).trans ((mul_le_mul_of_nonneg_left hR (abs_nonneg _)).trans
      H.small)).trans_lt (by norm_num)
  exact ⟨fun Y => hsite p.1 Y ((norm_fst_le p).trans hpn),
    fun x => hsite p.2 x ((norm_snd_le p).trans hpn)⟩

theorem output_read (e : Sph n) (p : D.CommonCoords) (hp : p ∈ D.commonBox 55)
    (Y : LiftSource.Coarse D) :
    ((D.commonRead e p).2 Y : Amb n) =
      LiftFlatProof.graphPoint e (spinNoise D.strength • LiftFlat.coordinatesAt p.1 Y) := by
  have h' := (H.coord_small hp).1 Y
  rw [norm_smul, Real.norm_eq_abs] at h'
  have hh := (mul_le_mul_of_nonneg_left (LiftFlatProof.projection_norm e
    (LiftFlat.coordinatesAt p.1 Y)) (abs_nonneg _)).trans h'.le
  have h := LiftFlat.output_graph D.chart e p.1 Y (by
    change |spinNoise D.strength| * ‖spinProj e (LiftFlat.coordinatesAt p.1 Y)‖ ≤ 1
    exact hh.trans (by norm_num))
  change (D.chart.outputAt e p.1 Y : Amb n) = _
  rw [h, LiftFlatProof.graphPoint, Bg.ZonalWeighted.proj_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rfl

theorem input_read (e : Sph n) (p : D.CommonCoords) (hp : p ∈ D.commonBox 55)
    (x : LiftSource.Fine D) :
    ((D.commonRead e p).1 x : Amb n) =
      LiftFlatProof.commonPoint (e, spinNoise D.strength •
        LiftFlat.coordinatesAt p.1 (D.chart.parent x),
        spinNoise D.strength • LiftFlat.coordinatesAt p.2 x) := by
  have he := (graphRead_germ D e p H.ready.hs H.wide H.small (H.box58 hp)).eq_of_nhds
  have h := congrFun (congrArg Prod.fst he) x
  change (Tools.jointGraph e (spinNoise D.strength)
    (localCoords e D.chart.parent x p)).2 = ((D.commonRead e p).1 x : Amb n) at h
  rw [← h, Tools.commonPoint_eq_graphPoint]
  simp only [Tools.jointGraph, localCoords, tangentAt, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, SpinOutput.project_coe]
  have he' {I : Type} [Fintype I] (v : I × Fin n → ℝ) (i : I) :
      LiftFlatScore.siteVector i v = LiftFlat.coordinatesAt v i := by
    ext j
    simp [LiftFlatScore.siteVector_apply, LiftFlat.coordinatesAt]
  rw [he', he']
  rfl

end BoxReady

end

end SigmaModel.PinRotationSource
