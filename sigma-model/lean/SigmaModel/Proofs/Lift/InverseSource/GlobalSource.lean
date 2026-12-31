module

public import SigmaModel.Proofs.Lift.InverseSource.FrameInverse
public import SigmaModel.Proofs.Lift.Uncut.Proof

/-! L3967–L3979 and L4036. Global source jets from the smooth clipped chart,
and qualitative polynomial slice jets needed for the exact angle identities. -/

public section

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore Filter
open scoped Matrix Topology

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- The clipped common source has a polynomial strength bound on all input
coordinates, with the exponent preceding the jet constants. -/
theorem global_source_bounds (n L : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) :
    ∃ E : ℕ, ∀ Cjet : ℕ → ℝ, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.IsLocal φ A F σpoly Bpoly d Cjet →
      ∀ e (α : LiftLabel ((liftAux L D.strength).Grp 1) n) (p : D.CommonCoords),
        ‖p.1‖ ≤ Real.log D.strength ^ 45 →
        LiftFlatScore.JetAt 2 (commonSource D e α) p (K * D.strength ^ E) := by
  obtain ⟨E, h⟩ := LiftUncutSmoothProof.commonSource_jets n L 2 hn φ A F σpoly Bpoly d
  obtain ⟨T, hT, hchart⟩ := chart_threshold n
  refine ⟨E, fun Cjet => ?_⟩
  obtain ⟨K, hK, hj⟩ := h Cjet
  refine ⟨K, max T (Real.exp 3), hK, hT.trans_le (le_max_left _ _), ?_⟩
  intro D hb hl e α p hp
  have hs := hchart D.strength ((le_max_left _ _).trans hb)
  have hbpos : 0 < D.strength := (Real.exp_pos 3).trans_le ((le_max_right _ _).trans hb)
  have hlog := (Real.le_log_iff_exp_le hbpos).mpr ((le_max_right _ _).trans hb)
  have hready : LiftUncutSmoothProof.ChartReady D := ⟨hbpos, hlog, hs.2⟩
  exact hj D hready hl e α p (hp.trans (pow_le_pow_right₀ hs.1 (by decide : 45 ≤ 60)))

/-- A threshold for all fixed-output polynomial slices of the source and perturbation. -/
theorem slice_threshold (n : ℕ) :
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧ ∀ b ≥ b₀,
      1 ≤ b ∧ 2 ≤ Real.log b ∧ 0 ≤ spinNoise b ∧
      spinNoise b * (2 * (Real.log b ^ 3) ^ 20) < 1 := by
  obtain ⟨T, hT, hchart⟩ := chart_threshold n
  refine ⟨max T (Real.exp 3), hT.trans_le (le_max_left _ _), ?_⟩
  intro b hb
  have hbpos : 0 < b := (Real.exp_pos 3).trans_le ((le_max_right _ _).trans hb)
  have hlog := (Real.le_log_iff_exp_le hbpos).mpr ((le_max_right _ _).trans hb)
  have ha := hchart b ((le_max_left _ _).trans hb)
  have hg : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  refine ⟨(Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)).trans
    ((le_max_right _ _).trans hb), by linarith, hg, ?_⟩
  rw [← pow_mul]
  change spinNoise b * (2 * Real.log b ^ 60) < 1
  have hsmall : (8 * (n + 2 : ℝ))⁻¹ ≤ (16 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  nlinarith [ha.2.trans_le hsmall]

/-- Qualitative polynomial slice bounds transport to the common frame. -/
theorem common_slice_jets (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) (w : D.OutputCoord → ℝ)
    (hf : HasPolynomialJets (fun z => D.uncutSource (D.chart.outputAt e w) α z -
      D.uncutSource (D.chart.outputAt e w) α 0)) :
    HasPolynomialJets (fun z => commonSource D e α (w,z)) :=
  LiftVectorPatchTools.jets_comp_linear
    (D.chart.commonFrame e (D.chart.outputAt e w)).mulVecLin.toContinuousLinearMap hf

end

end SigmaModel.LiftInverseSource

