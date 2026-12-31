module

public import SigmaModel.Statements.Lift.UncutEquivariance
public import SigmaModel.Proofs.Lift.UncutEquivariance.Source
public import SigmaModel.Statements.Lift.InverseLocal
public import SigmaModel.Proofs.Lift.Chart.Scales

/-! LiftUncutEquivariance, the two identities at L4014 following the construction
at L4003–L4013. -/

public section

open scoped Matrix RealInnerProductSpace
open Matrix Filter
namespace SigmaModel.LiftUncut

open Bg

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

private structure Ready where
  ambient : (Fine D → Amb n) × (Coarse D → Amb n) → ℝ
  smooth : ContDiff ℝ (⊤ : ENat) ambient
  trace : ∀ q V, ambient (ambientConfig q, ambientConfig V) =
    D.chart.action q + D.chart.cost q V
  invariant : ∀ r q V, D.chart.action (rotConfig r q) +
    D.chart.cost (rotConfig r q) (rotConfig r V) = D.chart.action q + D.chart.cost q V
  noise : 0 ≤ spinNoise D.strength
  log : 1 ≤ Real.log D.strength
  small : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1
  posDef : ∀ V, (cov D V).PosDef

private theorem Ready.perturbation (h : Ready D) (V : Config (Coarse D) n) :
    HasPolynomialJets (D.chart.perturbation V) :=
  perturbation_jets D.chart V h.noise h.log h.small h.ambient h.smooth h.trace

private theorem Ready.source (h : Ready D) (V : Config (Coarse D) n)
    (B : LiftLabel (Coarse D) n → ℝ) : HasPolynomialJets (source D V B) :=
  source_jets D V B h.noise h.log h.small h.ambient h.smooth h.trace

private theorem source_rotate (h : Ready D) (V : Config (Coarse D) n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel (Coarse D) n → ℝ)
    (z : Coord D → ℝ) :
    source D (rotConfig r V) (liftConj r B) (SpinOutput.gaussianRotation r *ᵥ z) =
      source D V B z := by
  have hσ := pow_pos (zero_lt_one.trans_le h.log) 3
  have hread := read_rotate D.chart r V z h.noise hσ h.small
  have hread0 := read_rotate D.chart r V 0 h.noise hσ h.small
  rw [Matrix.mulVec_zero] at hread0
  unfold source
  rw [hread, hread0]
  exact congrArg₂ (· - ·)
    (joint_rotate _ h.ambient (pred D) B _ V r h.smooth h.trace h.invariant)
    (joint_rotate _ h.ambient (pred D) B _ V r h.smooth h.trace h.invariant)

private theorem velocity_rotate (hFrame : LiftInverseFrame.Stmt)
    (h : Ready D) (V : Config (Coarse D) n) (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (B : LiftLabel (Coarse D) n → ℝ) (z : Coord D → ℝ) :
    velocity D (rotConfig r V) (liftConj r B) (SpinOutput.gaussianRotation r *ᵥ z) =
      SpinOutput.gaussianRotation r *ᵥ velocity D V B z := by
  let R : Matrix (Coord D) (Coord D) ℝ := SpinOutput.gaussianRotation r
  have hR := rotation_orthogonal (X := Fine D) r
  have hP' : cov D (rotConfig r V) = R * cov D V * Rᵀ := by
    change liftGaussianCov _ _ (D.chart.precision (rotConfig r V)) = _
    rw [precision_rotate, gaussianCov_rotate _ _ _ _ hR.1 hR.2]
  have hm : mean D (rotConfig r V) = R *ᵥ mean D V := by
    change -(cov D (rotConfig r V) *ᵥ D.chart.drift (rotConfig r V)) =
      R *ᵥ (-(cov D V *ᵥ D.chart.drift V))
    rw [hP', drift_rotate, Matrix.mulVec_neg]
    change -((R * cov D V * Rᵀ) *ᵥ (R *ᵥ D.chart.drift V)) =
      -(R *ᵥ (cov D V *ᵥ D.chart.drift V))
    have hR₁ : Rᵀ * R = 1 := hR.1
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hR₁, Matrix.mul_one]
  have hback (y : Coord D → ℝ) : R *ᵥ (Rᵀ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, hR.2, Matrix.one_mulVec]
  have hW' : D.chart.perturbation (rotConfig r V) =
      D.chart.perturbation V ∘ (fun y => Rᵀ *ᵥ y) := by
    funext y
    have hw := perturbation_rotate D.chart r V (Rᵀ *ᵥ y) h.noise
      (pow_pos (zero_lt_one.trans_le h.log) 3) h.small (h.invariant r)
    rwa [hback] at hw
  have hf' : source D (rotConfig r V) (liftConj r B) =
      source D V B ∘ (fun y => Rᵀ *ᵥ y) := by
    funext y
    have hs := source_rotate D h V r B (Rᵀ *ᵥ y)
    rwa [hback] at hs
  unfold velocity
  rw [hP', hm, hW', hf']
  exact (hFrame (cov D V) R (mean D V) (D.chart.perturbation V) (source D V B)
    (fun _ _ => 0) (h.posDef V) hR.2 hR.1 (Ready.perturbation D h V) (Ready.source D h V B)
    (fun _ => Bg.Homotopy.jets_const 0) D.order z).1

private theorem uncut_constant {A : ℕ → ℝ} (h : Ready D)
    (hreg : D.grid.IsRegular A) (hcov : D.grid.IsCovariance D.form D.covariance)
    (q : Config (Fine D) n) (V : Config (Coarse D) n) (a : RotPlane n → ℝ) :
    D.uncut q V *ᵥ (fun α => a α.2) = fun α => a α.2 := by
  have hPred := pred_constant D hreg hcov q V a
  have hz : source D V (fun α => a α.2) = fun _ => 0 := by
    funext z
    let S := fun q V => D.chart.action q + D.chart.cost q V
    let U : LiftKernel (Fine D) (Coarse D) n := fun _ _ => liftPlaneKernel (pred D)
    change liftJointDiv S U (fun α => a α.2) (D.chart.read V z) V -
      liftJointDiv S U (fun α => a α.2) (D.chart.read V 0) V = 0
    dsimp only [U]
    rw [joint_constant_zero _ h.ambient (pred D) a _ V h.smooth h.trace h.invariant hPred,
      joint_constant_zero _ h.ambient (pred D) a _ V h.smooth h.trace h.invariant hPred, sub_self]
  unfold LiftStepData.uncut
  rw [Matrix.add_mulVec, hPred, correction_apply D q V _ (h.posDef V) (Ready.perturbation D h V)
    (fun a => Ready.source D h V (Pi.single a 1)), velocity, hz, inverse_zero]
  change (fun x : LiftLabel (Fine D) n => a x.2) + chartPush D.chart q V 0 = _
  rw [chartPush_zero, add_zero]

private theorem uncut_rotate (hFrame : LiftInverseFrame.Stmt) (h : Ready D)
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel (Coarse D) n → ℝ) :
    D.uncut (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B = liftConj r (D.uncut q V *ᵥ B) := by
  have hc := correction_apply D q V B (h.posDef V) (Ready.perturbation D h V)
    (fun a => Ready.source D h V (Pi.single a 1))
  have hc' := correction_apply D (rotConfig r q) (rotConfig r V) (liftConj r B)
    (h.posDef _) (Ready.perturbation D h _) (fun a => Ready.source D h _ (Pi.single a 1))
  unfold LiftStepData.uncut
  rw [Matrix.add_mulVec, Matrix.add_mulVec, hc, hc', coords_rotate,
    velocity_rotate D hFrame h, push_rotate, conj_add]
  change liftPlaneKernel (pred D) *ᵥ liftConj r B + _ =
    liftConj r (liftPlaneKernel (pred D) *ᵥ B) + _
  rw [prediction_conj r (pred D) B]

end SigmaModel.LiftUncut

namespace SigmaModel

open LiftUncut Bg

theorem LiftUncutEquivariance.proof_of (hFrame : LiftInverseFrame.Stmt) :
    LiftUncutEquivariance.Stmt := by
  classical
  intro n hn L _ hL φ A F σpoly Bpoly d Cjet J
  have ht : ∀ᶠ b : ℝ in atTop, Real.exp 1 < b ∧ 2 ≤ Real.log b ∧
      2 * spinNoise b * Real.log b ^ 60 < 1 / 2 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1),
      Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ),
      LiftChartBounds.eventually_clip_small] with b h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ht
  refine ⟨b₀, (hb₀ b₀ le_rfl).1, ?_⟩
  intro D hD hJ hlocal hP q V hhemi
  obtain ⟨_, hreg, hform, hcov, hcoef, _, hrem, hinv, _⟩ := hlocal
  obtain ⟨hbig, hlog, hsmall⟩ := hb₀ D.strength hD
  have hb : 1 ≤ D.strength := by linarith [Real.one_lt_exp_iff.mpr (by norm_num : 0 < (1 : ℝ))]
  have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hs' : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1 := by
    rw [← pow_mul, show 3 * 20 = (60 : ℕ) by decide]
    linarith
  obtain ⟨f, hf, htrace⟩ := joint_extension D hn hreg hform hcoef hrem (by linarith) hb
  let h : Ready D := ⟨f, hf, htrace, action_invariant D hinv, hg, by linarith, hs', hP⟩
  exact ⟨uncut_constant D h hreg hcov q V, uncut_rotate D hFrame h q V⟩

end SigmaModel
