module

public import SigmaModel.Proofs.Spin.Divergence.WeakTransfer
public import SigmaModel.Proofs.Spin.Divergence.OutputData
public import SigmaModel.Proofs.Spin.Divergence.FoldedScore
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Tools.History.RotationDerivative
public import SigmaModel.Proofs.Lift.ErrorApprox.AtStep

/-!
# Ambient marginal and reverse scores
L3358–L3367. Smooth extensions of the true action permit the exact subtraction
of the observation score and the use of the assumed marginal score bound.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg LocDerivative
noncomputable section

theorem marginal_action_extension {n : ℕ} (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hr : ∀ k < i, (g k).IsRegular A ∧ 0 < b k) :
    ∃ U : (X.Grp i → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) U ∧
      ∀ q, U (ambientConfig q) = X.locAction g b β i q := by
  obtain ⟨hs,hpos⟩ := ambientDensity_smooth_pos (n := n) X BlockKernel.proof hn g b β A i hr
  let Z := periodPartition (X.per 0).proj n β
  have hZ : 0 < Z := partition_pos X (by omega) β
  refine ⟨fun v => -Real.log (ambientDensity X g b β i v / Z), ?_,?_⟩
  · exact ((hs.div_const Z).log (fun v => ne_of_gt (div_pos (hpos v) hZ))).neg
  · intro q
    dsimp only
    rw [ambientDensity_eq]
    rfl

theorem reverse_action_extension {n : ℕ} (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hr : ∀ k < i+1, (g k).IsRegular A ∧ 0 < b k)
    (hc : (X.per i).IsCoarse (g i) (X.per (i+1)))
    (U : (X.Grp i → Amb n) → ℝ)
    (hs : ContDiff ℝ (⊤ : ENat) U) (he : ∀ q, U (ambientConfig q) = X.locAction g b β i q)
    (V : Config (X.Grp (i+1)) n) :
    let F := fun v => U v + observationAction (g i) (b i) (X.per i) (X.per (i+1))
      (hr i (by omega)).1.lawful hc V v - X.locAction g b β (i+1) V
    ContDiff ℝ (⊤ : ENat) F ∧ ∀ q, F (ambientConfig q) = X.liftReverseAction g b β i q V := by
  intro F
  have ho := observation_smooth (g i) (b i) (X.per i) (X.per (i+1)) A hn
    (hr i (by omega)).1 (hr i (by omega)).2 hc V
  refine ⟨(hs.add ho).sub contDiff_const,fun q => ?_⟩
  dsimp only [F]
  rw [he,observation_trace X i (g i) (b i) A (by omega) (hr i (by omega)).1 hc q V]
  unfold TorusChain.liftReverseAction
  rw [show X.locTransition (fun _ => g i) (fun _ => b i) i q V =
    X.locTransition g b i q V from rfl]
  ring

theorem rotDeriv_add {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} (x : G) (R : Amb n →L[ℝ] Amb n)
    (F H : (G → Amb n) → ℝ) (hF : Differentiable ℝ F) (hH : Differentiable ℝ H)
    (v : G → Amb n) :
    rotDeriv x R (fun w => F w + H w) v = rotDeriv x R F v + rotDeriv x R H v := by
  simp only [rotDeriv,fderiv_fun_add (hF v) (hH v),_root_.add_apply]

theorem rotDeriv_sub {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} (x : G) (R : Amb n →L[ℝ] Amb n)
    (F H : (G → Amb n) → ℝ) (hF : Differentiable ℝ F) (hH : Differentiable ℝ H)
    (v : G → Amb n) :
    rotDeriv x R (fun w => F w - H w) v = rotDeriv x R F v - rotDeriv x R H v := by
  simp only [rotDeriv,fderiv_fun_sub (hF v) (hH v),_root_.sub_apply]

open Classical in
theorem score_error_joint {n i : ℕ} (X : TorusChain) (K : StepRules)
    (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (hn : 3 ≤ n)
    (hc : X.IsCompatible K.grid (i+1))
    (hr : ∀ k < i+1, (K.grid k).IsRegular A ∧ 0 < b k)
    (F : Lattice → Config Lattice n → ℝ) (p : ℝ≥0) (E : ℝ)
    (hscore : SpinScoreLe K X β b i F p E)
    (U V : (X.Grp i → Amb n) → ℝ)
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (heU : ∀ q, U (ambientConfig q) = X.locAction K.grid b β i q)
    (heV : ∀ q, V (ambientConfig q) = spinActionFold (X.per i) F q)
    (x : X.Grp i) (a : RotPlane n) :
    SpinLpLe (X.spinJoint K.grid b β i) p
      (fun q => rotDeriv x (planeGenerator a) U (ambientConfig q.1) -
        rotDeriv x (planeGenerator a) V (ambientConfig q.1)) E := by
  classical
  let w : LocWord (X.Grp i) n := [(x,planeGenerator a)]
  have hw : w.IsUnit := LiftErrorApproxProof.plane_word_unit (x,a)
  have hs := hscore w rfl hw
  let f := locWordDeriv w (fun q => X.locAction K.grid b β i q -
    spinActionFold (X.per i) F q)
  have hf : ∀ q, f q = rotDeriv x (planeGenerator a) U (ambientConfig q) -
      rotDeriv x (planeGenerator a) V (ambientConfig q) := by
    intro q
    have he : (fun v => X.locAction K.grid b β i v - spinActionFold (X.per i) F v) =
        fun v => U (ambientConfig v) - V (ambientConfig v) :=
      funext fun v => by rw [heU,heV]
    dsimp only [f,w]
    rw [he]
    have hrot : SpinSkew (planeGenerator a) := LocFreeMoment.spinGenerator_skew _ _
    have hd : Differentiable ℝ (fun v => U v - V v) := hU.sub hV
    rw [Tools.locWordDeriv_singleton_eq_rotDeriv x (planeGenerator a) hrot hd q,
      rotDeriv_sub x _ U V hU hV]
  have hmap : (X.spinJoint (n := n) K.grid b β i).map Prod.fst =
      X.locMarginal K.grid b β i := by
    let read : X.LocHistory (i+1) n → Config (X.Grp i) n × Config (X.Grp (i+1)) n :=
      fun q => (q ⟨i,by omega⟩,q ⟨i+1,by omega⟩)
    have hread : Measurable read := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    change ((X.locHistoryLaw K.grid b β (i+1)).map read).map Prod.fst = _
    rw [Measure.map_map measurable_fst hread]
    exact (Tools.history_level_measurePreserving hn hc hr ⟨i,by omega⟩).map_eq
  simp_rw [← hf]
  refine ⟨hs.1.comp_measurable measurable_fst,?_⟩
  have hmf : AEStronglyMeasurable f ((X.spinJoint (n := n) K.grid b β i).map Prod.fst) := by
    rw [hmap]
    exact hs.1.aestronglyMeasurable
  change eLpNorm (f ∘ Prod.fst) _ _ ≤ _
  rw [← eLpNorm_map_measure hmf measurable_fst.aemeasurable,hmap]
  exact hs.2

end

end SigmaModel.SpinDivergence
