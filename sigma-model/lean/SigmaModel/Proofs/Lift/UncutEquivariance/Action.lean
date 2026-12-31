module

public import SigmaModel.Defs.Lift.One
public import SigmaModel.Proofs.Lift.UncutEquivariance.ActionTrace
public import SigmaModel.Proofs.Spin.Output.Rotation
public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
public import SigmaModel.Proofs.Obs.Law.BlockKernel

/-! Smooth and invariant joint action in LiftUncutEquivariance, L4005 and L4014. -/

public section

namespace SigmaModel.LiftUncut

open Bg SpinSmoothing

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev Fine := (liftAux L D.strength).Grp 0
abbrev Coarse := (liftAux L D.strength).Grp 1

theorem action_invariant
    (hrem : ∀ (q : Config (spinActionPatch (1 + Real.log D.strength) 0) n)
      (r : Amb n ≃ₗᵢ[ℝ] Amb n),
      D.remainder (ambientConfig (rotConfig r q)) = D.remainder (ambientConfig q))
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Fine D) n)
    (V : Config (Coarse D) n) :
    D.chart.action (rotConfig r q) + D.chart.cost (rotConfig r q) (rotConfig r V) =
      D.chart.action q + D.chart.cost q V := by
  have hcost : D.chart.cost (rotConfig r q) (rotConfig r V) = D.chart.cost q V := by
    change -Real.log ((liftAux L D.strength).locTransition _ _ 0
      (rotConfig r q) (rotConfig r V)) = _
    rw [SpinOutput.transition_rotate]
    rfl
  rw [hcost]
  congr 1
  change spinActionFold _ D.localAction (rotConfig r q) = spinActionFold _ D.localAction q
  unfold spinActionFold
  apply Finset.sum_congr rfl
  intro x _
  unfold LiftStepData.localAction
  rw [show (fun y => rotConfig r q ((liftAux L D.strength).per 0 |>.proj y)) =
      rotConfig r (fun y => q ((liftAux L D.strength).per 0 |>.proj y)) from rfl,
    main_invariant]
  congr 1
  exact hrem (fun y => q ((liftAux L D.strength).per 0 |>.proj
    (((liftAux L D.strength).per 0).lift x + y.1))) r

theorem action_extension {F : FormClass} {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ}
    (hform : IsForm F D.form) (hcoef : CoefBound (D.rules.poly D.level) σpoly Bpoly)
    (hrem : ContDiff ℝ (⊤ : ENat) D.remainder)
    (hs : 3 ≤ 1 + Real.log D.strength) (hb : 1 ≤ D.strength) :
    ∃ f : (Fine D → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q : Config (Fine D) n, f (ambientConfig q) = D.chart.action q := by
  let T := (liftAux L D.strength).per 0
  let σ := 1 + Real.log D.strength
  let M := ambientMainPatch (n := n) D.rules D.level σ D.strength D.form
  let P (x : Fine D) (p : Fine D → Amb n) (y : spinActionPatch σ 0) :=
    p (T.proj (T.lift x + y.val))
  let f (p : Fine D → Amb n) := ∑ x, (M (P x p) + D.remainder (P x p))
  have hcoef' : CoefBound (D.rules.poly D.level) σpoly (max 1 Bpoly) := by
    intro j hj
    obtain ⟨hpos, hbound⟩ := hcoef j hj
    exact ⟨hpos, fun s => (hbound s).trans (le_max_right _ _)⟩
  obtain ⟨C, _, h⟩ := ambientMainPatch_jets n 0
  have hM := (h D.rules D.level σ D.strength D.form F σpoly (max 1 Bpoly)
    (by dsimp [σ]; linarith) hb (by positivity) hcoef' hform).1
  refine ⟨f, ?_, ?_⟩
  · apply ContDiff.sum
    intro x _
    have hP : ContDiff ℝ (⊤ : ENat) (P x) := contDiff_pi.mpr fun _ => by fun_prop
    exact (hM.comp hP).add (hrem.comp hP)
  · intro q
    change f (ambientConfig q) = spinActionFold T D.localAction q
    unfold f spinActionFold
    apply Finset.sum_congr rfl
    intro x _
    change M (P x (ambientConfig q)) + D.remainder (P x (ambientConfig q)) =
      spinActionMain D.rules D.level σ D.strength D.form (T.lift x) (q ∘ T.proj) +
        D.remainder (P x (ambientConfig q))
    have he : M (P x (ambientConfig q)) =
        spinActionMain D.rules D.level σ D.strength D.form (T.lift x) (q ∘ T.proj) :=
      main_patch_at T D.rules D.level hs D.strength hform (T.lift x) q
    rw [he]

theorem joint_extension {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ}
    (hn : 3 ≤ n) (hg : D.grid.IsRegular A)
    (hform : IsForm F D.form) (hcoef : CoefBound (D.rules.poly D.level) σpoly Bpoly)
    (hrem : ContDiff ℝ (⊤ : ENat) D.remainder)
    (hs : 3 ≤ 1 + Real.log D.strength) (hb : 1 ≤ D.strength) :
    ∃ f : (Fine D → Amb n) × (Coarse D → Amb n) → ℝ,
      ContDiff ℝ (⊤ : ENat) f ∧ ∀ q V,
        f (ambientConfig q, ambientConfig V) = D.chart.action q + D.chart.cost q V := by
  obtain ⟨U, hU, htrace⟩ := action_extension D hform hcoef hrem hs hb
  let X := liftAux L D.strength
  let K := LocDerivative.ambientTransition (n := n) X D.grid D.strength 0
  have hK := LocDerivative.ambientTransition_smooth X BlockKernel.proof
    (show 2 ≤ n by omega) hg (show 0 < D.strength by linarith) 0
  have hpos (p : (X.Grp 1 → Amb n) × (X.Grp 0 → Amb n)) : 0 < K p := by
    apply Finset.prod_pos
    intro Y _
    exact LocDerivative.blockKernel_pos (by omega : 0 < n) hg D.strength _ _
  let f (p : (Fine D → Amb n) × (Coarse D → Amb n)) := U p.1 - Real.log (K (p.2, p.1))
  refine ⟨f, (hU.comp contDiff_fst).sub
    ((hK.comp (contDiff_snd.prodMk contDiff_fst)).log fun p => (hpos (p.2, p.1)).ne'), ?_⟩
  intro q V
  change U (ambientConfig q) - Real.log (K (ambientConfig V, ambientConfig q)) =
    D.chart.action q + D.chart.cost q V
  rw [htrace]
  change _ = D.chart.action q + -Real.log (K (ambientConfig V, ambientConfig q))
  ring

end SigmaModel.LiftUncut

