module

public import SigmaModel.Proofs.Lift.UncutEquivariance.Action
public import SigmaModel.Proofs.Spin.Divergence.ObservationScore
public import SigmaModel.Defs.Pin.History

/-! Smooth input and observation actions for the score comparison, L4553–L4557. -/

public section

namespace SigmaModel.PinGoodPatch

open Bg SpinSmoothing

variable {n L : ℕ}

/-- A local action with smooth remainder has a smooth folded ambient extension on every period. -/
theorem folded_action_smooth {F : FormClass} {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ}
    (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (hform : IsForm F D.form) (hcoef : CoefBound (D.rules.poly D.level) σpoly Bpoly)
    (hrem : ContDiff ℝ (⊤ : ENat) D.remainder)
    (hs : 3 ≤ 1 + Real.log D.strength) (hb : 1 ≤ D.strength) :
    PinSmooth (spinActionFold (X.per i) D.localAction) := by
  let T := X.per i
  let σ := 1 + Real.log D.strength
  let M := ambientMainPatch (n := n) D.rules D.level σ D.strength D.form
  let P (x : X.Grp i) (p : X.Grp i → Amb n) (y : spinActionPatch σ 0) :=
    p (T.proj (T.lift x + y.val))
  let f (p : X.Grp i → Amb n) := ∑ x, (M (P x p) + D.remainder (P x p))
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
    rw [show M (P x (ambientConfig q)) =
      spinActionMain D.rules D.level σ D.strength D.form (T.lift x) (q ∘ T.proj) from
        LiftUncut.main_patch_at T D.rules D.level hs D.strength hform (T.lift x) q]

/-- The negative log observation density has a smooth ambient extension at fixed output. -/
theorem cost_smooth (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (A : ℕ → ℝ) (hn : 2 ≤ n) (hg : D.grid.IsRegular A) (hb : 0 < D.strength)
    (hc : (X.per i).IsCoarse D.grid (X.per (i + 1))) (V : Config (X.Grp (i + 1)) n) :
    PinSmooth (fun q => -Real.log
      (X.locTransition (fun _ => D.grid) (fun _ => D.strength) i q V)) :=
  ⟨_, SpinDivergence.observation_smooth D.grid D.strength _ _ A hn hg hb hc V,
    fun q => SpinDivergence.observation_trace X i D.grid D.strength A (by omega) hg hc q V⟩

end SigmaModel.PinGoodPatch
