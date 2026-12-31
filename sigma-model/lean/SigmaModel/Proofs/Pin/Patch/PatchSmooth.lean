module

public import SigmaModel.Proofs.Pin.Patch.Coherent
public import SigmaModel.Proofs.Pin.Patch.Cutoff
public import SigmaModel.Proofs.Pin.Patch.Horizontal
public import SigmaModel.Proofs.Lift.OneSmooth.SmoothTrace
public import SigmaModel.Proofs.Lift.Uncut.PhysicalCoordinates

/-! PinPatchTensor, L4526: extend the folded coefficients by zero using the smooth
cutoff and the local ambient traces of the uncut vector inverse. -/

public section

namespace SigmaModel.PinPatch

open LiftOneProof LiftOneSmoothProof LiftUncutSmoothProof Filter
open scoped Topology Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

local notation "s" => Real.log D.strength

def outputSite (x y : X.Grp i) (j : AuxCoarse D) : Sites X i :=
  open Classical in
  if pull D X i x j ∈ blocks D X i x y then Sum.inr (pull D X i x j)
  else Sum.inr ((X.per (i + 1)).proj (LiftOneProof.anchor D X i x))

def copiedSite (x y : X.Grp i) : JointSite D → Sites X i :=
  open Classical in
  fun
  | .inr j => outputSite D X i x y j
  | .inl j =>
    if (X.per i).blockOf D.grid (X.per (i + 1)) (pullFine D X i x j) ∈ blocks D X i x y
    then Sum.inl (pullFine D X i x j)
    else outputSite D X i x y (D.chart.parent j)

def copied (x y : X.Grp i) (q : Config (Sites X i) n) : Config (JointSite D) n :=
  q ∘ copiedSite D X i x y

theorem copied_output (x y : X.Grp i) (q : Config (Sites X i) n) :
    copied D X i x y q ∘ Sum.inr = completeV D X i x y (q ∘ Sum.inr) := by
  classical
  funext j
  simp only [copied, copiedSite, outputSite, completeV, Function.comp_apply]
  split <;> rfl

theorem copied_input (x y : X.Grp i) (q : Config (Sites X i) n) :
    copied D X i x y q ∘ Sum.inl = completeQ D X i x y (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  classical
  funext j
  simp only [copied, copiedSite, completeQ, Function.comp_apply]
  split
  · rfl
  · unfold outputSite completeV
    split <;> rfl

def copyLinear (x y : X.Grp i) : (Sites X i → Amb n) →L[ℝ] AmbientPair D :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sites X i => Amb n)
      (copiedSite D X i x y j)

theorem copyLinear_trace (x y : X.Grp i) (q : Config (Sites X i) n) :
    copyLinear D X i x y (Bg.ambientConfig q) = Bg.ambientConfig (copied D X i x y q) := by
  funext j
  rfl

theorem copied_continuous (x y : X.Grp i) : Continuous (copied D X i x y) :=
  continuous_pi fun j => continuous_apply (copiedSite D X i x y j)

theorem entry_smooth_of_uncut (J : ℕ) (H : LiftEdge.Patch D X i)
    (hside : (L : ℝ) ≤ s) (hn : 3 ≤ n)
    (huncut : ∀ e S (x y : LiftLabel (AuxFine D) n) (p : Config (JointSite D) n),
      LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr) →
      ∃ G : AmbientPair D → ℝ,
        ContDiffAt ℝ (⊤ : ENat) G (Bg.ambientConfig p) ∧
        ∀ᶠ v in 𝓝 p, G (Bg.ambientConfig v) =
          D.pinUncutTensor J (v ∘ Sum.inl) (v ∘ Sum.inr) S x y)
    (S : PinSource (X.Grp (i + 1)) n) (x y : LiftLabel (X.Grp i) n) :
    PinSmooth (fun r : Config (Sites X i) n =>
      D.pinLocalTensor J X i (r ∘ Sum.inl) (r ∘ Sum.inr) S x y) := by
  classical
  let e₀ : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  apply Tools.global_smooth_spin_trace (fun _ => e₀)
  intro q
  by_cases hd : s ^ 13 < (X.per i).dist x.1 y.1
  · refine ⟨fun _ => 0, contDiffAt_const, Eventually.of_forall fun v => ?_⟩
    rw [entry, ite_eq_left hd]
  by_cases hw : ClosedWindow (D := D) x.1 y.1 (q ∘ Sum.inl) (q ∘ Sum.inr)
  · let p := copied D X i x.1 y.1 q
    let a := (auxAnchor D X i x.1, x.2)
    let b := (secondSite D X i x.1 y.1, y.2)
    have hc : LiftCoherentPair D
        (q (Sum.inr ((X.per i).blockOf D.grid (X.per (i + 1)) x.1)))
        (p ∘ Sum.inl) (p ∘ Sum.inr) := by
      rw [show p ∘ Sum.inl = _ from copied_input D X i x.1 y.1 q,
        show p ∘ Sum.inr = _ from copied_output D X i x.1 y.1 q]
      exact coherent H hside x.1 y.1 (le_of_not_gt hd) _ _ hw
    choose G hG he using fun S' => huncut _ S' a b p hc
    let F := fun u => ambientCutoff D X i x.1 y.1 u *
      foldSource D X i x.1 (fun S' => G S' (copyLinear D X i x.1 y.1 u)) S
    refine ⟨F, ?_, ?_⟩
    · apply (cutoff_smooth D X i x.1 y.1).contDiffAt.mul
      have hs (S' : PinSource (AuxCoarse D) n) :
          ContDiffAt ℝ (⊤ : ENat) (G S' ∘ copyLinear D X i x.1 y.1) (Bg.ambientConfig q) := by
        have h := hG S'
        rw [← copyLinear_trace] at h
        exact h.comp _ (copyLinear D X i x.1 y.1).contDiff.contDiffAt
      have hall := contDiffAt_pi.mpr hs
      exact (foldLinear (D := D) x.1 S).toContinuousLinearMap.contDiff.contDiffAt.comp _ hall
    · have hcont := copied_continuous D X i x.1 y.1
      have hall (S' : PinSource (AuxCoarse D) n) :=
        hcont.continuousAt.tendsto.eventually (he S')
      filter_upwards [eventually_all.mpr hall] with v hv
      unfold F
      rw [cutoff_trace D X i H.strength_pos.le (by linarith [H.next, H.strength_pos]),
        entry, ite_eq_right hd]
      congr 1
      congr 1
      funext S'
      rw [copyLinear_trace, hv S', copied_input, copied_output]
  · refine ⟨fun _ => 0, contDiffAt_const, ?_⟩
    have h := cutoff_off_window D X i (by linarith [H.log]) x.1 y.1 q hw
    filter_upwards [h] with v hv
    rw [entry, ite_eq_right hd, hv, zero_mul]

end

end SigmaModel.PinPatch
