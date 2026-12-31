module

public import YMFlow.M1.Proofs.LinkRP.Series
public import YMFlow.M1.Proofs.LinkRP.Action
public import YMFlow.M1.Statements.Facts
public import Mathlib.Probability.Independence.Integration

/-!
# LinkRP: `U ↦ U^R` preserves the Haar product, and independence of the blocks `Λ_+`, `Λ_-`
-/

@[expose] public section

namespace YMFlow.M1.LinkRP

open YMFlow MeasureTheory ProbabilityTheory

variable {N : ℕ} {L : ℕ+} {h : ℕ}

/-- `sig` as a permutation of the links. -/
def sigEquiv (L : ℕ+) : Link (Torus L) ≃ Link (Torus L) := ⟨sig, sig, sig_sig, sig_sig⟩

/-- The inversion at the temporal links, the identity at the spatial ones. -/
def invIf (e : Link (Torus L)) : SU N → SU N := if e.2 = 3 then fun V => V⁻¹ else id

theorem pull_eq (U : Field (Torus L) (SU N)) :
    (YMFlow.LinkRP.reflT L).pull U = fun e => invIf e (U (sig e)) := by
  funext e
  by_cases he : e.2 = 3 <;> simp [pull_refl, invIf, he]

theorem pull_measurePreserving (hInv : _root_.YMFlow.Facts.Haar.InvStmt N) :
    MeasurePreserving (fun U : Field (Torus L) (SU N) => (YMFlow.LinkRP.reflT L).pull U)
      (haarField L) (haarField L) := by
  haveI := isProbabilityMeasure_haarSU N
  have h1 := measurePreserving_arrowCongr' (fun _ : Link (Torus L) => haarSU N)
    (fun _ : Link (Torus L) => haarSU N) (sigEquiv L) (MeasurableEquiv.refl (SU N))
    (fun _ => MeasurePreserving.id _)
  have hinv : MeasurePreserving (fun V : SU N => V⁻¹) (haarSU N) (haarSU N) :=
    ⟨continuous_inv.measurable, hInv.2.2⟩
  have h2 := measurePreserving_pi (fun _ : Link (Torus L) => haarSU N)
    (fun _ : Link (Torus L) => haarSU N) (f := fun e => invIf e)
    (fun e => by
      by_cases he : e.2 = 3
      · simpa [invIf, he] using hinv
      · simpa [invIf, he] using MeasurePreserving.id (haarSU N))
  have h3 := h2.comp h1
  have e : (fun U : Field (Torus L) (SU N) => (YMFlow.LinkRP.reflT L).pull U) =
      (fun a i => invIf i (a i)) ∘ ⇑(MeasurableEquiv.arrowCongr' (sigEquiv L) (MeasurableEquiv.refl (SU N))) := by
    funext U
    rw [pull_eq]
    rfl
  rw [e]
  exact h3

end YMFlow.M1.LinkRP
