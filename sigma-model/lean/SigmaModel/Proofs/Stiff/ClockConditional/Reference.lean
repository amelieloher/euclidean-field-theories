module

public import SigmaModel.Proofs.Stiff.ClockConditional.RegularSymmetry
public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Proofs.Hist.ObservationSymmetry.Proof
public import SigmaModel.Proofs.Hist.Symmetry.Proof

/-!
# Reference-grid output symmetries for ClockConditional (P2:L1864, L2481, L2993)
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff
open SigmaModel.CompactLocalCentres SigmaModel.HistoryObservationSymmetry

namespace SigmaModel.ClockConditional

variable {d : ℕ} {r : ClockRules d} {g : Grid}

/-- The regular output on the reference grid has all three generating symmetries. -/
theorem reference_symmetry {P : PassConstants r.t.τ} {K : MoveConstants}
    (hn : 3 ≤ d+1) (hsize : r.Sizes) (ht : r.LocalTests)
    (hC : 1 ≤ r.Cmove) (hc : 0 < r.cDrop) (hp : 0 < r.cPath)
    (hP : P.Positive) (hK : K.Positive) :
    ∃ N : ℕ, ∀ {g : Grid}, g.Legal → g.L = r.L → g.remainder = 0 → N ≤ g.coarse →
      ∀ {b : ℝ}, 1 ≤ b → ∀ {I : Incoming g (d+1)}
      {S : Config g.Y (d+1) → Config g.X (d+1)},
      g.LocalCentres r.t.τ r.j S → g.ReferenceCentres r.t.τ S → ReferenceSymmetry r.t.τ I.U →
      ∀ T : TrialSystem (r.input P g I S), ∀ D : ℕ,
        (r.input P g I S).ReferenceRules r.φ r.t P.cτ P.cm b K.B K.c₀ K.cpath K.cnoise
          K.k D K.N (decide (4 ≤ d+1)) T.base T.ratios →
      r.System P.cm b (r.input P g I S) T →
      ∀ θ ∈ trialRange, ReferenceSymmetry r.t.τ
        (g.nextEnergy r.φ r.t b (θ*b) I.U S (T.stage r.φ r.t P.cm b θ).Z) := by
  obtain ⟨hgrow, hC₁, hc₁, hC₂, hc₂, -⟩ := hP
  have hL10 : 10 ≤ r.L := by have := hsize.side.1; omega
  obtain ⟨N, -, hsym⟩ := HistoryObservationSymmetry.proof (d+1) hn r.φ hsize.bump r.t ht.valid
    P.cτ P.cm r.L r.j P.M hL10 P.grow P.C₁ P.c₁ P.C₂ P.c₂ hgrow hC₁ hc₁ hC₂ hc₂
  refine ⟨N, ?_⟩
  intro g hg hL hrem hN b hb I S hlocal hS hU T D hR hT θ hθ
  let : LinearOrder g.TestLabel := T.order
  have hτ : 0 < r.t.τ := ht.valid.2.2.2.2.1
  have hguard := ht.guards g.coarse hg.1
  let a := r.input P g I S
  have ha : LiteralInput a r.φ r.t r.L r.j P.M P.grow P.C₁ P.c₁ P.C₂ P.c₂ :=
    ⟨hg, hL, rfl, rfl, rfl, hlocal⟩
  have hRθ := hR.2 θ hθ.1 hθ.2
  let stage := T.stage r.φ r.t P.cm b θ
  have hrp := (hT.stage θ hθ).rules
  have key (σ : g.Y ≃ g.Y) (f : g.X ≃ g.X) (hgf : g.Symmetry σ f)
      (V : Config g.Y (d+1)) (hV : V ∈ chart r.t.τ) :
      g.nextEnergy r.φ r.t b (θ*b) I.U S stage.Z (V ∘ σ) =
        g.nextEnergy r.φ r.t b (θ*b) I.U S stage.Z V := by
    have hiso := gridIsometry hg hrem hsize.bump hS hU hgf
    have hsymmetry : ∃ A : StepSymmetry stage.data,
        A.Valid stage.data ∧ A.block = σ ∧ A.observation = σ ∧ A.fine = f :=
      hsym K.k D b θ K.B hb hθ.1 hθ.2 hK.1 a ha hguard hN hrem hS hU
        (fun j => (T.ratios j).ruleAt θ) hRθ.1.1 hRθ.2.2 T.equiv T.budget T.cap σ f hgf
    obtain ⟨A, hA, -, ho, hf⟩ := hsymmetry
    have hZ := (HistorySymmetry.proof (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath
      hC hc hp g.coarse hg.1 g.X g.Y g.TestLabel stage.data hrp.1 hrp.2 A hA).2
    have hpart (q : Config g.X (d+1)) (hq : q ∈ chart r.t.τ) (V' : Config g.Y (d+1)) :
        stage.Z (q ∘ f.symm, V' ∘ σ.symm) = stage.Z (q, V') := by
      have h := (hZ (q,V') hq).1
      change stage.Z (q ∘ A.fine.symm, V' ∘ A.observation.symm) = stage.Z (q,V') at h
      rw [hf, ho] at h
      exact h
    have hV' : V ∈ chart (4 * r.t.τ) := fun e => (hV e).trans_le (by linarith)
    unfold Grid.nextEnergy
    rw [regularFactor_perm hg hiso hpart hV']
  refine ⟨fun v V hV => ?_, fun V hV => ?_, fun V hV => ?_⟩
  · refine key (Equiv.addRight v) (fineTranslate g v) (Or.inl ⟨v, fun _ => rfl, ?_⟩) V hV
    intro x
    simp [fineTranslate, Nat.cast_mul]
  · exact key (coarseReflect g) (fineReflect g) (Or.inr (Or.inl ⟨fun _ => rfl, fun _ => rfl⟩))
      V hV
  · exact key (Equiv.prodComm _ _) (Equiv.prodComm _ _)
      (Or.inr (Or.inr ⟨fun _ => rfl, fun _ => rfl⟩)) V hV

end SigmaModel.ClockConditional
