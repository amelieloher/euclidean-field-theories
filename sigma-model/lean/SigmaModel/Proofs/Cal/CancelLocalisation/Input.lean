module

public import SigmaModel.Statements.Cal.SmoothingSteps
public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Statements.Stiff.Construction
public import SigmaModel.Proofs.Gap.GradStepData

/-!
# The conditional data of one reverse step, P2:L4891 (for `CalCancelLocalisation`)

The data of the residual field of step `i` of the finer reference chain, and the
bounds that the sources ask of them, from the chain inputs and `ChainConditional`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Cal Grad

/-- The conditional data of step `i` of the finer chain. -/
@[expose] noncomputable def stepCond {d sL : ℕ} {sH sβ sD₀ : ℝ} {sR smesh : ℕ}
    (r : Rules) {hs : Schedule.Valid ⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩}
    (D : Chain ⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ hs)
    (i : Fin (Schedule.J ⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩))
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2) :
    ConditionalData ((⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).grid hs true i) d :=
  letI := (D.steps true i).order
  ⟨r.φ, r.t, D.b i.val, D.incoming true i, (D.laws true).centres i,
    (D.steps true i).data.Z ∅, trunc, radial, penCut, wallCut⟩

/-- The bounds of the conditional data of a chain step. -/
theorem chain_input (cc : ChainConditional.Stmt) (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ)
    (hφ : IsBump φ) (α : ℝ) (hα : 0 < α) :
    ∃ vh : ℝ, 0 < vh ∧ ∀ r : Rules, r.φ = φ → r.α = α → 0 < r.c → 1 ≤ r.Cmove →
      0 < r.cDrop → 0 < r.cPath → r.t.Valid →
      ∃ Ch ch b₀ : ℝ, 0 < Ch ∧ 0 < ch ∧
        ∀ (sL : ℕ) (sH sβ sD₀ : ℝ) (sR smesh : ℕ)
          (hs : Schedule.Valid ⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩)
          (D : Chain ⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ hs), r.ChainInput D →
          ∀ i : Fin (Schedule.J ⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩),
          b₀ ≤ D.b i.val → (r.t.τ^2)⁻¹ ≤ D.b i.val → ∀ M₀ : ℝ, (∀ m ≤ 8, r.M m ≤ M₀) →
          ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
            (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2),
          (stepCond r D i trunc radial penCut wallCut).Input r.c r.B r.aPred r.csp r.M' r.p
            r.Cc r.ac Ch ch vh (fun _ => M₀) r.Ader r.j ∧
          ∀ V, Cal.residual D r i V =
            compactResidual (stepCond r D i trunc radial penCut wallCut) V := by
  obtain ⟨vh, hvh, cc⟩ := cc d hd φ hφ α hα
  refine ⟨vh, hvh, fun r eφ eα hc hCmove hcDrop hcPath htv => ?_⟩
  subst eφ eα
  obtain ⟨Ch, ch, b0, hCh, hch, -, cc⟩ := cc r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCmove
    hcDrop hcPath
  refine ⟨Ch, ch, b0, hCh, hch, ?_⟩
  intro sL sH sβ sD₀ sR smesh hs D hD i hb0 hbτ M₀ hM₀ trunc radial penCut wallCut
  obtain ⟨-, -, -, -, -, -, hHE, hLB, hOB, -, hSym, hGu, radius, hHI⟩ := hD
  let _ := (D.steps true i).order
  obtain ⟨rp, rs, hstep, -, hpb, hZ⟩ := (hHE true).2.2.1 i
  have hHist := ((hHI true).2.1 i).incoming
  have hrot := hSym.2.1 true i
  obtain ⟨hleg, hquad, hell, hmom, hAP, hpred, hrow, -, hcen, -⟩ := hOB true i
  have hreg := ((hLB i.castSucc).1 true).1
  have hA : (((⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).grid hs true i).A r.φ
      (D.incoming true i).K).transpose = ((⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).grid
      hs true i).A r.φ (D.incoming true i).K := by
    unfold Grid.A
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrArg (· + _) hquad.1
  obtain ⟨W₀, e1, e2, e3, e4, e5, e6, hW⟩ := cc r.t htv _ hleg (D.steps true i).data
    (D.incoming true i) ((D.laws true).centres i) (D.allocation true i) _
    (by rw [hpb]; exact hb0) (by rw [hpb]; exact hbτ) rp rs hHist hrot hstep
    (hGu true i.succ).1 r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac r.M r.Ader r.j
    hc (by rw [hpb]; exact hreg) hquad hA hell hmom hAP hpred hrow
    (by rw [hpb]; exact hcen)
  refine ⟨?_, fun V => ?_⟩
  · obtain ⟨φ', t', b', I', S', Z', q1, q2, q3, q4⟩ := W₀
    dsimp only at e1 e2 e3 e4 e5 e6
    subst e1 e2 e4 e5 e6
    rw [hpb] at e3
    subst e3
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hW
    exact ⟨w1, w2, w3, w4, w5, Gap.stepRegular_const hM₀ w6, w7, w8, w9⟩
  · unfold Cal.residual compactResidual
    rw [hZ]
    rfl

end SigmaModel.CalCancelLocalisation
