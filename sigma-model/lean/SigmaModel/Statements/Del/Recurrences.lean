module

public import SigmaModel.Statements.Del.Residual
public import SigmaModel.Statements.Join.Lattice
public import SigmaModel.Statements.JoinCont.Continuum

/-!
# p.del.insert, p.del.disk (P2:L3949–3955, L4380–4395, L6271–6312)
The scale and fixed refinement count precede H. The exponent and the factor
2/L² are the exact constants used for the gap recurrence.
D1–D4 of the replacement joining proof supply the disk paths.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

/-- P2:L3898–3910. The frame is selected before all volumes and tests. -/
def DelFrameExists.Stmt : Prop :=
  ∃ frame : Sph 3 → Sph 3, Del.IsFrame frame

/-- The insertion conclusion at fixed thermodynamic parameters. -/
def DelInsertionAt {L : ℕ} (r : Rules 3 L) (u c η ratio scale C H β : ℝ)
    (ψ : ℝ → ℝ) (frame : Sph 3 → Sph 3) (R : ℕ) : Prop :=
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      let Jins := Jcost (r := r) D ψ ratio scale frame K f
      Jins 0 ≤ ENNReal.ofReal (C * Real.exp ((4*Real.pi+η)*β) * Ecost hs f) ∧
      ∀ i : Fin (r.schedule H β R).J,
        Jins i.succ ≤ ENNReal.ofReal (2/(L : ℝ)^2) * Jins i.castSucc +
          ENNReal.ofReal (C * Real.exp ((4*Real.pi+η)*D.b i.val) *
            Ucost D r.φ r.t r.Kvel u c K f i)

/-- The disk conclusion at fixed thermodynamic parameters. -/
def DelDiskAt {L : ℕ} (r : Rules 3 L) (b₁ k : ℕ) (u c η ratio scale C H β : ℝ)
    (ψ : ℝ → ℝ) (frame : Sph 3 → Sph 3) (R : ℕ) : Prop :=
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ i : Fin ((r.schedule H β R).J+1),
      let j : Fin ((r.schedule H β R).J+1) :=
        ⟨i.val-k, by have := i.isLt; omega⟩
      let U := Ucost D r.φ r.t r.Kvel u c K f
      let flow := ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
        (fun l => i.val-k ≤ l.val ∧ l.val < i.val), ENNReal.ofReal (U l)
      Qcost D r.t b₁ K f i ≤ ENNReal.ofReal (C * Real.exp (η*D.b i.val)) *
        (flow + if i.val < k then ENNReal.ofReal (Ecost hs f) else
          ENNReal.ofReal (Pcost D r.φ r.t r.Kvel K f j) +
          ENNReal.ofReal (Real.exp (-4*Real.pi*D.b j.val)) *
            Jcost (r := r) D ψ ratio scale frame K f j)

/-- Uniform estimates with the same c as the projection recurrence.
P2:L3949–3955, L4064. -/
def DelInsertion.Stmt : Prop :=
  ∀ (L : ℕ) (r : Rules 3 L), r.Valid →
    ∀ (a : ℝ), 0 < a →
    ∃ uMax cMax : ℝ, 0 < uMax ∧ 0 < cMax ∧
    ∀ (u c : ℝ), 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min (c/10) (1/10) ∧
    ∀ η : ℝ, 0 < η → η < η₀ →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ C H₀ : ℝ, 0 < C ∧ scale^2 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    DelInsertionAt r u c η ratio scale C H β ψ frame R

/-- The two branch estimates at the last grid are included. The finite interval
sum is empty at zero; for i=k it starts at zero and uses the level-zero insertion. -/
def DelDiskChange.Stmt : Prop :=
  ∀ (L : ℕ) (r : Rules 3 L), r.Valid →
    ∀ b₁ : ℕ, 10*r.t.mesh < b₁ → r.moveRadius ≤ b₁ →
    ∀ (a : ℝ), 0 < a →
    ∃ uMax cMax : ℝ, 0 < uMax ∧ 0 < cMax ∧
    ∀ (u c : ℝ), 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min (c/10) (1/10) ∧
    ∀ η : ℝ, 0 < η → η < η₀ →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ (k : ℕ) (C H₀ : ℝ), 1 ≤ k ∧ 0 < C ∧ scale^2 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    DelDiskAt r b₁ k u c η ratio scale C H β ψ frame R

end SigmaModel
