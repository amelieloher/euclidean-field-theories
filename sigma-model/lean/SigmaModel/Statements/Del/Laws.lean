module

public import SigmaModel.Defs.Del.Refinement
public import SigmaModel.Statements.Del.Residual

/-!
# p.del.disk, Step 6 (P2:L4400–4411, L4521–4530)
The iterated paired reverse draws for one pair of `Qcost`.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory
open scoped ENNReal ContDiff

/-- For one admissible pair at the centre y of level i: a tower of sites above y and a
law on the two towers of fields, supported on refined pairs of depth min k i, with
marginals at the lowest level bounded by the level law, and the loss in the cost.
The sites are the fixed children of P2:L4401, also when the law is zero: they depend
on y only, and different y have different sites at each level (P2:L4527).
The radius constant and the window are free; k and the window precede H.
There is no refinement at i = 0. -/
def DelRefinedLaws.Stmt : Prop :=
  ∀ (L : ℕ) (r : Rules 3 L), r.Valid →
    ∀ b₁ : ℕ, r.moveRadius ≤ b₁ → ∀ a : ℝ, 0 < a →
    ∃ uMax cMax C₀ t₀ : ℝ, 0 < uMax ∧ 0 < cMax ∧ 0 < C₀ ∧ 0 < t₀ ∧
    ∀ u c : ℝ, 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
    ∀ η : ℝ, 0 < η → η < 1/10 →
    ∃ Cmin : ℝ, 0 < Cmin ∧ ∀ C_radius ≥ Cmin, ∀ window : ℝ, 0 < window →
    ∀ k : ℕ, 1 ≤ k →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ i : Fin ((r.schedule H β R).J+1), 1 ≤ i.val →
      letI := (r.schedule H β R).levelNeZero hs false i
      ∀ (y : (r.schedule H β R).LevelSite false i)
        (pair : Measure (Config ((r.schedule H β R).LevelSite false i) 3 ×
          Config ((r.schedule H β R).LevelSite false i) 3)),
      DiskPair (levelOmission (D.laws false) r.t D.b i) b₁ y pair →
      let j : Fin ((r.schedule H β R).J+1) := ⟨i.val-k, by omega⟩
      ∃ (o : SiteTower (r.schedule H β R))
        (Λ : Measure (SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R))),
        o i = y ∧
        (∀ l : Fin (r.schedule H β R).J, i.val-k ≤ l.val → l.val < i.val →
          o l.castSucc = refineCorner ((r.schedule H β R).grid hs false l) (o l.succ)) ∧
        (∀ᵐ z ∂Λ, RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i
          (min k i.val) o z.1 z.2) ∧
        Λ.map (fun z => z.1 j) ≤ ENNReal.ofReal (C*Real.exp (η*D.b i.val/16)) •
          (D.laws false).LevelLaw r.t D.b j ∧
        Λ.map (fun z => z.2 j) ≤ ENNReal.ofReal (C*Real.exp (η*D.b i.val/16)) •
          (D.laws false).LevelLaw r.t D.b j ∧
        pairCost (projected K f i) pair ≤ ENNReal.ofReal (C*Real.exp (η*D.b i.val/16)) *
          (pairCost (projected K f j) (Λ.map (fun z => (z.1 j,z.2 j))) +
            ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
              (fun l => i.val-k ≤ l.val ∧ l.val < i.val),
              reverseBias D u c K f l (o l.succ))

end SigmaModel
