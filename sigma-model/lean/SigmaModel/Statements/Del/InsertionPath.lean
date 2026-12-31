module

public import SigmaModel.Defs.Del.Refinement
public import SigmaModel.Statements.Del.Profiles

/-!
# u.del.children, u.del.profileJoin (P2:L4003–4049)
Child faces use the actual interval partition, including cut offsets.
The paired fine fields with one sphere are joined without jumps.
-/

@[expose] public section

namespace SigmaModel

open Compact Stiff Del MeasureTheory

/-- P2:L4003–4009, L4408. The lifted intervals are periodic; the
displacement bound is read only within one coarse period. -/
def DelChildFaces.Stmt : Prop :=
  ∀ g : Grid, g.Legal →
    (∀ p : g.Y, g.L^2 ≤ (g.block p).card ∧ g.index (refineCorner g p) = p) ∧
    (∀ x : g.X, ∃! p : g.Y, x ∈ g.block p) ∧
    ∀ p x : ℤ, |g.liftAxis x-p| ≤ g.coarse →
      let corner := (p/(g.coarse : ℤ))*(g.fine : ℤ) +
        axisStart g.L g.remainder (p%(g.coarse : ℤ)).toNat
      |x-corner-(g.L : ℤ)*(g.liftAxis x-p)| ≤ 3*g.L

def DelChildInsertionPath.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Rules 3 L, r.Valid →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∀ eps : ℝ, 0 < eps → eps < 1 →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ (H₀ length δ : ℝ) (N : ℕ), scale^2 ≤ H₀ ∧ 0 ≤ length ∧ 0 < δ ∧
    ∀ (H β : ℝ) (R : ℕ), H₀ ≤ H →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ i : Fin (r.schedule H β R).J,
      let g := (r.schedule H β R).grid hs false i
      100000*(L*ratio*scale+r.s₀+1) < g.coarse →
      ∀ (Sstar : Config g.Y 3 → Config g.X 3),
        g.MinimumFamily r.φ (D.b i.val) r.t.τ (D.incoming false i) Sstar →
      ∀ (p : g.Y) (V : Config g.Y 3) (coarsePhase : Sph 2) (sign : Fin 2),
      V ∈ insertionEvent ratio scale p → Ecut r.t.rate V < 3*r.t.T →
      let V' := insertionMap ψ (ratio*scale) scale frame p
        (baseSite ratio scale p) coarsePhase sign V
      Ecut r.t.rate V' < 3*r.t.T →
      ∀ X X' : Config g.X 3,
        Ecut r.t.rate X < 3*r.t.T → Ecut r.t.rate X' < 3*r.t.T →
        agreesOff (ball (refineCorner g p) (Nat.ceil (3*L*ratio*scale))) X X' →
      (∀ x, g.index x ∈ ball p (Nat.ceil (10*ratio*scale)) →
        dist (X x) (Sstar V x) ≤ scale^(-6 : ℝ) ∧
        dist (X' x) (Sstar V' x) ≤ scale^(-6 : ℝ)) →
      ∀ p' ∈ g.block p, X ∈ insertionEvent ratio scale p' ∧
        ∀ finePhase : Sph 2,
        let P := ball (refineCorner g p) (Nat.ceil (6*L*ratio*scale)+2)
        let Xins := insertionMap ψ (ratio*scale) scale frame p'
          (baseSite ratio scale p') finePhase sign X
        BallPath r.t P ∅ ((D.laws false).U i.castSucc)
          ψ ratio scale frame eps δ length N Xins X'

end SigmaModel
