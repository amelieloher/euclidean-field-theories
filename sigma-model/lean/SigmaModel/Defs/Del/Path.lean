module

public import SigmaModel.Defs.Del.Insertion
public import SigmaModel.Defs.Join.Lattice
public import SigmaModel.Defs.Compact.Moves

/-!
# x.del.path, l.del.balls, P2:L3912–3922
Finite chains of arcs and prescribed profile jumps in a fixed square. The
arc parameter is actual length in maximum sitewise spherical distance.
-/

@[expose] public section

namespace SigmaModel.Del

open Compact

noncomputable section

variable {R : ℕ} [NeZero R]

def affectsCutoff (t : Tests) (P : Finset (Site R R)) (x : Site R R) : Prop :=
  ∃ e : Bond R, (e.1 ∈ P ∨ e.tip ∈ P) ∧ bondDistance x e ≤ t.rcut

/-- Every configuration within `δ` of `q` lies in the chart, on every bond of the torus, and has the
cutoffs affected by `P` equal to one. The text (P2:L3916) asks for margins of `I_p` and of these
cutoffs only. The chart condition on the whole torus is more; for the paper's parameters it is
implied by P2:L905 and L1686. -/
def marginAt (t : Tests) (P : Finset (Site R R)) (δ : ℝ) (q : Spins R 3) : Prop :=
  ∀ v : Spins R 3, dist q v < δ →
    v ∈ chart t.τ ∧ ∀ x, affectsCutoff t P x → t.χ v x = 1

def marginInsertion (D s : ℝ) (p : Site R R) (δ : ℝ) (q : Spins R 3) : Prop :=
  ∀ v : Spins R 3, dist q v < δ → v ∈ insertionEvent D s p

def profileJump (ψ : ℝ → ℝ) (D s : ℝ) (frame : Sph 3 → Sph 3)
    (faces : Finset (Site R R)) (E : Spins R 3 → ℝ) (M eps δ : ℝ)
    (q q' : Spins R 3) : Prop :=
  ∃ p ∈ faces, ∃ (phase : Sph 2) (sign : Fin 2) (flat high : Spins R 3),
    ((q = flat ∧ q' = high) ∨ (q' = flat ∧ q = high)) ∧
    high = insertionMap ψ (D*s) s frame p (baseSite D s p)
      phase sign flat ∧
    marginInsertion D s p δ flat ∧ E flat ≤ M - 4*Real.pi + 5*eps

def compactArc (t : Tests) (P : Finset (Site R R)) (E : Spins R 3 → ℝ)
    (height δ length : ℝ) (q q' : Spins R 3) : Prop :=
  0 ≤ length ∧ ∃ v : ℝ → Spins R 3, v 0 = q ∧ v length = q' ∧
    (∀ a ∈ Set.Icc 0 length, agreesOff P q (v a) ∧
      marginAt t P δ (v a) ∧ E (v a) ≤ height) ∧
    ∀ a ∈ Set.Icc 0 length, ∀ b ∈ Set.Icc 0 length, ∀ x,
      InnerProductGeometry.angle (v a x : Amb 3) (v b x : Amb 3) ≤ |a-b|

def BallPath (t : Tests) (P faces : Finset (Site R R)) (U : Spins R 3 → ℝ)
    (ψ : ℝ → ℝ) (D s : ℝ) (frame : Sph 3 → Sph 3) (eps δ length : ℝ)
    (N : ℕ) (q q' : Spins R 3) : Prop :=
  let E := spinEnergy t U
  let M := max (E q) (E q')
  ∃ m ≤ N, ∃ v : Fin (m+1) → Spins R 3, ∃ len : Fin m → ℝ,
    v 0 = q ∧ v (Fin.last m) = q' ∧ (∀ j, 0 ≤ len j) ∧ (∑ j, len j) ≤ length ∧
    (∀ j, agreesOff P q (v j) ∧ marginAt t P δ (v j) ∧ E (v j) ≤ M+4*eps) ∧
    ∀ j, compactArc t P E (M+4*eps) δ (len j) (v j.castSucc) (v j.succ) ∨
      profileJump ψ D s frame faces E M eps δ (v j.castSucc) (v j.succ)

end
end SigmaModel.Del
