module

public import SigmaModel.Defs.Compact.Energy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# b.cpt.fold-contract (P2:L1023–1027, L1080, L1212)

The folded cap contraction is chord-nonexpanding. A rectangular retraction
on a torus may be used only when there is room for its return interval, or
on the whole axis. The local force proof uses an inscribed square.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel

noncomputable section

def compactFoldContract {n : ℕ} (e q : Sph n) (t : ℝ) : Amb n :=
  let v := Real.arccos (inner ℝ (e : Amb n) (q : Amb n))
  let a := min (min v (Real.pi - v)) (Real.pi / 4)
  Real.cos (t * a) • (e : Amb n) +
    Real.sin (t * a) • hat ((q : Amb n) - inner ℝ (e : Amb n) (q : Amb n) • (e : Amb n))

def CompactFoldContract.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ e q q' : Sph n,
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖compactFoldContract e q t‖ = 1 ∧
      ‖compactFoldContract e q t - compactFoldContract e q' t‖ ≤
        ‖(q : Amb n) - (q' : Amb n)‖ ∧
      ‖deriv (compactFoldContract e q) t‖ ≤ C * ‖(q : Amb n) - (e : Amb n)‖) ∧
    compactFoldContract e q 0 = (e : Amb n) ∧
    (Real.arccos (inner ℝ (e : Amb n) (q : Amb n)) ≤ Real.pi / 4 →
      compactFoldContract e q 1 = q)

def CompactBoxRetraction.Stmt : Prop :=
  ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ (x : Site R R) (r : ℕ),
    4 * r ≤ R ∨ R ≤ 2 * r + 1 →
    ∃ f : Site R R → Site R R,
      (∀ y, f y ∈ ball x r) ∧ (∀ y ∈ ball x r, f y = y) ∧
      (∀ y μ, siteDist (f y) (f (y + step R R μ)) ≤ 1) ∧
      ∀ y, siteDist x (f y) ≤ siteDist x y

end
end SigmaModel
