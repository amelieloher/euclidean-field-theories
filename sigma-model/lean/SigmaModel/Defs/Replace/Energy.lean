module

public import SigmaModel.Defs.Compact.Moves
public import SigmaModel.Defs.Obs.Edges

/-!
# x.cpt.replace-energy (P2:L1258–1264, L1280–1284)
The vector Dirichlet problem uses the same finite bonds as the spin problem.
Real square radii are rounded down as in P2:L961.
-/

@[expose] public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel.Replace

noncomputable section

def radius (r : ℝ) : ℕ := ⌊r⌋₊

def insideBonds {R : ℕ} (A : Finset (Site R R)) : Finset (Bond R) :=
  (A ×ˢ (Finset.univ : Finset (Fin 2))).filter fun e => e.tip ∈ A

def boundaryBonds {R : ℕ} (x : Site R R) (m : ℕ) : Finset (Bond R) :=
  insideBonds (ball x m \ ball x (m - 1))

def touchingBonds {R : ℕ} [NeZero R] (A : Finset (Site R R)) : Finset (Bond R) :=
  Finset.univ.filter fun e => e.1 ∈ A ∨ e.tip ∈ A

def lambda (d : Tests) : ℝ := d.ζ * d.δ ^ (-1 / 4 : ℝ)

def W (lam t : ℝ) : ℝ := t ^ 2 + lam * t ^ p

def scale (lam u : ℝ) : ℝ := 1 + lam * Real.sqrt u

def Xi (d : Tests) (c : ℝ) (a : Amb 3) : ℝ :=
  c * ‖a‖ ^ 2 / 2 + d.ζ * d.B d.δ ‖a‖

def diff {R : ℕ} (v : Site R R → Amb 3) (e : Bond R) : Amb 3 :=
  v e.tip - v e.1

def ambient {R : ℕ} (q : Config (Site R R) 3) : Site R R → Amb 3 :=
  fun x => q x

def energy {R : ℕ} [NeZero R] (lam : ℝ) (v : Site R R → Amb 3)
    (A : Finset (Bond R)) : ℝ :=
  ∑ e ∈ A, W lam ‖diff v e‖

def E {R : ℕ} [NeZero R] (lam : ℝ) (v : Site R R → Amb 3)
    (x : Site R R) (l : ℝ) : ℝ := energy lam v (insideBonds (ball x (radius l)))

def F {R : ℕ} [NeZero R] (lam u : ℝ) (v : Site R R → Amb 3)
    (x : Site R R) (l : ℝ) : ℝ := E lam v x l / scale lam u

def boundaryPower {R : ℕ} [NeZero R] (q : Config (Site R R) 3)
    (x : Site R R) (m : ℕ) (j : ℝ) : ℝ :=
  ∑ e ∈ boundaryBonds x m, chord q e ^ j

def matrixEnergy {R : ℕ} [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ)
    (v : Site R R → Amb 3) : ℝ :=
  (∑ x, ∑ y, K x y * inner ℝ (v x) (v y)) / 2

def lapMatrix (R : ℕ) [NeZero R] : Matrix (Site R R) (Site R R) ℝ :=
  fun x y => ∑ e : Bond R, gradKer (step R R) e x * gradKer (step R R) e y

def objective {R : ℕ} [NeZero R] (d : Tests) (c : ℝ)
    (Kbar : Matrix (Site R R) (Site R R) ℝ) (v : Site R R → Amb 3) : ℝ :=
  matrixEnergy (Kbar - c • lapMatrix R) v + ∑ e : Bond R, Xi d c (diff v e)

/-- P2:L1347. The nonlinear gradient variable has squared norm W. -/
def weightedGradient (lam : ℝ) (a : Amb 3) : Amb 3 :=
  Real.sqrt (scale lam ‖a‖) • a

def cutoff {R : ℕ} (x y : Site R R) (l : ℝ) : ℝ :=
  let dist := max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs
  max 0 (min 1 (2 - 8 * (dist : ℝ) / l))

def localizedGradient {R : ℕ} (lam l : ℝ) (x : Site R R)
    (v : Site R R → Amb 3) (i : Fin 2) : Site R R → Amb 3 :=
  fun y => cutoff x y l • weightedGradient lam (diff v (y,i))

/-- The actual fields and incoming matrices about a central bond. The centre `x` is one of the two
ends of the central bond (P2:L1258). -/
structure Problem (R : ℕ) where
  d : Tests
  U : Config (Site R R) 3 → ℝ
  K : Matrix (Site R R) (Site R R) ℝ
  Kbar : Matrix (Site R R) (Site R R) ℝ
  s₀ : ℕ
  q : Config (Site R R) 3
  x : Site R R
  central : Bond R
  end_mem : central.1 = x ∨ central.tip = x

def Problem.u {R : ℕ} (P : Problem R) : ℝ := chord P.q P.central

def Problem.F {R : ℕ} [NeZero R] (P : Problem R) (l : ℝ) : ℝ :=
  Replace.F (lambda P.d) P.u (ambient P.q) P.x l

def Problem.Quadratic {R : ℕ} [NeZero R] (P : Problem R)
    (c C rate ε : ℝ) : Prop :=
  IsQuadratic c C rate P.K ∧ IsQuadratic c C rate P.Kbar ∧
  SparseDefect ε rate P.K P.Kbar ∧
  ∀ a x y, P.Kbar (x + a) (y + a) = P.Kbar x y

def Problem.Regular {R : ℕ} [NeZero R] (P : Problem R)
    (C rate agr : ℝ) : Prop :=
  IsRegularEnergy P.d.τ C rate P.U ∧ IsScalarHessian P.U P.K ∧
  IncrementMatch true P.d.τ C agr P.s₀ P.U P.U

def Problem.Local {R : ℕ} [NeZero R] (P : Problem R) : Prop :=
  P.d.Valid ∧ P.q ∈ chart (P.d.τ / 8) ∧ P.d.δ ≤ P.u ∧
  (2000 : ℝ) * (P.d.δ ^ (-5 / 4 : ℝ) + P.s₀ + 1) ≤ R ∧
  ∀ e ∈ insideBonds (ball P.x (radius (50 * P.u ^ (-5 / 4 : ℝ)))),
    chord P.q e ≤ 2 * P.u

def Problem.Stationary {R : ℕ} [NeZero R] (P : Problem R) : Prop :=
  ∀ x ∈ ball P.x (radius (6 / P.u)), ∀ v : Amb 3, ‖v‖ ≤ 1 →
    |jet (spinEnergy P.d P.U) P.q ![x] ![v]| ≤ P.d.δ ^ 8

def Problem.Improves {R : ℕ} [NeZero R] (P : Problem R) (M : ℝ) : Prop :=
  ∃ q' : Config (Site R R) 3,
    let A := ball P.x (radius (4 * P.u ^ (-5 / 4 : ℝ)))
    (∀ y ∉ A, q' y = P.q y) ∧ q' ∈ chart (P.d.τ / 8) ∧
    spinEnergy P.d P.U q' ≤ spinEnergy P.d P.U P.q - P.d.δ ^ 20 ∧
    ∀ e ∈ touchingBonds A, chord q' e ≤ M * P.u

end
end SigmaModel.Replace

