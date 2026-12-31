module

public import SigmaModel.Statements.Grad.LiftParts
public import SigmaModel.Proofs.Grad.TaylorJetsZero.Calculus

/-!
# The objects of the incoming energy along a mixed direction, for `GradTaylorJetsZero`

P2:L3110–3121. The coarse field and the fine coordinates are taken as ambient variables.
The prediction, the transported frame, the fine spin, the block mean and the explicit
quartic terms are literal functions of them.  A `Setup` carries the data of the base field
and the directions; `Setup.path` is the affine path along the directions.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.LiftFlatScore

variable {g : Grid} {d : ℕ}

/-- Ambient coarse field and fine coordinates. -/
abbrev Amb2 (g : Grid) (d : ℕ) := (g.Y → Amb (d+1)) × (g.X → Amb d)

variable (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)

def predv (y : g.X) (r : Amb2 g d) : Amb (d+1) :=
  ∑ Y, g.P D.φ D.incoming.K y Y • hat (r.1 Y)

def pdir (y : g.X) (r : Amb2 g d) : Amb (d+1) := hat (predv D y r)

def fr (y : g.X) (r : Amb2 g d) : Amb (d+1) :=
  transport (D.pred V y) (pdir D y r) (E y (r.2 y))

/-- `√(1-|z|²) - 1`. -/
def kap (y : g.X) (r : Amb2 g d) : ℝ := Real.sqrt (1 - ‖r.2 y‖^2) - 1

def spin (y : g.X) (r : Amb2 g d) : Amb (d+1) :=
  pdir D y r + kap y r • pdir D y r + fr D V E y r

/-- `κ + (1 - |PV|)`, the radial part of the displacement from the prediction. -/
def mu (y : g.X) (r : Amb2 g d) : ℝ := kap y r + (1 - ‖predv D y r‖)

def bmean (Y : g.Y) (r : Amb2 g d) : Amb (d+1) := ∑ y, g.Q D.φ Y y • spin D V E y r

/-- The quartic part of the observation energy of one block. -/
def obs (Y : g.Y) (r : Amb2 g d) : ℝ :=
  -(1 - ‖bmean D V E Y r‖)^2/2 +
    (1 - ‖bmean D V E Y r‖) * (1 - inner ℝ (hat (r.1 Y)) (hat (bmean D V E Y r)))

/-- The quartic part of the kinetic energy of a pair of sites. -/
def pair (y y' : g.X) (r : Amb2 g d) : ℝ :=
  mu D y' r * inner ℝ (fr D V E y r) (pdir D y' r - pdir D y r) +
    mu D y r * mu D y' r * inner ℝ (pdir D y r) (pdir D y' r) / 2

/-- The logarithm of the area element of one site. -/
def area (y : g.X) (r : Amb2 g d) : ℝ := Real.log (1 - ‖r.2 y‖^2)

/-- The base data, a centre block and the directions of one mixed jet, scaled by `lam`. -/
structure Setup (d : ℕ) (a B κ : ℝ) where
  g : Grid
  D : ConditionalData g d
  V : Config g.Y (d+1)
  E : Frame d g.X
  X : g.Y
  j : ℕ
  I : Fin j → g.X ⊕ g.Y
  v : Fin j → Amb d × Amb (d+1)
  lam : Fin j → ℝ
  hj : j ≤ 3
  hP : ∀ y Y, |g.P D.φ D.incoming.K y Y| ≤ B * Real.exp (-a * siteDist (g.index y) Y)
  hP1 : ∀ y, ∑ Y, g.P D.φ D.incoming.K y Y = 1
  hpred : ∀ y, 3/4 ≤ ‖g.predict D.φ D.incoming.K V y‖
  hE : Stiff.IsFrame (D.pred V) E
  hv : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1
  hlam : ∀ i, 0 ≤ lam i ∧ lam i ≤ Real.exp (κ * siteDist X (Stiff.blockLabel g (I i)))

namespace Setup

variable {a B κ : ℝ} (S : Setup d a B κ)

/-- The weight of a block seen from the centre. -/
def om (Y : S.g.Y) : ℝ := Real.exp (κ * siteDist S.X Y)

def base : Amb2 S.g d := (fun Y => (S.V Y : Amb (d+1)), 0)

def coarseDir (Y : S.g.Y) (i : Fin S.j) : Amb (d+1) :=
  if S.I i = Sum.inr Y then S.lam i • (S.v i).2 else 0

def fineDir (y : S.g.X) (i : Fin S.j) : Amb d :=
  if S.I i = Sum.inl y then S.lam i • (S.v i).1 else 0

def path (t : Fin S.j → ℝ) : Amb2 S.g d :=
  (fun Y => (S.V Y : Amb (d+1)) + ∑ i, t i • S.coarseDir Y i,
    fun y => ∑ i, t i • S.fineDir y i)

theorem path_zero : S.path 0 = S.base := by
  refine Prod.ext (funext fun Y => ?_) (funext fun y => ?_) <;> simp [path, base]

theorem path_continuous : Continuous S.path := by
  unfold path
  fun_prop

end Setup

end SigmaModel.GradTaylorJetsZero

end
