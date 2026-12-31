module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Defs.Drift.Map

/-!
# Cut-grid matrix data
x.clk.strip, x.clk.shortlift, a.clk.step, P2:L2313–2360.
Uses the Compact finite and plane grid operators and the Paper 1 strip norm.
-/

@[expose] public section

open scoped Matrix ENNReal ContDiff

namespace SigmaModel.Pred

open Compact

noncomputable section

/-- Graph distance to the nearer of the two cuts, including wrapped sites. -/
def cutDistance {R : ℕ} (x : Site R R) : ℕ :=
  min (siteDist x (0, x.2)) (siteDist x (x.1, 0))

def stripWeight {R : ℕ} (L : ℕ) (α D : ℝ) (x : Site R R) : ℝ :=
  Real.exp (-α * cutDistance x / L) + D * Real.exp (-α * cutDistance x)

def planeFold (R : ℕ) (K : Lattice → Lattice → ℝ) : Matrix (Site R R) (Site R R) ℝ :=
  foldKernel (Periods.square R R).lift (Periods.square R R).proj K

/-- All shortest representatives of a displacement, counting ties on even sides. -/
def shortestCount (R : ℕ) (z : Site R R) : ℕ :=
  ((Finset.Icc (-(R : ℤ)) R).product (Finset.Icc (-(R : ℤ)) R) |>.filter
    (fun a => (Periods.square R R).proj ![a.1, a.2] = z ∧
      stepNorm ![a.1, a.2] = siteDist 0 z)).card

def shortestLift (R : ℕ) (D : Matrix (Site R R) (Site R R) ℝ)
    (x y : Lattice) : ℝ :=
  let T := Periods.square R R
  if stepNorm (y - x) = siteDist 0 (T.proj (y - x)) then
    D (T.proj x) (T.proj y) / shortestCount R (T.proj (y - x))
  else 0

def liftedK (R : ℕ) (κ : Lattice → ℝ) (K : Matrix (Site R R) (Site R R) ℝ) :
    Lattice → Lattice → ℝ :=
  convKer κ + shortestLift R (K - planeFold R (convKer κ))

def StripBound {R : ℕ} (L : ℕ) (α A D rate : ℝ)
    (K Kbar : Matrix (Site R R) (Site R R) ℝ) : Prop :=
  ∀ x y, |K x y - Kbar x y| ≤ A / L * stripWeight L α D x *
    Real.exp (-rate * siteDist x y)

/-- Reference bound of `κ` relative to `κ₀`, P2:L2329–2332. Here `κ₀` is any free form of the class
`F`; that it is the free tower is stated separately, in `Stiff.Chain.Exports.freeTower`. -/
def ReferenceBound (F : FormClass) (h C b : ℝ) (κ κ₀ : Lattice → ℝ) : Prop :=
  IsForm F κ₀ ∧
  Summable (fun x => |κ₀ x| * Real.exp (h * stepNorm x)) ∧
  Summable (fun x => |κ x| * Real.exp (h * stepNorm x)) ∧
  (∑' x, κ x) = 0 ∧
  (∀ x, κ (quarterTurn x) = κ x ∧ κ (swapAxes x) = κ x) ∧
  driftStripNorm (κ - κ₀) h ≤ ENNReal.ofReal (C / b)

/-- The finite step's regularity before the estimates of l.clk.pred are proved.
The conditions between systems are the existing Compact.IncrementMatch. -/
def StepRegular {R n : ℕ} [NeZero R] (τ rate b : ℝ)
    (M : ℕ → ℝ) (M' p : ℝ) (U : Config (Site R R) n → ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) : Prop :=
  ContDiffOn ℝ ∞ (normalizedExtension U) (ambientChart (chart τ)) ∧
  (∀ a : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig a q) = U q) ∧
  IsScalarHessian U K ∧
  ∀ m : ℕ, 1 ≤ m → m ≤ 8 →
    ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
    ∀ q ∈ chart τ,
      |jet (remainder K U) q I v| ≤ M (max 4 m) * Real.exp (-rate * diameter I) ∧
      ∀ q' ∈ chart τ, ∀ j l, (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
        |jet (remainder K U) q I v - jet (remainder K U) q' I v| ≤
          Real.exp (-rate * l) * (if m < 8 then M' else b ^ p)

/-- A directed lattice edge: its initial site and its axis. -/
abbrev Edge := Lattice × Fin 2

/-- The difference `∇f` along an edge. -/
def grad (f : Lattice → ℝ) (e : Edge) : ℝ :=
  f (e.1 + unitStep e.2) - f e.1

/-- The adjoint `∇*` of `grad`, the negative of the usual divergence. P2:L2374. -/
def div (g : Edge → ℝ) (x : Lattice) : ℝ :=
  ∑ j, (g (x - unitStep j, j) - g (x, j))

/-- The quadratic form `⟨f, K f⟩` of a plane kernel. -/
def planeQuadratic (K : Lattice → Lattice → ℝ) (f : Lattice → ℝ) : ℝ :=
  ∑' x, f x * (∑' y, K x y * f y)

/-- The Dirichlet form: the sum of `(∇f)²` over all edges. -/
def planeDirichlet (f : Lattice → ℝ) : ℝ :=
  ∑' e : Edge, (grad f e) ^ 2

def momentBound (K : Lattice → Lattice → ℝ) (a M : ℝ) : Prop :=
  ∀ x, Summable (fun y => |K x y| * (stepNorm (x - y) : ℝ)^2 *
    Real.exp (a * stepNorm (x - y))) ∧
    (∑' y, |K x y| * (stepNorm (x - y) : ℝ)^2 *
      Real.exp (a * stepNorm (x - y))) ≤ M

/-- Weighted norm bounds with explicit summability, for site or edge data. -/
def WeightedData {X : Type} (pos : X → Lattice) (χ : Lattice → ℝ) (f : X → ℝ)
    (m₂ mSup : ℝ) : Prop :=
  Summable (fun x => (χ (pos x) * f x)^2) ∧
  (∑' x, (χ (pos x) * f x)^2) ≤ m₂^2 ∧
  ∀ x, |χ (pos x) * f x| ≤ mSup

def weight (L : ℕ) (a : ℝ) (z : Lattice) (height : ℝ) (x : Lattice) : ℝ :=
  Real.exp (min height (a * stepNorm (x - z) / L))

def PlanePredictionBound (g : Grid) (φ : ℝ → ℝ) (C : Lattice → Lattice → ℝ)
    (a B : ℝ) : Prop :=
  ∀ x Y μ, |g.liftP φ C x Y| + g.L *
    |g.liftP φ C (x + unitStep μ) Y - g.liftP φ C x Y| ≤
      B * Real.exp (-a * stepNorm (g.liftIndex x - Y))

/-- The incoming pair of energies and their common reference (P2:L2313–2338).
The size and cutoff choices are separate guards of the lemmas that use them.
The reference has no strip discrepancy, including at level zero. -/
def StepAssumptions {n : ℕ} (g gbar : Grid) (I : Incoming g n) (Ibar : Incoming gbar n)
    (F : FormClass) (κ κ₀ : Lattice → ℝ) (h C_L b τ csp η α A D rate : ℝ)
    (M : ℕ → ℝ) (M' p : ℝ) (s₀ : ℕ) : Prop :=
  g.Legal ∧ gbar.Legal ∧ gbar.L = g.L ∧ gbar.remainder = 0 ∧ g.fine ≤ gbar.fine ∧
  StepRegular τ csp b M M' p I.U I.K ∧ StepRegular τ csp b M M' p Ibar.U Ibar.K ∧
  ReferenceSymmetry τ Ibar.U ∧
  IncrementMatch true τ 1 η s₀ I.U I.U ∧
  IncrementMatch true τ 1 η s₀ Ibar.U Ibar.U ∧
  IncrementMatch false τ 1 η s₀ I.U Ibar.U ∧
  ReferenceBound F h C_L b κ κ₀ ∧
  Ibar.K = planeFold gbar.fine (convKer κ) ∧
  I.K.transpose = I.K ∧ (∀ x, ∑ y, I.K x y = 0) ∧
  StripBound g.L α A D rate I.K (planeFold g.fine (convKer κ))

/-- Absolute convergence and equality of both products of two plane matrices. -/
def IsPlaneInverse (A C : Lattice → Lattice → ℝ) : Prop :=
  ∀ x y, HasSum (fun z => A x z * C z y) (kerOne x y) ∧
    HasSum (fun z => C x z * A z y) (kerOne x y)

def PlaneForm (c B rate : ℝ) (K : Lattice → Lattice → ℝ) : Prop :=
  (∀ x y, K x y = K y x) ∧ (∀ x, HasSum (K x) 0) ∧
  (∀ x y, |K x y| ≤ B * Real.exp (-rate * stepNorm (x - y))) ∧
  ∀ f : Lattice → ℝ, (Function.support f).Finite →
    c * planeDirichlet f ≤ planeQuadratic K f ∧
    planeQuadratic K f ≤ B * planeDirichlet f

def PlanePrecision (L : ℕ) (c B rate : ℝ) (A : Lattice → Lattice → ℝ) : Prop :=
  (∀ x y, A x y = A y x) ∧
  (∀ x, Summable (fun y => |A x y|) ∧ (∑' y, |A x y|) ≤ B) ∧
  momentBound A (rate / L) B ∧
  ∀ f : Lattice → ℝ, (Function.support f).Finite →
    c * (planeDirichlet f + (∑' x, f x^2) / (L : ℝ)^2) ≤ planeQuadratic A f

def PlanePeriodic (g : Grid) (K : Lattice → Lattice → ℝ) : Prop :=
  ∀ x y z, K (x + g.fine • z) (y + g.fine • z) = K x y

/-- The edge divergence form with absolute convergence on finitely supported tests. -/
def DivergenceForm (D : Lattice → Lattice → ℝ) (B : Edge → Edge → ℝ) : Prop :=
  ∀ f h : Lattice → ℝ, (Function.support f).Finite → (Function.support h).Finite →
    (∑' x, f x * (∑' y, D x y * h y)) =
      ∑' e, grad f e * (∑' e', B e e' * grad h e')

/-- Equation in counting ℓ², with the matrix product read as an absolutely convergent sum. -/
def Solves (A : Lattice → Lattice → ℝ) (u f : Lattice → ℝ) (g : Edge → ℝ) : Prop :=
  Summable (fun x => u x ^ 2) ∧
  ∀ x, HasSum (fun y => A x y * u y) (f x + div g x)

def GridSchur (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) : Matrix g.Y g.Y ℝ :=
  1 - g.Q φ * g.P φ K

def LiftSchur (g : Grid) (φ : ℝ → ℝ) (C : Lattice → Lattice → ℝ) :
    Lattice → Lattice → ℝ :=
  kerOne - kerMul (g.liftQ φ) (g.liftP φ C)

end

end SigmaModel.Pred
