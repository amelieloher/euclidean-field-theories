module

public import SigmaModel.Defs.Compact.Tests
public import SigmaModel.Statements.Bg.Gauss.SphereChart
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# x.cpt.incoming, x.cpt.coordinates (P2:L943–1005)

Incoming energy bounds use normalized ambient jets, with repeated labels.
The scalar tangent Hessian and cut-grid prediction are separate hypotheses.
A conditional minimum is specified by a relation on the moving tangent ball.
-/

@[expose] public section

open scoped Matrix ContDiff

namespace SigmaModel.Compact

noncomputable section

def unitSpin {n : ℕ} (v : Amb n) (hv : v ≠ 0) : Sph n :=
  ⟨hat v, by
    rw [Metric.mem_sphere, dist_zero_right, hat, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩

def ambientChart {X : Type*} {n : ℕ} (D : Set (Config X n)) :
    Set (X → Amb n) :=
  {v | ∃ h : ∀ x, v x ≠ 0, (fun x => unitSpin (v x) (h x)) ∈ D}

def normalizedExtension {X : Type*} {n : ℕ} {E : Type*} [Zero E]
    (U : Config X n → E) (v : X → Amb n) : E := by
  classical
  exact if h : ∀ x, v x ≠ 0 then U (fun x => unitSpin (v x) (h x)) else 0

def jet {X E : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Config X n → E) (q : Config X n) {m : ℕ}
    (I : Fin m → X) (v : Fin m → Amb n) : E :=
  iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (q x : Amb n))
    (fun j => Pi.single (I j) (v j))

def diameter {R m : ℕ} (I : Fin m → Site R R) : ℕ :=
  ⨆ j, ⨆ k, siteDist (I j) (I k)

def quadratic {X : Type*} [Fintype X] (K : Matrix X X ℝ) (f : X → ℝ) : ℝ :=
  ∑ x, ∑ y, f x * K x y * f y

def spinQuadratic {X : Type*} [Fintype X] {n : ℕ}
    (K : Matrix X X ℝ) (q : Config X n) : ℝ :=
  (∑ x, ∑ y, K x y * inner ℝ (q x : Amb n) (q y : Amb n)) / 2

def remainder {X : Type*} [Fintype X] {n : ℕ}
    (K : Matrix X X ℝ) (U : Config X n → ℝ) (q : Config X n) : ℝ :=
  U q - spinQuadratic K q

def dirichlet {R : ℕ} [NeZero R] (f : Site R R → ℝ) : ℝ :=
  ∑ e : Bond R, (f e.tip - f e.1) ^ 2

def IsQuadratic {R : ℕ} [NeZero R] (c C rate : ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) : Prop :=
  K.transpose = K ∧ (∀ x, ∑ y, K x y = 0) ∧
  (∀ f, 2 * c * dirichlet f ≤ quadratic K f) ∧
  ∀ x y, |K x y| ≤ C * Real.exp (-2 * rate * siteDist x y)

def IsScalarHessian {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (U : Config X n → ℝ) (K : Matrix X X ℝ) : Prop :=
  ∀ (e : Sph n) (x y : X) (v w : Bg.SpinTangent e),
    jet U (fun _ => e) ![x, y] ![(v : Amb n), (w : Amb n)] =
      K x y * inner ℝ (v : Amb n) (w : Amb n)

def IsRegularEnergy {R n : ℕ} [NeZero R] (τ C rate : ℝ)
    (U : Config (Site R R) n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (normalizedExtension U) (ambientChart (chart τ)) ∧
  (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q) ∧
  (∀ q ∈ chart τ, ∀ (m : ℕ), 1 ≤ m → m ≤ 4 →
    ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
      |jet U q I v| ≤ C * Real.exp (-rate * diameter I)) ∧
  (∀ q ∈ chart τ, ∀ q' ∈ chart τ, ∀ (m : ℕ), 1 ≤ m → m ≤ 3 →
    ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
      ∀ j s, (∀ x, siteDist x (I j) ≤ s → q x = q' x) →
        |jet U q I v - jet U q' I v| ≤ C * Real.exp (-rate * s))

def IncrementMatch {R R' n : ℕ} [NeZero R] [NeZero R']
    (sameGrid : Bool) (τ C rate : ℝ) (s₀ : ℕ) (U : Config (Site R R) n → ℝ)
    (U' : Config (Site R' R') n → ℝ) : Prop :=
  ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (s : ℕ),
    s₀ ≤ s → ∀ (m : Match A A' s), m.sameGrid = sameGrid →
      ∀ (q₀ q₁ : Config (Site R R) n) (v₀ v₁ : Config (Site R' R') n),
      q₀ ∈ chart τ → q₁ ∈ chart τ → v₀ ∈ chart τ → v₁ ∈ chart τ →
      (∀ x ∉ A, q₀ x = q₁ x) → (∀ x ∉ A', v₀ x = v₁ x) →
      m.agree q₀ v₀ → m.agree q₁ v₁ →
      |(U q₁ - U q₀) - (U' v₁ - U' v₀)| ≤ C * A.card * Real.exp (-rate * s)

def SparseDefect {R : ℕ} [NeZero R] (ε rate : ℝ)
    (K Kbar : Matrix (Site R R) (Site R R) ℝ) : Prop :=
  ∀ x l, 1 ≤ l → 4 * l ≤ R →
    ∑ z ∈ ball x l, (⨆ y, Real.exp (2 * rate * siteDist z y) *
      |K z y - Kbar z y| ^ 2) ≤ ε ^ 2 * l

def Grid.A (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) :
    Matrix g.X g.X ℝ :=
  K + (g.Q φ).transpose * g.Q φ

def Grid.C (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) :
    Matrix g.X g.X ℝ := (g.A φ K)⁻¹

def Grid.P (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) :
    Matrix g.X g.Y ℝ := g.C φ K * (g.Q φ).transpose

def Grid.PredictionBound (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (c C : ℝ) :
    Prop :=
  ∀ x Y μ, |g.P φ K x Y| + g.L * |g.P φ K (x + step g.fine g.fine μ) Y -
    g.P φ K x Y| ≤ C * Real.exp (-c * siteDist (g.index x) Y)

def Grid.predict {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (V : Config g.Y n) (x : g.X) : Amb n :=
  ∑ Y, g.P φ K x Y • (V Y : Amb n)

def Grid.T {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (V : Config g.Y n) (x : g.X) : Amb n :=
  hat (g.predict φ K V x)

def Grid.majorant {n : ℕ} (g : Grid) (rate : ℝ) (V : Config g.Y n) (x : g.X) : ℝ :=
  ∑ e : Bond g.coarse, Real.exp (-rate * bondDistance (g.index x) e) * chord V e

/-- Frame-free graph coordinates; the norm constraint belongs to the minimum relation. -/
abbrev TangentCoords {X : Type*} {n : ℕ} (T : Config X n) :=
  ∀ x, Bg.SpinTangent (T x)

def movingChart {X : Type*} {n : ℕ} {T : Config X n} (z : TangentCoords T) :
    X → Amb n := fun x => Bg.spinGraphChart (T x) (z x)

def Grid.W {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (b : ℝ)
    (U : Config g.X n → ℝ) (V : Config g.Y n) {T : Config g.X n}
    (z : TangentCoords T) : ℝ :=
  normalizedExtension (fun q => U q + g.Wzero φ q V) (movingChart z) +
    (∑ x, Real.log (1 - ‖z x‖ ^ 2)) / (2 * b)

def Grid.IsMinimum {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (b τ : ℝ)
    (K : Matrix g.X g.X ℝ) (U : Config g.X n → ℝ) (V : Config g.Y n)
    (S : Config g.X n) : Prop :=
  ∃ (T : Config g.X n), (∀ x, (T x : Amb n) = g.T φ K V x) ∧
    ∃ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ / 32) ∧
      (∀ x, (S x : Amb n) = movingChart z x) ∧
      ∀ z' : TangentCoords T, (∀ x, ‖z' x‖ ≤ τ / 32) →
        g.W φ b U V z ≤ g.W φ b U V z'

/-- The reference energy is invariant under translations and square symmetries. -/
def ReferenceSymmetry {R n : ℕ} (τ : ℝ) (U : Config (Site R R) n → ℝ) : Prop :=
  (∀ a, ∀ q ∈ chart τ, U (fun x => q (x + a)) = U q) ∧
  (∀ q ∈ chart τ, U (fun x => q (-x.1, x.2)) = U q) ∧
  (∀ q ∈ chart τ, U (fun x => q (x.2, x.1)) = U q)

/-- A centre field is equivariant, local in blocks and smooth on the coarse chart.
Its values outside that chart are used only through local extensions. -/
def Grid.LocalCentres {n : ℕ} (g : Grid) (τ : ℝ) (j : ℕ)
    (S : Config g.Y n → Config g.X n) : Prop :=
  (∀ V ∈ chart (4 * τ), ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
    S (rotConfig a V) = rotConfig a (S V)) ∧
  (∀ V V' : Config g.Y n, ∀ x,
    (∀ Y ∈ ball (g.index x) j, V Y = V' Y) → S V x = S V' x) ∧
  ∀ x, ContDiffOn ℝ ∞
    (normalizedExtension (fun V => (S V x : Amb n))) (ambientChart (chart (4 * τ)))

/-- Corresponding fine offsets on a matched pair of coarse patches. -/
def Grid.MatchedSites (g g' : Grid) (x : g.X) (x' : g'.X) (s : ℕ)
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s) : Prop :=
  g.L = g'.L ∧
  ∀ j : Fin 2,
    let Y := if j = 0 then (g.index x).1.val else (g.index x).2.val
    let Y' := if j = 0 then (g'.index x').1.val else (g'.index x').2.val
    let a := (if j = 0 then x.1.val else x.2.val) - axisStart g.L g.remainder Y
    let a' := (if j = 0 then x'.1.val else x'.2.val) - axisStart g'.L g'.remainder Y'
    g.width Y = g'.width Y' ∧
      (if m.sign j = 1 then a = a' else a + a' + 1 = g.width Y) ∧
      (m.sameGrid = false ∨ m.shift j ≠ 0 ∨ m.sign j ≠ 1 →
        g.remainder ≤ Y ∧ g'.remainder ≤ Y')

/-- The data of an incoming observation, with its reference supplied separately. -/
structure Incoming (g : Grid) (n : ℕ) where
  U : Config g.X n → ℝ
  K : Matrix g.X g.X ℝ

def Incoming.Valid {g : Grid} {n : ℕ} (I : Incoming g n)
    (φ : ℝ → ℝ) (τ C rate cstar Cstar csp η : ℝ) (s₀ : ℕ) : Prop :=
  IsRegularEnergy τ C rate I.U ∧ IsScalarHessian I.U I.K ∧
  IsQuadratic cstar Cstar csp I.K ∧ g.PredictionBound φ I.K cstar Cstar ∧
  IncrementMatch true τ C η s₀ I.U I.U

def Grid.CentreJetBound {n : ℕ} (g : Grid) (τ C rate : ℝ)
    (S : Config g.Y n → Config g.X n) (r : ℕ) : Prop :=
  ∀ V ∈ chart τ, ∀ x m, 1 ≤ m → m ≤ r →
    ∀ (I : Fin m → g.Y) (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
      ‖jet (fun W => (S W x : Amb n)) V I v‖ ≤
        C * Real.exp (-rate * diameter (Fin.cons (g.index x) I))

def Grid.MinimumFamily {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (b τ : ℝ)
    (I : Incoming g n) (Sstar : Config g.Y n → Config g.X n) : Prop :=
  ∀ V ∈ chart (8 * τ), g.IsMinimum φ b τ I.K I.U V (Sstar V)

/-- All chart coordinates read by the minimization are inside the domain of U. -/
def Grid.CoordinateDomain {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (K : Matrix g.X g.X ℝ) (τ : ℝ) : Prop :=
  ∀ V : Config g.Y n, V ∈ chart (8 * τ) →
    (∀ x, 3 / 4 < ‖g.predict φ K V x‖) ∧
    ∀ (T : Config g.X n), (∀ x, (T x : Amb n) = g.T φ K V x) →
      ∀ (z : TangentCoords T), (∀ x, ‖z x‖ ≤ τ / 32) →
        ∃ q : Config g.X n, (∀ x, (q x : Amb n) = movingChart z x) ∧
          q ∈ chart (τ / 2) ∧ ∀ Y, 3 / 4 < ‖g.mean φ q Y‖

/-- Plane precision and inverse relation on the repeated cut grid,
used by l.clk.pred (P2:L2355–2379). No inverse is selected. -/
def Grid.liftA (g : Grid) (φ : ℝ → ℝ) (K : Lattice → Lattice → ℝ)
    (x y : Lattice) : ℝ :=
  K x y + if g.liftIndex x = g.liftIndex y then
    g.liftQ φ (g.liftIndex x) x * g.liftQ φ (g.liftIndex y) y
  else 0

def Grid.IsLiftInverse (g : Grid) (φ : ℝ → ℝ) (K C : Lattice → Lattice → ℝ) : Prop :=
  ∀ x y,
    HasSum (fun z => g.liftA φ K x z * C z y) (if x = y then 1 else 0) ∧
    HasSum (fun z => C x z * g.liftA φ K z y) (if x = y then 1 else 0)

def Grid.liftP (g : Grid) (φ : ℝ → ℝ) (C : Lattice → Lattice → ℝ)
    (x Y : Lattice) : ℝ :=
  ∑' y, C x y * g.liftQ φ Y y

/-- Reference centres commute with block translations and the square group,
including translations across the periodic cut (P2:L1078–1082). -/
def Grid.ReferenceCentres {n : ℕ} (g : Grid) (τ : ℝ)
    (S : Config g.Y n → Config g.X n) : Prop :=
  (∀ a : g.Y, ∀ V ∈ chart (4 * τ), ∀ x : g.X,
    S (fun Y => V (Y + a)) x =
      S V (x + ((g.L * a.1.val : ZMod g.fine), (g.L * a.2.val : ZMod g.fine)))) ∧
  (∀ V ∈ chart (4 * τ), ∀ x : g.X,
    S (fun Y => V (-Y.1, Y.2)) x =
      S V ((g.L : ZMod g.fine) - 1 - x.1, x.2)) ∧
  ∀ V ∈ chart (4 * τ), ∀ x : g.X,
    S (fun Y => V (Y.2, Y.1)) x = S V (x.2, x.1)

end
end SigmaModel.Compact
