module

public import SigmaModel.Statements.Bg.Gauss.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# b.jet-norm

x.s45.smoothnorm, x.s45.centre, l.exp.prediction and p.exp.log use factorial jets and
products (L1074–1079, L1336–1376, L1536–1551, L1721–1741).
p.exp.product/density uses derivatives of inverse, log determinant and exponential
(L1507–1514). l.step.contract/short and /long use chain rules through order eight in
scaled charts (L1826–1883). The remainder comparison at L6949–6957 uses orders seven
and eight. b.rot-deriv-bounds and the lift at L3888 use arbitrary fixed order.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.Bg

/-- Nonnegativity, including zeroth-order jets. -/
def JetNormNonneg.Stmt : Prop :=
  ∀ {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℕ) (f : V → W) (x : V), 0 ≤ jetNorm r f x

/-- Order zero is the norm of the value. -/
def JetNormZero.Stmt : Prop :=
  ∀ {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (x : V), jetNorm 0 f x = ‖f x‖

/-- Addition of local terms with the same data (L6959). The two terms are smooth
at x through the order used by the caller. -/
def JetNormAdd.Stmt : Prop :=
  ∀ {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℕ) (f g : V → W) (x : V),
    ContDiffAt ℝ r f x → ContDiffAt ℝ r g x →
    jetNorm r (fun v => f v + g v) x ≤ jetNorm r f x + jetNorm r g x

/-- Constant-one submultiplicativity at a smooth point. It applies to real and
complex factors, including the complex remainder argument at L6973–6975. The
declaration `jet_mul_le` proves the global real instance. -/
def JetNormMul.Stmt : Prop :=
  ∀ {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedRing A]
    [NormedAlgebra ℝ A] (r : ℕ) (f g : V → A) (x : V),
    ContDiffAt ℝ r f x → ContDiffAt ℝ r g x →
    jetNorm r (fun v => f v * g v) x ≤ jetNorm r f x * jetNorm r g x

/-- Products by a bounded bilinear map: scalar products, multiples of a vector, matrix products. -/
def JetNormBilinear.Stmt : Prop :=
  ∀ {V W₁ W₂ W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : W₁ →L[ℝ] W₂ →L[ℝ] W) (r : ℕ)
    (f : V → W₁) (g : V → W₂) (x : V),
    ContDiffAt ℝ r f x → ContDiffAt ℝ r g x →
    jetNorm r (fun v => B (f v) (g v)) x ≤ ‖B‖ * (jetNorm r f x * jetNorm r g x)

/-- Chain rule in scaled coordinates. C depends only on r. l.exp.prediction and
l.step.contract supply smoothness of the local chart maps and coefficient functions.
The inner jet is centered at its value, so the bound depends on its positive-order
derivatives even when its value is large. -/
def JetNormComp.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : U → V) (f : V → W) (x : U),
      ContDiffAt ℝ r g x → ContDiffAt ℝ r f (g x) →
      jetNorm r (f ∘ g) x ≤ C * jetNorm r f (g x) *
        (1 + jetNorm r (fun u => g u - g x) x) ^ r

/-- Chain rule with the sizes kept: `a` bounds the first derivative of `g`, `ε ≤ 1` the higher
ones. -/
def JetNormCompSmall.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : U → V) (f : V → W) (x : U) (a ε : ℝ),
      0 ≤ a → 0 ≤ ε → ε ≤ 1 → ContDiffAt ℝ r g x → ContDiffAt ℝ r f (g x) →
      ‖iteratedFDeriv ℝ 1 g x‖ ≤ a →
      (∀ i, 2 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i g x‖ ≤ ε) →
      ∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j (f ∘ g) x‖ ≤ C * jetNorm r f (g x) * (a ^ j + ε)

/-- Relative derivatives of the exponential (L1514, L1560). C depends only on r.
The caller supplies smoothness of the local log density or exponent. -/
def JetNormExp.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → ℝ) (x : V),
      ContDiffAt ℝ r f x →
      jetNorm r (Real.exp ∘ f) x ≤
        C * Real.exp (f x) * (1 + jetNorm r (fun v => f v - f x) x) ^ r

/-- Complex-valued exponents of the remainders along complex parameter lines in
l.count.contract (L6973–6984). Derivatives in V are real spin derivatives.
C depends only on r. -/
def JetNormComplexExp.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → ℂ) (x : V),
      ContDiffAt ℝ r f x →
      jetNorm r (Complex.exp ∘ f) x ≤
        C * ‖Complex.exp (f x)‖ * (1 + jetNorm r (fun v => f v - f x) x) ^ r

/-- L1675: convert uniform directions to anchored directions by sitewise factors a.
The bound M applies at every site and can be one for an empty site set. It enters
with power r. The only smoothness required is for the original pullback. -/
def SpinJetChangeWeights.Stmt : Prop :=
  ∀ {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (n r : ℕ) (w a : ι → ℝ) (q : ι → Sph n) (f : (ι → Amb n) → W) (M : ℝ),
    1 ≤ M → (∀ i, |a i| ≤ M) → ContDiffAt ℝ r (f ∘ moveSpins w q) 0 →
    spinJetNorm r (fun i => w i * a i) q f ≤ M ^ r * spinJetNorm r w q f

/-- Sites relabelled by a map `π`, with a comparison of the weights. `π = id`:
`SpinJetChangeWeights`.
`π` an inclusion: a function of the spins of a support inside a larger set of sites. `π` the
projection of
finitely many plane sites to a torus: the fold of L1885-1890, also at coincident images. -/
def SpinJetReindex.Stmt : Prop :=
  ∀ {ι κ W : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (n r : ℕ) (π : κ → ι) (w : ι → ℝ) (w' a : κ → ℝ) (q : ι → Sph n)
    (f : (κ → Amb n) → W) (M : ℝ),
    1 ≤ M → (∀ k, |a k| ≤ M) → (∀ k, w (π k) = w' k * a k) →
    ContDiffAt ℝ r (f ∘ moveSpins w' (q ∘ π)) 0 →
    ContDiffAt ℝ r ((fun v => f (v ∘ π)) ∘ moveSpins w q) 0 ∧
      spinJetNorm r w q (fun v => f (v ∘ π)) ≤ M ^ r * spinJetNorm r w' (q ∘ π) f

/-- Explicit change of base point for the normalized spin charts, at any point `v₀` of the source
chart; `v₀ = 0` is its centre. The caller chooses
overlapping hemispheres and positive destination weights. l.step.contract uses
nearby reference spins at L1826–1869. The offset and rescaled chart are both
explicit, so JetNormComp can be applied to functions in the destination chart. -/
def SpinJetChartChange.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] {n : ℕ} (p q : ι → Sph n) (w w' : ι → ℝ) (v₀ : ι → Amb n),
    (∀ i, 0 < w' i) →
    (∀ i, 0 < inner ℝ (p i : Amb n) ((q i : Amb n) + w i • v₀ i)) →
    let T := fun (v : ι → Amb n) i =>
      let z := (q i : Amb n) + w i • v i
      (w' i)⁻¹ • ((inner ℝ (p i : Amb n) z)⁻¹ • z - (p i : Amb n))
    ContDiffAt ℝ ⊤ T v₀ ∧
      (fun v => moveSpins w' p (T v)) =ᶠ[nhds v₀] moveSpins w q

/-- Change of base point on the spheres: the jet of `f` in the chart at `p`, read at any point
`z₀` of the
chart, is bounded by the spin jet of `f` at the spins `q` which `z₀` represents. -/
def SpinJetChartBound.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
      (p q : ι → Sph n) (w w' : ι → ℝ) (z₀ : ι → Amb n) (f : (ι → Amb n) → W) (M K : ℝ),
      0 ≤ M → 1 ≤ K →
      (∀ i, 0 < w i ∧ |w' i| ≤ M * w i ∧ |w' i| ≤ K ∧ ‖w' i • z₀ i‖ ≤ 1 / 2) →
      (∀ i, (q i : Amb n) = moveSpins w' p z₀ i) →
      ContDiffAt ℝ r (f ∘ moveSpins w q) 0 →
      ContDiffAt ℝ r (f ∘ moveSpins w' p) z₀ ∧
        jetNorm r (f ∘ moveSpins w' p) z₀ ≤ C * (1 + M * K ^ r) ^ r * spinJetNorm r w q f

/-- Dimension-independent operator norm bound on derivatives of normalization
away from the origin, used for scaled charts and normalized means (L1361–1368).
C depends only on derivative order j. The caller supplies the nonzero vector from
the chart neighborhood or the lower bound on the norm of the mean. -/
def NormalizeVectorDerivative.Stmt : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : V),
      x ≠ 0 → ContDiffAt ℝ j (normalizeVector : V → V) x ∧
        ‖iteratedFDeriv ℝ j (normalizeVector : V → V) x‖ ≤ C * ‖x‖⁻¹ ^ j

/-- Comparing two argument maps in a common chart costs one derivative
(l.count.contract uses order eight for an order-seven estimate, L7073–7078).
The chart with chords below 4u supplies the segment bound. C depends only on r. -/
def JetNormCompDifference.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [CompleteSpace W] (f : V → W) (g h : U → V) (x : U) (M : ℝ),
      ContDiffAt ℝ r g x → ContDiffAt ℝ r h x →
      (∀ z ∈ segment ℝ (g x) (h x), ContDiffAt ℝ (r + 1 : ℕ) f z ∧
        jetNorm (r + 1) f z ≤ M) →
      let A := 1 + jetNorm r (fun u => g u - g x) x + jetNorm r (fun u => h u - h x) x
      jetNorm r (fun u => f (g u) - f (h u)) x ≤
        C * M * A ^ r * jetNorm r (fun u => g u - h u) x

/-- In p.exp.product/density, smooth entries and their bounds come from the
moving frames (L1509–1514). C and p depend only on r. The actual lower eigenvalue
bound γ and the entry jet bound K are inputs.
The conclusion bounds each inverse entry and the scalar log determinant. -/
def JetNormMatrixLogDet.Stmt : Prop :=
  ∀ r : ℕ, ∃ (C : ℝ) (p : ℕ), 0 < C ∧
    ∀ {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [Fintype ι] [DecidableEq ι] (G : V → Matrix ι ι ℝ) (x : V) (γ K : ℝ),
      0 < γ → 0 ≤ K →
      (G x - γ • (1 : Matrix ι ι ℝ)).PosSemidef →
      (∀ i j, ContDiffAt ℝ r (fun v => G v i j) x ∧ jetNorm r (fun v => G v i j) x ≤ K) →
      let B := C * (1 + (Fintype.card ι : ℝ) + K + γ⁻¹) ^ p
      (∀ i j, ContDiffAt ℝ r (fun v => (G v)⁻¹ i j) x ∧
        jetNorm r (fun v => (G v)⁻¹ i j) x ≤ B) ∧
      ContDiffAt ℝ r (fun v => Real.log (G v).det) x ∧
        jetNorm r (fun v => Real.log (G v).det) x ≤ B

end SigmaModel.Bg
