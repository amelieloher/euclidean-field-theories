module

public import Phi44Eps.Statements.S10.Calculus

/-!
# The operations of Section 7 on measures, and the errors of the lattice

Paper `paper/phi44eps.tex`, lines 1789–1815, 1856–1872, 3650–3657.

Section 7 describes a signed measure on lattice configurations by its weights (`S7/Shapes.lean`); the calculus of Section 10 is one of signed measures. `latticeMeasure R w` is the measure with the weights `w`.
* `LatticeOperations.Stmt`: jumps, contacts, joins and trees of the weights are the operations on the measures, with the heat kernel `K_R` of the lattice. These are the definitions of lines 1801–1815 and 1856–1872, read in the two encodings.
* `LatticeKernelErrors.Stmt`: the change of a contact, a join and a jump if `K_R` is replaced by `K` (line 3654).
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-! ### Weights as measures -/

/-- The signed measure `∑ₓ q(x) δ_{x/R}` on `ℝ³` with the weights `q`, for summable `q`. -/
def siteMeasure (R : ℝ) (q : Site → ℝ) : SignedMeasure Space :=
  signedDiff (Measure.sum fun x : Site => ENNReal.ofReal (q x) • Measure.dirac (scaledSite R x))
    (Measure.sum fun x : Site => ENNReal.ofReal (-q x) • Measure.dirac (scaledSite R x))

/-- `k_R(z) = R³ K_R(Rz)` for `z ∈ R⁻¹ℤ³` (line 1785), and `0` at the other points of `ℝ³`. The sum has at most one term that is not zero. -/
def latticeHeatDensity (R : ℝ) (z : Space) : ℝ := by
  classical exact ∑' x : Site, if scaledSite R x = z then R ^ 3 * smoothingKernel R x else 0

/-- The list `(x_i)_i, x_none`: the added point stands at the end. -/
def listAttached {X : Type*} {m : ℕ} (x : Option (Fin m) → X) : Fin (m + 1) → X := Fin.snoc (α := fun _ => X) (fun i => x (some i)) (x none)

/-- The list of the points with labels in `B`, in the order of the labels, with the added point at the end; `|B| + 1 = m`. -/
def listSubset {X : Type*} {m n : ℕ} (B : Finset (Fin n)) (_h : #B + 1 = m) (x : Option B → X) : Fin m → X := fun k =>
  if hk : k.val < #B then x (some (B.orderIsoOfFin rfl ⟨k, hk⟩)) else x none

/-- The weights `w` of a measure on configurations modulo translations, with an absolutely convergent sum (line 1789). -/
def IsShapeWeight {m : ℕ} (w : (Fin m → Site) → ℝ) : Prop :=
  (∀ (x : Fin m → Site) (c : Site), w (fun i => x i + c) = w x) ∧ Summable fun x : PinnedFamily Site m => |w x.1|

/-! ### The operations -/

/-- **The operations of the flow as operations on measures** (lines 1801–1815 and 1856–1872, unnumbered; it connects the weights of Section 7 with the calculus of Lemma 10.6). For `R > 0` and summable weights:
* the measure with the weights `jumpShape q i w` is `μ^{(i)}`: the point `z_i` of `μ` is displaced by an independent vector with the law `∑ₓ q(x) δ_{x/R}`;
* the measure of `contactShape R w` is the contact of `μ` with the density `k_R`;
* the measure of `joinShape R B w w'` is the join of `μ` and `μ'` with the law `K_R`;
* the measures of `starShape` and `pairShape` (`Π_R`, `Π_R^B`, `Π_R[η]`, `Π_R^B[η]`) are laws of labelled points on trees: one edge for each point, and in `pairShape` one more edge, the first one, between the two centres. It separates
  the labels in `Bᶜ` from the root.
An operation that moves the first point is followed by `pinConfig`. That the weights of the result are translation invariant and absolutely summable is asserted, so `latticeMeasure` is the sum over the lattice configurations. -/
def LatticeOperations.Stmt : Prop :=
  ∀ R : ℝ, 0 < R →
    (∀ (m : ℕ) (w : (Fin (m + 1) → Site) → ℝ) (q : Site → ℝ) (i : Fin (m + 1)), IsShapeWeight w → (Summable fun x => |q x|) →
      IsShapeWeight (jumpShape q i w) ∧
      latticeMeasure R (jumpShape q i w) = (signedConv (latticeMeasure R w) ((siteMeasure R q).map (edgeShift {i}))).map pinConfig) ∧
    (∀ (m : ℕ) (w : (Fin (m + 1 + 1 + 1) → Site) → ℝ), IsShapeWeight w →
      IsShapeWeight (contactShape R fun x : Option (Option (Fin (m + 1))) → Site => w (Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none))) ∧
      latticeMeasure R (contactShape R fun x : Option (Option (Fin (m + 1))) → Site => w (Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none))) =
        signedConfigTrace (latticeHeatDensity R) (m := m + 1) (latticeMeasure R w)) ∧
    (∀ (n m m' : ℕ) (B : Finset (Fin (n + 1))) (h : #B + 1 = m) (h' : #Bᶜ + 1 = m') (w : (Fin m → Site) → ℝ) (w' : (Fin m' → Site) → ℝ),
      B.Nonempty → Bᶜ.Nonempty → IsShapeWeight w → IsShapeWeight w' →
      IsShapeWeight (joinShape R B (fun x => w (listSubset B h x)) fun x => w' (listSubset Bᶜ h' x)) ∧
      latticeMeasure R (joinShape R B (fun x => w (listSubset B h x)) fun x => w' (listSubset Bᶜ h' x)) =
        (signedJoin (latticeHeatLaw R) B (latticeMeasure R w) (latticeMeasure R w')).map pinConfig) ∧
    (∀ (m : ℕ) (q : Fin (m + 1) → Site → ℝ), (∀ i, Summable fun x => |q i x|) →
      IsShapeWeight (starShape q) ∧
      latticeMeasure R (starShape q) = (treeMeasure (fun i : Fin (m + 1) => {i}) fun i => siteMeasure R (q i)).map pinConfig) ∧
    ∀ (m : ℕ) (B : Finset (Fin (m + 1))) (q₀ : Site → ℝ) (q : Fin (m + 1) → Site → ℝ), (Summable fun x => |q₀ x|) → (∀ i, Summable fun x => |q i x|) →
      IsShapeWeight (pairShape B q₀ q) ∧
      latticeMeasure R (pairShape B q₀ q) =
        (treeMeasure (Fin.cons (α := fun _ => Finset (Fin (m + 1))) Bᶜ fun i => {i})
          (Fin.cons (α := fun _ => SignedMeasure Space) (siteMeasure R q₀) fun i => siteMeasure R (q i))).map pinConfig

/-! ### The errors of the lattice -/

/-- **The errors of the lattice** (line 3654; a sentence without a number, used in the proofs of Lemma 10.4 and Proposition 10.5). Paper: "The equations of Section 7 contain the heat kernel `K_R` of the lattice … and its density `k_R`. We replace
them by `K` and `k` … So for a late law the right side of each equation changes by an error whose norm is at most `CR⁻²`, by the proof of Lemma 10.6 (ii)."

Form. The three operations that contain `K_R` or `k_R`, for general measures and `R ≥ 1`, with the size of the error in terms of `‖·‖₁`; Lemma 10.4 bounds these norms for a late law. A jump by `ν * K_R` is a jump by `ν` followed by one by `K_R`. The
contact is for measures that are carried by lattice configurations, where `k_R` is defined. -/
def LatticeKernelErrors.Stmt : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ w : (Fin (m + 2) → Site) → ℝ, IsShapeWeight w →
    configNorm (signedConfigTrace (latticeHeatDensity R) (latticeMeasure R w) - signedConfigTrace (spaceHeatKernel 1) (latticeMeasure R w)) ≤
      ENNReal.ofReal (C * R ^ (-2 : ℝ)) * configNormOne (latticeMeasure R w).variation) ∧
  (∀ n : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ B : Finset (Fin n), B.Nonempty → Bᶜ.Nonempty → ∀ m m' : ℕ, #B + 1 = m → #Bᶜ + 1 = m' →
    ∀ (μ : SignedMeasure (Fin m → Space)) (μ' : SignedMeasure (Fin m' → Space)),
      configNorm (signedJoin (latticeHeatLaw R) B μ μ' - signedJoin heatLaw B μ μ') ≤
        ENNReal.ofReal (C * R ^ (-2 : ℝ)) * (configNormOne μ.variation * configNormOne μ'.variation)) ∧
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ (i : Fin m) (μ : SignedMeasure (Fin m → Space)) (ν : SignedMeasure Space),
    configNorm (signedConv μ ((signedConv ν (signedDiff (latticeHeatLaw R) heatLaw)).map (edgeShift {i}))) ≤
      ENNReal.ofReal (C * R ^ (-2 : ℝ)) * (configNormOne μ.variation * displacementNormOne ν.variation)

/-! ### Checks -/

/-- `listAttached` puts the added site at the end. -/
theorem listAttached_attachSite {m : ℕ} (x : Fin m → Site) (a : Site) : listAttached (attachSite x a) = Fin.snoc (α := fun _ => Site) x a := rfl

end Phi44Eps
