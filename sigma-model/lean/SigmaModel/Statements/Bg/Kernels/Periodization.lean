module

public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# b.kernel-algebra, periodization

Users are the free kernels and edge maps (L782, L899–L900, L915–L918, L1011),
the rectangular version (L2781), the folded prediction bounds (L3439), and the inclined
version (L6644–L6657, L6736–L6746). Translation covariance is expressed by cell digits
and the difference of cell coordinates. The finite quotient can be rectangular, inclined,
or trivial. The lattice is any additive commutative
group `Z`, so that both carriers of the plane lattice can be used.
The lattice projection and costs come from the period lattice and ambient
distance. For cost comparison the torus distance is bounded by the distance in each lift.
Absolute summability comes from the bulk exponential row and column bounds.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- Fold a mixed kernel by summing displacements in one quotient fiber. The first coordinate
is the digit (possibly an edge or component label) and the second is the cell. -/
noncomputable def periodizeKernel {ι κ Z G R : Type*} [AddCommGroup Z] [AddCommGroup G]
    [NormedAddCommGroup R] (q : Z →+ G) (K : ι → κ → Z → R) :
    Matrix (ι × G) (κ × G) R :=
  fun x y => ∑' z : {z : Z // q z = y.2 - x.2}, K x.1 y.1 z

/-- Convolution with the displacement measured from the row cell to the column cell. -/
noncomputable def cellProduct {ι κ η Z R : Type*} [AddCommGroup Z] [NormedRing R]
    (K : ι → κ → Z → R) (J : κ → η → Z → R) :
    ι → η → Z → R :=
  fun i j z => ∑' u : κ × Z, K i u.1 u.2 * J u.1 j (z - u.2)

/-- Periodization commutes with multiplication, with all fiber and product sums absolutely
convergent. The finite digit types implement the block-translation rule at L1011. -/
def KernelPeriodization.Stmt : Prop :=
  ∀ (ι κ η Z G R : Type) [AddCommGroup Z] [Fintype ι] [Fintype κ] [Fintype η] [Fintype G]
    [AddCommGroup G] [NormedRing R] [CompleteSpace R] (q : Z →+ G)
    (K : ι → κ → Z → R) (J : κ → η → Z → R),
    (∀ i j, Summable (fun z => ‖K i j z‖)) → (∀ i j, Summable (fun z => ‖J i j z‖)) →
    (∀ (x : ι × G) (y : κ × G),
      Summable fun z : {z : Z // q z = y.2 - x.2} => ‖K x.1 y.1 z‖) ∧
    (∀ (x : κ × G) (y : η × G),
      Summable fun z : {z : Z // q z = y.2 - x.2} => ‖J x.1 y.1 z‖) ∧
    (∀ i j z, Summable fun u : κ × Z => ‖K i u.1 u.2 * J u.1 j (z - u.2)‖) ∧
    (∀ i j, Summable fun z => ‖cellProduct K J i j z‖) ∧
    periodizeKernel q (cellProduct K J) = periodizeKernel q K * periodizeKernel q J

/-- Folding decreases weighted row and column bounds when every folded cost is at most
the corresponding lift cost. For the torus metric this follows by using that lift as
a candidate in the minimum over periods. The rate and bound constants are inherited. -/
def KernelPeriodizationBound.Stmt : Prop :=
  ∀ (ι κ Z G R : Type) [AddCommGroup Z] [Fintype G] [AddCommGroup G]
    [NormedAddCommGroup R] [CompleteSpace R]
    (q : Z →+ G) (K : ι → κ → Z → R) (d : ι → κ → Z → ℝ)
    (d' : ι → κ → G → ℝ) (a r c : ℝ),
    0 ≤ a → (∀ i j z, 0 ≤ d i j z) → (∀ i j z, d' i j (q z) ≤ d i j z) →
    KernelBound (fun (x : ι × Z) (y : κ × Z) => d x.1 y.1 (y.2 - x.2)) a
      (fun x y => K x.1 y.1 (y.2 - x.2)) r c →
    (∀ (x : ι × G) (y : κ × G),
      Summable fun z : {z : Z // q z = y.2 - x.2} => ‖K x.1 y.1 z‖) ∧
    KernelBound (fun (x : ι × G) (y : κ × G) => d' x.1 y.1 (y.2 - x.2)) a
      (periodizeKernel q K) r c

end SigmaModel.Bg
