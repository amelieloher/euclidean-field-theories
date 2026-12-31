module

public import YMFlow.Defs.Symmetry
public import YMFlow.Defs.Group

/-!
# Fields, gauge transformations, holonomies, curls, gradients, invariance

sections/01-results.tex:4: "fields $U=(U_e)$ which assign an element of $\SU$ to each link~$e$".
sections/01-results.tex:11: "A *gauge transformation* is a function~$g$ from the points to~$\SU$. It replaces
$U_e$ by $g(x)\,U_e\,g(y)^{-1}$ on the link~$e$ from~$x$ to~$y$ ... The *flat field* has $U_e=1$
for every link~$e$ ... $(\curl A)(p)$ is the sum of~$A$ over the links around~$p$, with a minus sign
for the links which are traversed backwards."

A field is a function on the positively oriented links (OpenAI's `Links`, `YM/Lattice/Path.lean`).
The flat field is the constant function `1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {R : Type} [CommRing R] {N : ℕ}

/-- A field with values in `G` on the lattice with coordinate ring `R` (sections/01-results.tex:4). -/
abbrev Field (R G : Type) := Link R → G

/-- A gauge transformation, a function from the points to `SU(N)` (sections/01-results.tex:11). -/
abbrev Gauge (R : Type) (N : ℕ) := Pt R → SU N

/-- The gauge action `(gU)(x,i) = g(x) U(x,i) g(x+e_i)⁻¹` (sections/01-results.tex:11). -/
def gaugeAct (g : Gauge R N) (U : Field R (SU N)) : Field R (SU N) :=
  fun e => g e.1 * U e * (g e.tgt)⁻¹

/-- The holonomy `U(p)`, the ordered product around the plaquette `(x,i,j)`:
`U(x,i) U(x+e_i,j) U(x+e_j,i)⁻¹ U(x,j)⁻¹` (sections/01-results.tex:9). -/
def hol (U : Field R (SU N)) (p : Plaq R) : SU N :=
  U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) * (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ *
    (U (p.1, p.2.1.2))⁻¹

/-- `exp(A)U`, the field with the links `exp(A_e) U_e` (sections/07-large.tex:20). -/
def expMul (A : Field R (Lie N)) (U : Field R (SU N)) : Field R (SU N) :=
  fun e => expSU (A e) * U e

/-- `exp(A)`, the field `exp(A)·1` (sections/02-construction.tex:26, "$Q_e(\exp(tA),\omega)$"). -/
def expField (A : Field R (Lie N)) : Field R (SU N) := fun e => expSU (A e)

/-- The gradient `(∇ψ)_(x,i) = ψ(x+e_i) - ψ(x)` (sections/02-construction.tex:8). -/
def grad {M : Type} [AddCommGroup M] (ψ : Pt R → M) : Field R M :=
  fun e => ψ e.tgt - ψ e.1

/-- `(curl A)(p)`: the sum of `A` around `p`, with a minus sign on the links traversed backwards
(sections/01-results.tex:11). -/
def curl {M : Type} [AddCommGroup M] (A : Field R M) (p : Plaq R) : M :=
  A (p.1, p.2.1.1) + A (p.1 + unit p.2.1.1, p.2.1.2) - A (p.1 + unit p.2.1.2, p.2.1.1) -
    A (p.1, p.2.1.2)

/-- A function of the field depends only on the links in `X`: fields which agree on `X` give the
same value (sections/02-construction.tex:48, "a function of the links in~$X$"). -/
def DependsOn {α β : Type} (f : (Link R → α) → β) (X : Set (Link R)) : Prop :=
  ∀ U U', (∀ e ∈ X, U e = U' e) → f U = f U'

/-- Invariance under gauge transformations (sections/02-construction.tex:42, "invariant under gauge
transformations"). -/
def GaugeInv (f : Field R (SU N) → ℝ) : Prop := ∀ g U, f (gaugeAct g U) = f U

/-- Invariance under the symmetries of the lattice (sections/02-construction.tex:42, "and under the
symmetries of the torus"; symmetries as in sections/07-large.tex:8). -/
def SymInv (f : Field R (SU N) → ℝ) : Prop := ∀ (Θ : Sym R) U, f (Θ.pull U) = f U

/-- The plaquettes within distance `r` of the link `e`: all four boundary links of the plaquette
are within distance `r` of `e` (sections/02-construction.tex:24, "every plaquette $p$ within distance $R_0b$
of~$e$"; link distance as in sections/06-linear.tex:10). The paper does not define the distance of a plaquette
and a link; this is a convention. Of the two usual readings (all four boundary links within the
distance, or at least one), it gives the smaller set, so that a hypothesis "`|U(p)| ≤ δ₀` for these
plaquettes" is the weaker one. -/
def plaqNear [CoordAbs R] (e : Link R) (r : ℕ) : Set (Plaq R) :=
  {p | ∀ k, ldist (p.links k) e ≤ r}

/-- The field equal to `a` on the finite set `X` of links and to `0` elsewhere. Used to vary a
field along the links of `X` (sections/02-construction.tex:60, "$A\mapsto E_X(\exp(A)U)$"). -/
def extendZero [DecidableEq R] {M : Type} [Zero M] (X : Finset (Link R)) (a : X → M) :
    Field R M :=
  fun e => if h : e ∈ X then a ⟨e, h⟩ else 0

end YMFlow
