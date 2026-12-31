module

public import SigmaModel.Defs.Exp.Regular
public import SigmaModel.Defs.Step.Prefix
public import SigmaModel.Defs.Step.Terms

/-!
# x.s67.step: the formal step as a map on data (paper, L1937-L1968)

`formalStep I` takes the kernels of one step and five coefficient families and returns the scalars
`d_2, d_4, α, ζ` and the next five families. It is a function: no density, strength, scale or period
enters. `formalPoly` iterates it from zero families along a sequence of grids and kernels, and
`formalRules` puts the result into the rules of a prefix.

The next families are read from the coefficients of `𝒟_2, 𝒟_4` at the origin zero of the plane.
A monomial in the letters `v_r · v_s` is divided equally among the lists of pairs which give it, so
the families are canonical and their absolute sums are those of the series.

With `b_- = b + α + ζ/b` and `V` in the frame of its origin, (e.step.match) reads, by powers of `g`,
* `𝒟_2 = d_2 + α E'_2 + P'_{1,2} + P'_{1,4}`,
* `𝒟_4 = d_4 + ζ E'_2 + α E'_4 + P'_{2,2} + P'_{2,4} + α P'_{1,4} + P'_{2,6}`.
Here the degree of a term is twice the number of its letters.
-/

@[expose] public section

namespace SigmaModel

/-! ### Coefficient families of a series -/

/-- The monomial `∏_i v_{r_i} · v_{s_i}` of a list of pairs of displacements. -/
noncomputable def pairMonomial {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    Sym2 (Leg Lattice Lattice) →₀ ℕ :=
  ∑ i, Finsupp.single s(.out (toLattice (r i).1), .out (toLattice (r i).2)) 1

/-- The coefficients of the monomials with `h` letters, divided among the lists which give the same
monomial. -/
noncomputable def coefFamily (h : ℕ) (F : Gram Lattice Lattice)
    (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  MvPowerSeries.coeff (pairMonomial r) F /
    (Set.ncard {r' : Fin h → Site 0 0 × Site 0 0 | pairMonomial r' = pairMonomial r} : ℝ)

/-- The affine coefficient `∑ c(r,s) r·s` of the quadratic part (L1071, L1968). It is one for the
square `S_o` and for `E'_2`. -/
noncomputable def affineCoef (F : Gram Lattice Lattice) : ℝ :=
  ∑' r : Fin 1 → Site 0 0 × Site 0 0, coefFamily 1 F r * dispInner (r 0).1 (r 0).2

/-! ### The step -/

/-- The result of a formal step. -/
structure FormalOutput where
  /-- `d_2` -/
  d₂ : ℝ
  /-- `d_4` -/
  d₄ : ℝ
  /-- `α_i` -/
  α : ℝ
  /-- `ζ_i` -/
  ζ : ℝ
  /-- the next five families -/
  poly : PolyCoef

/-- `E'_j`, the coefficient of `g^j` of the output energy at the origin zero. -/
noncomputable def FormalInput.energyCoef (I : FormalInput Lattice Lattice) (j : ℕ) :
    Gram Lattice Lattice := PowerSeries.coeff j (I.energyAt 0)

/-- **x.s67.step**: the formal step on the plane, at the origin zero (L1964-L1968). -/
noncomputable def formalStep (I : FormalInput Lattice Lattice) : FormalOutput :=
  let α := affineCoef (I.second 0)
  let ζ := affineCoef (I.fourth 0)
  { d₂ := MvPowerSeries.coeff 0 (I.second 0)
    d₄ := MvPowerSeries.coeff 0 (I.fourth 0)
    α := α
    ζ := ζ
    poly := fun j h => match j, h with
      | 1, 2 => coefFamily 2 (I.second 0)
      | 1, 1 => coefFamily 1 (I.second 0 - α • I.energyCoef 2)
      | 2, 3 => coefFamily 3 (I.fourth 0)
      | 2, 2 => coefFamily 2 (I.fourth 0 - α • I.energyCoef 4 - α • I.second 0)
      | 2, 1 => coefFamily 1 (I.fourth 0 - ζ • I.energyCoef 2)
      | _, _ => 0 }

/-! ### The sequence of the families -/

/-- The input of a formal step with the kernels `O` of the plane folded onto a torus `T` and the
torus `T'` of its blocks. For `T = T' = Periods.plane` these are the kernels `O` themselves
(`StepOps.fold_plane`). -/
noncomputable def formalInput {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (n : ℕ) (c₀ : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (g : StepGrid) (O : StepOps Lattice Lattice) (a : PolyCoef)
    (T : Periods G) (T' : Periods G') : FormalInput G G' where
  n := n
  grid := g
  fine := T
  coarse := T'
  ops := O.fold T T'
  c₀ := c₀
  sym := sym
  poly := a

theorem foldKernel_id {X Y : Type*} {lift : X → X} {proj : Y → Y} (h : ∀ x, lift x = x)
    (h' : ∀ y, proj y = y) (A : X → Y → ℝ) : foldKernel lift proj A = A := by
  funext x y
  have hu : ∀ z : {z : Y // proj z = y}, z = ⟨y, h' y⟩ := fun z =>
    Subtype.ext ((h' z).symm.trans z.2)
  rw [foldKernel, tsum_eq_single ⟨y, h' y⟩ fun z hz => absurd (hu z) hz, h]

/-- On the plane nothing is folded. -/
theorem StepOps.fold_plane (O : StepOps Lattice Lattice) :
    O.fold Periods.plane Periods.plane = O := by
  have h1 : ∀ r : RowOf Lattice ⊕ Lattice, Sum.map (Prod.map id fun e : EdgeOf Lattice =>
      ((Periods.plane.lift e.1, e.2) : EdgeOf Lattice)) Periods.plane.lift r = r := by
    rintro (r | r) <;> rfl
  have h2 : ∀ r : RowOf Lattice, Prod.map id (fun e : EdgeOf Lattice =>
      ((Periods.plane.proj e.1, e.2) : EdgeOf Lattice)) r = r := fun _ => rfl
  obtain ⟨a, b, c, d, e, f, k⟩ := O
  simp only [StepOps.fold, StepOps.mk.injEq]
  exact ⟨foldKernel_id (fun _ => rfl) (fun _ => rfl) a,
    foldKernel_id (fun _ => rfl) (fun _ => rfl) b,
    foldKernel_id (fun _ => rfl) (fun _ => rfl) c, foldKernel_id (fun _ => rfl) (fun _ => rfl) d,
    foldKernel_id (fun _ => rfl) (fun _ => rfl) e, foldKernel_id h1 h2 f, foldKernel_id h1 h2 k⟩

/-- The kernels of the free tower for the formal steps: grids, kernels, `c₀`, symmetries. -/
structure FormalTower where
  /-- the number of components -/
  n : ℕ
  /-- `c₀` -/
  c₀ : ℝ
  /-- the square symmetries -/
  sym : Finset (Bool × Bool × Bool)
  /-- the grids -/
  grid : ℕ → StepGrid
  /-- the kernels on the plane -/
  ops : ℕ → StepOps Lattice Lattice

namespace FormalTower

variable (𝒯 : FormalTower)

/-- The input of the formal step at level `i` with polynomials `a`, on a torus or on the plane. -/
noncomputable def input {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (i : ℕ) (a : PolyCoef)
    (T : Periods G) (T' : Periods G') : FormalInput G G' :=
  formalInput 𝒯.n 𝒯.c₀ 𝒯.sym (𝒯.grid i) (𝒯.ops i) a T T'

/-- **The polynomials `P^i`** (L1970): zero at level zero, then the formal steps. -/
noncomputable def poly : ℕ → PolyCoef
  | 0 => 0
  | i + 1 => (formalStep (𝒯.input i (poly i) Periods.plane Periods.plane)).poly

/-- The output of the formal step at level `i`: `d_2, d_4, α_i, ζ_i` and `P^{i+1}`. -/
noncomputable def out (i : ℕ) : FormalOutput :=
  formalStep (𝒯.input i (𝒯.poly i) Periods.plane Periods.plane)

/-- `α_i`. -/
noncomputable def α (i : ℕ) : ℝ := (𝒯.out i).α

/-- `ζ_i`. -/
noncomputable def ζ (i : ℕ) : ℝ := (𝒯.out i).ζ

theorem poly_zero : 𝒯.poly 0 = 0 := rfl

theorem poly_succ (i : ℕ) : 𝒯.poly (i + 1) = (𝒯.out i).poly := rfl

/-- The rules of a prefix with these grids and polynomials and with the energy of the roots `ε`. -/
noncomputable def rules (d R : ℝ) (ε : ℕ → EdgeCoef) : StepRules where
  grid := 𝒯.grid
  geom := StepGeometry.ofRoots 𝒯.c₀ d R ε
  sym := 𝒯.sym
  poly := 𝒯.poly

/-- The data of the step from level `i` to level `i + 1` (`StepData` of Section 5), at the strength
`b`, with the scales of a prefix, the roots `ε` and the constants `W, K_L` of the cutoffs. -/
noncomputable def stepData {n : ℕ} (d R : ℝ) (ε : ℕ → EdgeCoef) (W Kc : ℝ) (s : StepScales n)
    (i : ℕ) (b : ℝ) : StepData where
  g := 𝒯.grid i
  O := 𝒯.ops i
  S := (𝒯.rules d R ε).geom
  lvl := i
  sym := 𝒯.sym
  poly := 𝒯.poly i
  b := b
  M := s.M i
  M' := s.M (i + 1)
  p := s.p i
  u := s.u i
  u' := s.u (i + 1)
  W := W
  Kc := Kc

end FormalTower

/-! ### Classes of kernels -/

/-- The kernels `O` of a regular step for the grid `g`, with square symmetries `sym`: the quarter
turns, or the full square group if the exchange of the axes is a symmetry of the grid and of all
kernels. `exists_regularTower` gives such kernels at all levels. -/
structure StepOps.IsAdapted (O : StepOps Lattice Lattice) (𝒞 : StepClass) (g : StepGrid)
    (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef) : Prop where
  /-- the constants fixed before `L` are positive -/
  valid : 𝒞.IsValid
  /-- the kernels are those of a regular step -/
  regular : O.IsRegularStep g 𝒞.A 𝒞.F 𝒞.c₀ 𝒞.c 𝒞.B κ C ε ε'
  /-- the symmetries -/
  symm : sym = turnCodes ∨ sym = Finset.univ ∧ g.IsReflective ∧ (∀ x, κ (swapAxes x) = κ x) ∧
    ε.swap = ε ∧ ε'.swap = ε' ∧ O.IsSwapCovariant

/-- **The free tower of a prefix**: forms `κ i` from the lattice Laplacian, covariances, roots with
`𝖤_0 = √(1-c₀) I`, and adapted kernels at every level (`exists_regularTower`). -/
structure FormalTower.IsRegular (𝒯 : FormalTower) (𝒞 : StepClass) (κ : ℕ → Lattice → ℝ)
    (C : ℕ → Lattice → Lattice → ℝ) (ε : ℕ → EdgeCoef) : Prop where
  /-- the constant of the energy -/
  c₀_eq : 𝒯.c₀ = 𝒞.c₀
  /-- the first form -/
  base : κ 0 = laplaceForm
  /-- the recursion -/
  tower : IsFreeTower 𝒯.grid κ C
  /-- the first root -/
  root : ε 0 = edgeScalar √(1 - 𝒞.c₀)
  /-- the kernels -/
  adapted : ∀ i, (𝒯.ops i).IsAdapted 𝒞 (𝒯.grid i) 𝒯.sym (κ i) (C i) (ε i) (ε (i + 1))

/-! ### Weighted sums of families -/

/-- The weight of a list of pairs of displacements (L1065, L1072), as in `CoefBound`. -/
noncomputable def pairWeight (σ : ℝ) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  (∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2) +
    if h = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight σ (1, 0) ^ 2 else 0

/-- The weighted absolute sum of a family is at most `N`. -/
def FamilyLe (σ N : ℝ) {h : ℕ} (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) : Prop :=
  ∀ S : Finset (Fin h → Site 0 0 × Site 0 0), ∑ r ∈ S, |a r| * pairWeight σ r ≤ N

/-- The order `(1,4), (1,2), (2,6), (2,4), (2,2)` in which the five recursions are triangular
(L1970); the index is `(j, m/2)`. -/
def polyRank (p : ℕ × ℕ) : ℕ :=
  if p = (1, 2) then 0 else if p = (1, 1) then 1 else if p = (2, 3) then 2
  else if p = (2, 2) then 3 else 4

/-- The five families lie in the box with rates `σ` and bounds `𝒜`. -/
def InBox (σ 𝒜 : ℕ × ℕ → ℝ) (a : PolyCoef) : Prop :=
  ∀ p ∈ polyOrders, FamilyLe (σ p) (𝒜 p) (a p.1 p.2)

/-! ### The formal polynomials of a family -/

/-- `∑_r a(r) (av_γ ∏ v_{γr}·v_{γs} - (r·s) S)`: the polynomial `polyTermOn` summed with
coefficients `a`, as a series in the letters, with the arguments `v` of the output spins. -/
noncomputable def polySeries (sym : Finset (Bool × Bool × Bool)) {h : ℕ}
    (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) : Gram Lattice Lattice :=
  let v := fun (γ : Bool × Bool × Bool) (r : Site 0 0) =>
    (Leg.out (toLattice (sqMap γ r)) : Leg Lattice Lattice)
  let S : Gram Lattice Lattice := (1 / 4 : ℝ) • ∑ i : Fin 2,
    (letter (.out (unitStep i)) (.out (unitStep i)) +
      letter (.out (-unitStep i)) (.out (-unitStep i)))
  gramSum fun r => a r • (((sym.card : ℝ)⁻¹) •
      (∑ γ ∈ sym, ∏ i, letter (v γ (r i).1) (v γ (r i).2)) -
    if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • S else 0)

end SigmaModel
