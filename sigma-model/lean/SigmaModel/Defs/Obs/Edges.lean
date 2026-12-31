module

public import SigmaModel.Defs.Obs.Free

/-!
# Kernels on edges and the maps of one step (paper, L790-L794, L929-L947, L6701-L6703)

An edge is a pair of a site and a direction, as in `Defs/Density.lean`. The energy has two rows for
each edge, `√c₀ ∇` and `𝖤 ∇`. `StepOps` collects the kernels of one step: covariance, prediction,
average, the two edge kernels and the maps `𝖬, 𝖭`. `StepOps.IsExact` lists the identities of
(e.obs.free) and of l.obs.isometry. The same structure and the same identities serve the plane and
every torus; on a torus the kernels are the folded ones. `StepOps.IsBounded` lists the bounds, on
the plane. Nothing here asserts that such kernels exist: `Statements/Obs/Edges.lean` does.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- Edges over a set of sites. `Bond w = EdgeOf (Site w w)`. -/
abbrev EdgeOf (X : Type) : Type := X × Fin 2

/-- The rows of the energy: `0` for `√c₀ ∇`, `1` for `𝖤 ∇`. -/
abbrev RowOf (X : Type) : Type := Fin 2 × EdgeOf X

open Classical in
/-- The forward difference `∇` as a kernel from edges to sites, for the unit steps `s`. -/
noncomputable def gradKer {X : Type} [AddCommGroup X] (s : Fin 2 → X) (e : EdgeOf X) (x : X) : ℝ :=
  (if x = e.1 + s e.2 then 1 else 0) - if x = e.1 then 1 else 0

/-- The coefficients of a translation invariant kernel on edges: `β z μ ν` is the entry at `((x, μ),
(x + z, ν))`. -/
abbrev EdgeCoef : Type := Lattice → Fin 2 → Fin 2 → ℝ

/-- The kernel with these coefficients. -/
def edgeKer (β : EdgeCoef) (e f : EdgeOf Lattice) : ℝ := β (f.1 - e.1) e.2 f.2

/-- The identity, times a number. -/
def edgeScalar (t : ℝ) : EdgeCoef := fun z μ ν => if z = 0 ∧ μ = ν then t else 0

/-- The rows `𝖣 = (√c₀ ∇, 𝖤 ∇)` (L935-L937). -/
noncomputable def rowKer {X : Type} [AddCommGroup X] (s : Fin 2 → X) (c₀ : ℝ) (E : EdgeOf X →
    EdgeOf X → ℝ)
    (r : RowOf X) (x : X) : ℝ :=
  if r.1 = 0 then √c₀ * gradKer s r.2 x else kerMul E (gradKer s) r.2 x

/-- The kernels of one step from sites `X` to blocks `X'`. The rows of `𝖬` are the rows of the fine
energy and the blocks, those of `𝖭` are the rows of the coarse energy and the coarse plaquettes. -/
structure StepOps (X X' : Type) where
  /-- `C` -/
  cov : X → X → ℝ
  /-- `P` -/
  pred : X → X' → ℝ
  /-- `Q` -/
  avg : X' → X → ℝ
  /-- `𝖤` on the fine edges -/
  root : EdgeOf X → EdgeOf X → ℝ
  /-- `𝖤'` on the coarse edges -/
  root' : EdgeOf X' → EdgeOf X' → ℝ
  /-- `𝖬` -/
  isoM : RowOf X ⊕ X' → RowOf X' → ℝ
  /-- `𝖭` -/
  isoN : RowOf X' ⊕ X' → RowOf X' → ℝ

/-- The normal operator `𝖣*𝖣 + Q*Q` of the rows `𝖣` and the average (L780, L1238). -/
noncomputable def StepOps.gram {X X' : Type} [AddCommGroup X] (O : StepOps X X')
    (s : Fin 2 → X) (c₀ : ℝ)
    (x z : X) : ℝ :=
  kerMul (kerT (rowKer s c₀ O.root)) (rowKer s c₀ O.root) x z + kerMul (kerT O.avg) O.avg x z

/-- The identities of one step (L780, L932-L945) for the unit steps `s, s'` and the constant `c₀`.
-/
structure StepOps.IsExact {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (O : StepOps X X')
    (s : Fin 2 → X)
    (s' : Fin 2 → X') (c₀ : ℝ) : Prop where
  /-- `C (𝖣*𝖣 + Q*Q) = I` -/
  cov_left : kerMul O.cov (O.gram s c₀) = kerOne
  /-- `C` is symmetric -/
  cov_symm : ∀ x z, O.cov x z = O.cov z x
  /-- `P = C Q*` -/
  pred_eq : O.pred = kerMul O.cov (kerT O.avg)
  /-- `𝖣'*𝖣' = I - Q P` -/
  next_eq : ∀ Y Z, kerMul (kerT (rowKer s' c₀ O.root')) (rowKer s' c₀ O.root') Y Z =
      kerOne Y Z - kerMul O.avg O.pred Y Z
  /-- `𝖤` is self-adjoint -/
  root_symm : ∀ e f, O.root e f = O.root f e
  /-- `𝖤'` is self-adjoint -/
  root'_symm : ∀ e f, O.root' e f = O.root' f e
  /-- `𝖬*𝖬 + 𝖭*𝖭 = I` -/
  isometry : ∀ r t, kerMul (kerT O.isoM) O.isoM r t + kerMul (kerT O.isoN) O.isoN r t = kerOne r t
  /-- `𝖬*(0, V) = 𝖣' V` -/
  isoM_coarse : ∀ Y r, O.isoM (Sum.inr Y) r = rowKer s' c₀ O.root' r Y
  /-- `𝖬*(𝖣 q, -Q q) = 0` -/
  isoM_fine : ∀ r x, kerMul (fun r ρ => O.isoM (Sum.inl ρ) r) (rowKer s c₀ O.root) r x =
    kerMul (fun r Y => O.isoM (Sum.inr Y) r) O.avg r x
  /-- the fine part of `𝖬 𝖣' = (𝖣 P, I - Q P)`; the coarse part is `next_eq` -/
  isoM_pred : ∀ ρ Y, kerMul (fun ρ r => O.isoM (Sum.inl ρ) r) (rowKer s' c₀ O.root') ρ Y =
    kerMul (rowKer s c₀ O.root) O.pred ρ Y
  /-- `𝖭 𝖣' = 0` -/
  isoN_zero : ∀ h Y, kerMul O.isoN (rowKer s' c₀ O.root') h Y = 0

/-- The site of a row of the energy. -/
def rowSite {X : Type} (r : RowOf X) : X := r.2.1

/-- The bounds of l.obs.isometry on the plane (L946) with the uniform constants `c, B`: exponential
sums in the units of the kernels, except for `B/ℓ` and `B ℓ` in coarse units on the fine part of
`𝖬`. -/
structure StepOps.IsBounded (O : StepOps Lattice Lattice) (g : StepGrid) (c B : ℝ) : Prop where
  /-- `𝖤` -/
  root : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) c O.root B B
  /-- `𝖤'` -/
  root' : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) c O.root' B B
  /-- the fine part of `𝖬` -/
  isoM_fine : KernelLe (fun (ρ : RowOf Lattice) (r : RowOf Lattice) => g.centreDist (rowSite ρ)
      (rowSite r) / g.side) c
    (fun ρ r => O.isoM (Sum.inl ρ) r) (B / g.side) (B * g.side)
  /-- the coarse part of `𝖬` -/
  isoM_coarse : KernelLe (fun (Y : Lattice) (r : RowOf Lattice) => euclNorm (Y - rowSite r)) c
    (fun Y r => O.isoM (Sum.inr Y) r) B B
  /-- `𝖭` -/
  isoN : KernelLe (fun (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) => euclNorm
      (Sum.elim rowSite id h - rowSite r)) c
    O.isoN B B

/-! ### Square symmetries on oriented edges and plaquettes -/

/-- The image of an edge under the quarter turn, again with its lower or left end as base point. -/
def turnEdge (e : EdgeOf Lattice) : EdgeOf Lattice :=
  if e.2 = 0 then (quarterTurn e.1, 1) else (quarterTurn e.1 - unitStep 0, 0)

/-- The quarter turn reverses the vertical edges. -/
def turnSign (μ : Fin 2) : ℝ := if μ = 0 then 1 else -1

/-- The image of an edge under the exchange of the axes; the orientation is kept. -/
def swapEdge (e : EdgeOf Lattice) : EdgeOf Lattice := (swapAxes e.1, 1 - e.2)

/-- An edge kernel commutes with the quarter turn. -/
def EdgeCoef.IsTurnInvariant (β : EdgeCoef) : Prop :=
  ∀ e f, edgeKer β (turnEdge e) (turnEdge f) = turnSign e.2 * turnSign f.2 * edgeKer β e f

/-- The coefficients of the kernel conjugated by the exchange of the axes. -/
def EdgeCoef.swap (β : EdgeCoef) : EdgeCoef := fun z μ ν => β (swapAxes z) (1 - μ) (1 - ν)

/-- Translations by `𝖶 Z` and the quarter turn about the centre of the block act on `𝖬` and `𝖭`. -/
structure StepOps.IsCovariant (O : StepOps Lattice Lattice) (g : StepGrid) : Prop where
  /-- translations, fine part of `𝖬` -/
  isoM_shift : ∀ (Z : Lattice) i e j f, O.isoM (Sum.inl (i, (e + g.mat *ᵥ Z, j)))
      (f.1, (f.2.1 + Z, f.2.2)) =
    O.isoM (Sum.inl (i, (e, j))) f
  /-- translations, edge rows of `𝖭` -/
  isoN_shift : ∀ (Z : Lattice) (h f : RowOf Lattice), O.isoN (Sum.inl (h.1, (h.2.1 + Z, h.2.2)))
      (f.1, (f.2.1 + Z, f.2.2)) =
    O.isoN (Sum.inl h) f
  /-- translations, plaquette rows of `𝖭` -/
  isoN_shift' : ∀ (Z Y : Lattice) (f : RowOf Lattice), O.isoN (Sum.inr (Y + Z))
      (f.1, (f.2.1 + Z, f.2.2)) =
    O.isoN (Sum.inr Y) f
  /-- quarter turn, fine part of `𝖬` -/
  isoM_turn : ∀ (i : Fin 2) (e : EdgeOf Lattice) (f : RowOf Lattice),
    O.isoM (Sum.inl (i, ((turnEdge e).1 + g.offset, (turnEdge e).2))) (f.1, turnEdge f.2) =
      turnSign e.2 * turnSign f.2.2 * O.isoM (Sum.inl (i, e)) f
  /-- quarter turn, edge rows of `𝖭` -/
  isoN_turn : ∀ h f : RowOf Lattice, O.isoN (Sum.inl (h.1, turnEdge h.2)) (f.1, turnEdge f.2) =
    turnSign h.2.2 * turnSign f.2.2 * O.isoN (Sum.inl h) f
  /-- quarter turn, plaquette rows of `𝖭`; the plaquette at `Y` has corners `Y` and `Y + (1,1)` -/
  isoN_turn' : ∀ (Y : Lattice) (f : RowOf Lattice), O.isoN (Sum.inr (quarterTurn Y - unitStep 0))
      (f.1, turnEdge f.2) =
    turnSign f.2.2 * O.isoN (Sum.inr Y) f

/-- The exchange of the axes acts on `𝖬` and `𝖭`. Asked for on reflective grids only. The exchange
reverses the orientation of plaquettes. -/
structure StepOps.IsSwapCovariant (O : StepOps Lattice Lattice) : Prop where
  /-- fine part of `𝖬` -/
  isoM : ∀ (i : Fin 2) (e : EdgeOf Lattice) (f : RowOf Lattice),
    O.isoM (Sum.inl (i, swapEdge e)) (f.1, swapEdge f.2) = O.isoM (Sum.inl (i, e)) f
  /-- edge rows of `𝖭` -/
  isoN : ∀ h f : RowOf Lattice, O.isoN (Sum.inl (h.1, swapEdge h.2)) (f.1, swapEdge f.2) = O.isoN
      (Sum.inl h) f
  /-- plaquette rows of `𝖭` -/
  isoN' : ∀ (Y : Lattice) (f : RowOf Lattice), O.isoN (Sum.inr (swapAxes Y)) (f.1, swapEdge f.2) =
      -O.isoN (Sum.inr Y) f

/-- All kernels of a step folded onto a torus `T` and the torus `T'` of its blocks. -/
noncomputable def StepOps.fold {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (O : StepOps Lattice Lattice)
    (T : Periods G) (T' : Periods G') : StepOps G G' :=
  let le := fun e : EdgeOf G => ((T.lift e.1, e.2) : EdgeOf Lattice)
  let pe := fun e : EdgeOf Lattice => ((T.proj e.1, e.2) : EdgeOf G)
  let le' := fun e : EdgeOf G' => ((T'.lift e.1, e.2) : EdgeOf Lattice)
  let pe' := fun e : EdgeOf Lattice => ((T'.proj e.1, e.2) : EdgeOf G')
  { cov := foldKernel T.lift T.proj O.cov
    pred := foldKernel T.lift T'.proj O.pred
    avg := foldKernel T'.lift T.proj O.avg
    root := foldKernel le pe O.root
    root' := foldKernel le' pe' O.root'
    isoM := foldKernel (Sum.map (Prod.map id le) T'.lift) (Prod.map id pe') O.isoM
    isoN := foldKernel (Sum.map (Prod.map id le') T'.lift) (Prod.map id pe') O.isoN }

/-! ### Lifts of a form to the edges -/

/-- The coefficients of `∇* B ∇` for a translation invariant edge kernel. -/
def formOfEdge (β : EdgeCoef) (z : Lattice) : ℝ :=
  ∑ μ, ∑ ν, (β (z + unitStep μ - unitStep ν) μ ν - β (z + unitStep μ) μ ν - β (z - unitStep ν) μ ν +
      β z μ ν)

/-- Exponential sums of the difference of two edge kernels. -/
def EdgeCoef.DistLe (β β' : EdgeCoef) (c t : ℝ) : Prop :=
  ∀ S : Finset Lattice, ∑ z ∈ S, Real.exp (c * euclNorm z) * ∑ μ, ∑ ν, |β z μ ν - β' z μ ν| ≤ t

/-- Exponential sums of the difference of two forms. -/
def FormDistLe (κ κ' : Lattice → ℝ) (a t : ℝ) : Prop :=
  ∀ S : Finset Lattice, ∑ z ∈ S, Real.exp (a * euclNorm z) * |κ z - κ' z| ≤ t

/-- The properties of an edge kernel of a form `κ` (L790-L794): self-adjoint, `K = ∇* B ∇`, `B(0) =
I`, between `c I` and `B I`, with exponential sums for it and its inverse, and invariant under
quarter turns of oriented edges. -/
structure EdgeCoef.IsLift (β : EdgeCoef) (κ : Lattice → ℝ) (c B : ℝ) : Prop where
  /-- self-adjoint -/
  symm : ∀ z μ ν, β (-z) ν μ = β z μ ν
  /-- `K = ∇* B ∇` -/
  form : formOfEdge β = κ
  /-- `B(0) = I` -/
  zero_mode : ∀ μ ν, HasSum (fun z => β z μ ν) (if μ = ν then 1 else 0)
  /-- positivity -/
  lower : ∀ (S : Finset (EdgeOf Lattice)) (h : EdgeOf Lattice → ℝ),
    c * ∑ e ∈ S, h e ^ 2 ≤ ∑ e ∈ S, ∑ f ∈ S, h e * edgeKer β e f * h f
  /-- exponential sums, which also give the upper bound -/
  bound : β.DistLe 0 c B
  /-- the inverse -/
  inverse : ∃ β' : EdgeCoef, β'.DistLe 0 c B ∧ kerMul (edgeKer β) (edgeKer β') = kerOne
  /-- quarter turns -/
  turn : β.IsTurnInvariant

/-- The sums of L982 for a map `T` from coarse to fine edges and its first fine differences, in
coarse units. -/
def EdgeMapBound (g : StepGrid) (T : EdgeOf Lattice → EdgeOf Lattice → ℝ) (c B : ℝ) : Prop :=
  (∀ ds : List (Fin 2), ds.length ≤ 1 → ∀ μ, KernelLe (fun (x : Lattice)
      (f : EdgeOf Lattice) => g.centreDist x f.1 / g.side) c
    (fun x f => latticeDiff ds (fun x => T (x, μ) f) x) (B / (g.side : ℝ) ^ (1 + ds.length))
        (B * g.side))

/-- The properties of the square root `𝖤 = (𝖡 - c₀ I)^{1/2}` of the final lift of a form
(L932-L937). -/
structure EdgeCoef.IsRoot (ε : EdgeCoef) (κ : Lattice → ℝ) (c₀ c B : ℝ) : Prop where
  /-- self-adjoint -/
  symm : ∀ z μ ν, ε (-z) ν μ = ε z μ ν
  /-- `K = ∇* (c₀ + 𝖤²) ∇` -/
  form : ∀ x z, c₀ * kerMul (kerT (gradKer unitStep)) (gradKer unitStep) x z +
    kerMul (kerT (kerMul (edgeKer ε) (gradKer unitStep))) (kerMul (edgeKer ε) (gradKer unitStep)) x
        z = convKer κ x z
  /-- positive -/
  nonneg : ∀ (S : Finset (EdgeOf Lattice)) (h : EdgeOf Lattice → ℝ), 0 ≤ ∑ e ∈ S, ∑ f ∈ S, h e *
      edgeKer ε e f * h f
  /-- exponential sums -/
  bound : ε.DistLe 0 c B
  /-- quarter turns -/
  turn : ε.IsTurnInvariant

/-- `O` holds the kernels of the step with grid `g`, input form `κ` and covariance `C`, and the
given roots. -/
def StepOps.IsStep (O : StepOps Lattice Lattice) (g : StepGrid) (C : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef) : Prop :=
  O.cov = C ∧ O.pred = g.pred C ∧ O.avg = g.avg ∧ O.root = edgeKer ε ∧ O.root' = edgeKer ε'

/-- **The kernels of a regular step** (p.obs.scalar, l.obs.isometry): grid, input form `κ`,
covariance `C`, roots `ε, ε'` and maps `O`, with the constants of the classes. `exists_regularTower`
in `Statements/Obs/Assembly.lean` gives such kernels at every level, with constants independent of
the sides and of the level. -/
structure StepOps.IsRegularStep (O : StepOps Lattice Lattice) (g : StepGrid) (A : ℕ → ℝ)
    (F : FormClass) (c₀ c B : ℝ)
    (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef) : Prop where
  /-- the grid -/
  grid : g.IsRegular A
  /-- the input form -/
  form : IsForm F κ
  /-- the output form -/
  form' : IsForm F (g.nextForm C)
  /-- the covariance -/
  cov : g.IsCovariance κ C
  /-- the input root -/
  root : ε.IsRoot κ c₀ c B
  /-- the output root -/
  root' : ε'.IsRoot (g.nextForm C) c₀ c B
  /-- the kernels are those of the step -/
  step : O.IsStep g C ε ε'
  /-- the identities -/
  exact : O.IsExact unitStep unitStep c₀
  /-- the bounds -/
  bounded : O.IsBounded g c B
  /-- translations and quarter turns -/
  covariant : O.IsCovariant g

open Classical in
/-- The kernels `𝖤, 𝖤', 𝖬, 𝖭` truncated at distance `s` in fine units (L1207-L1208). -/
noncomputable def StepOps.trunc (O : StepOps Lattice Lattice) (g : StepGrid) (s : ℝ) :
    StepOps Lattice Lattice where
  cov := O.cov
  pred := O.pred
  avg := O.avg
  root e f := if euclNorm (e.1 - f.1) ≤ s then O.root e f else 0
  root' e f := if g.side * euclNorm (e.1 - f.1) ≤ s then O.root' e f else 0
  isoM ρ r := if Sum.elim (fun ρ => g.centreDist (rowSite ρ) (rowSite r))
    (fun Y => g.side * euclNorm (Y - rowSite r)) ρ ≤ s then O.isoM ρ r else 0
  isoN h r := if g.side * euclNorm (Sum.elim rowSite id h - rowSite r) ≤ s then O.isoN h r else 0

end SigmaModel
