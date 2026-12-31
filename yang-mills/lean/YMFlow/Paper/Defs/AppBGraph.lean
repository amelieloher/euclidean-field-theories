module

public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Paper.Defs.AppBFun
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Gauge conditions and the connected vacuum graphs (Appendix B, s.fieldenergy)

The paper, sections/B-twoloop.tex:11-57. Defined here:
* gauge conditions (B:15) as data: a target `GaugeTarget` (a label type `T` with the components `comp`, the
  site of each component, the action of a gauge transformation `rep` and the translations `shift`;
  the general gauge action of B:13-15, not only point-valued conditions) and the
  kernels of `𝔨_U` and of `(𝔨_U𝒟_U(0))⁻¹` into it, on `ℤ⁴` and on the tori, with the predicate `IsGaugeCond`;
  the orthogonal gauge (B:17) and the tree gauge;
* on `ℤ⁴` at `U_* = Ũ^{(t)}`, `V = U^{(t)}` (B:55), as power series in `t`: the second derivative of `Φ` on the
  free links, its inverse `𝒢^𝒯` in the tree gauge, extended by zero (B:29; by the formal Neumann series from
  the inverse at `t = 0`, B:57), the projection `Π_𝔨` (B:29), the lines `Π_𝔨𝒢^𝒯Π_𝔨*`, and the vertices: the
  derivatives at `A = 0` of `Φ`, `W_{∞,1}`, `W_{∞,2}`, `-log 𝔥` and `-log|det(𝔨_*𝒟(A))|` (B:41);
* vacuum graphs in a finite encoding (vertices `Fin n` with kinds, slots `Fin m` with the vertex they belong to,
  lines as a fixed-point-free involution of the slots), connectedness, order, the symmetry group, the value
  (B:41), and `𝔉₂(t)` (B:55), the sum of the values of the connected vacuum graphs of order `β^{-1}`.
The graphs are summed over isomorphism classes: every encoding is weighted by one over the number of
encodings isomorphic to it. Their number is finite: if `#Φ - #W₂ - m/2 = -1` and every vertex of `Φ` has at
least three slots, then `#Φ ≤ 2`, `#W₂ ≤ 1`, `m ≤ 6`, and a connected graph with lines has at most `m`
vertices. Every sum over labels is a `tsum`; the paper proves that they converge absolutely (B:57).
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped Classical ENNReal

namespace YMFlow

variable {N : ℕ}

/-! ## Gauge conditions (B:13-17) -/

/-- The kernel of `𝒟_U(A)` (B:11, `gaugeDerivD`) on a lattice `R`: entry `((e,α),(x,β))` is the
component `α` at `e` of the image of the gauge parameter `u_β` at `x`. -/
def gaugeDKer {R : Type} [CommRing R] (U : Field R (SU N)) (A : Field R (Lie N)) (i : Link R × LieIdx N)
    (φ : Pt R × LieIdx N) : ℝ :=
  inner ℝ (lieBasis N i.2) (gaugeDerivD U A (Pi.single φ.1 (lieBasis N φ.2)) i.1)

/-- The point `x` (the start of a link) lies in the cell `{0,…,b-1}⁴`. -/
def InCellB (b : ℕ) (x : Pt ℤ) : Prop := ∀ i, 0 ≤ x i ∧ x i < b

/-- **The target of a gauge condition** on a lattice `R` (B:15): the components of the target
space are the labels `τ : T` with `comp τ`; `site τ` is the point of a label (for the decay and the cells), `rep g`
the matrix of the action of the gauge transformation `g` on the target coordinates, and `shift v` the translation of
the labels by a coarse vector `v`. -/
structure GaugeTarget (R : Type) (N : ℕ) (T : Type) where
  /-- The labels which are components of the target (the others carry nothing). -/
  comp : T → Prop
  /-- The point of a target label. -/
  site : T → Pt R
  /-- The action of a gauge transformation on the target coordinates. -/
  rep : Gauge R N → T → T → ℝ
  /-- The translation of the target labels by a vector. -/
  shift : Pt R → T → T

/-- The kernels of a gauge condition on a lattice `R` with the target labels `T` (B:15): `k U` is the kernel of
`𝔨_U`, from the field labels to the target labels, and `inv U` the kernel of `(𝔨_U𝒟_U(0))⁻¹`, from the target
labels to the gauge labels (only the internal gauge labels are used). -/
structure GaugeKernels (R : Type) (N : ℕ) (T : Type) where
  /-- The kernel of `𝔨_U`. -/
  k : Field R (SU N) → T → Link R × LieIdx N → ℝ
  /-- The kernel of `(𝔨_U𝒟_U(0))⁻¹`. -/
  inv : Field R (SU N) → Pt R × LieIdx N → T → ℝ

/-- The requirements of B:15 on the target alone: `rep` is a representation of the gauge group on the components
(the labels with `comp`; the products converge absolutely), with no locality or range condition (M3C finding 4),
which does not mix the components with the other target labels, covariant under the translations by the coarse
vectors, which act on the target labels (`shift 0 = id`, `shift (v + w) = shift v ∘ shift w`; M3A finding 4), and
there are finitely many target labels with their point in a cell (`inCell`), as many as internal gauge labels (B:15,
"as many components per cell as the internal functions"; `Finite` first, since `Nat.card` of an infinite type is
`0`). By the translations the same holds in every cell. -/
def GaugeTarget.IsRepOn {R T : Type} [CommRing R] (coarse inCell : Pt R → Prop) (tg : GaugeTarget R N T) : Prop :=
  (∀ τ τ', tg.comp τ → tg.comp τ' → tg.rep 1 τ τ' = if τ = τ' then 1 else 0) ∧
  (∀ (g g' : Gauge R N) τ τ'', tg.comp τ → tg.comp τ'' →
    Summable (fun τ' : {τ' : T // tg.comp τ'} => |tg.rep g τ τ' * tg.rep g' τ' τ''|) ∧
    tg.rep (g * g') τ τ'' = ∑' τ' : {τ' : T // tg.comp τ'}, tg.rep g τ τ' * tg.rep g' τ' τ'') ∧
  (∀ (g : Gauge R N) τ τ', tg.rep g τ τ' ≠ 0 → (tg.comp τ ↔ tg.comp τ')) ∧
  (∀ τ, tg.shift 0 τ = τ) ∧
  (∀ v w, coarse v → coarse w → ∀ τ, tg.shift (v + w) τ = tg.shift v (tg.shift w τ)) ∧
  (∀ v, coarse v → ∀ (g : Gauge R N) τ τ',
    tg.rep (fun x => g (x + v)) τ τ' = tg.rep g (tg.shift v τ) (tg.shift v τ')) ∧
  (∀ v, coarse v → ∀ τ, tg.site (tg.shift v τ) = tg.site τ + v) ∧
  (∀ v, coarse v → ∀ τ, tg.comp (tg.shift v τ) ↔ tg.comp τ) ∧
  Finite {τ : T // tg.comp τ ∧ inCell (tg.site τ)} ∧
  Nat.card {τ : T // tg.comp τ ∧ inCell (tg.site τ)} =
    Nat.card {φ : Pt R × LieIdx N // inCell φ.1 ∧ ¬ coarse φ.1}

/-- The requirements of B:15 on one lattice `R` (`ℤ⁴`, or a torus whose side is a multiple of `b`), with
`coarse` the points of `bℤ⁴`, the target `tg`, plaquettes at most `δ`, and the constants `c`, `C_l` of the
decay: for every field `U` with small plaquettes, `inv U` is the two-sided inverse of `𝔨_U𝒟_U(0)` between the
internal functions and the target; `𝔨_{gU}` is the conjugate of `𝔨_U` by the action `A_e ↦ Ad_{g(x)}A_e`
(`e = (x,i)`) of `g` on the field coordinates and by `tg.rep g` on the target (the target
representation is a parameter); `𝔨_{θU} = θ𝔨_Uθ⁻¹` for the translations by the coarse vectors; the kernels are
analytic in `U` in the chart `A ↦ exp(A)U` on the bounded fields (the Banach space `ℓ^∞` of the fields; M3C finding 4),
and their derivatives of every order `l` there, in bounded directions `A_1, …, A_l`, are the absolutely convergent
sums over `e_1, …, e_l` of the coordinate derivatives in the directions `A_r(e_r)` (for B:67-71);
the coefficients of their derivatives of every order `l` in `U` are at most `C_l exp(-c d)` with `d` the diameter
of all labels (Core `tupleDiam`; a target label at its point). -/
def IsGaugeCondOn {R T : Type} [CommRing R] [CoordAbs R] (coarse : Pt R → Prop) (tg : GaugeTarget R N T)
    (δ c : ℝ) (C : ℕ → ℝ) (G : GaugeKernels R N T) : Prop :=
  ∀ U : Field R (SU N), (∀ p : Plaq R, absSU (hol U p) ≤ δ) →
    (∀ φ φ' : Pt R × LieIdx N, ¬ coarse φ.1 → ¬ coarse φ'.1 →
      ∑' τ : T, (if tg.comp τ then G.inv U φ τ * ∑' i : Link R × LieIdx N, G.k U τ i * gaugeDKer U 0 i φ'
        else 0) = if φ = φ' then 1 else 0) ∧
    (∀ τ τ' : T, tg.comp τ → tg.comp τ' →
      ∑' φ : Pt R × LieIdx N, (if coarse φ.1 then 0 else
        (∑' i : Link R × LieIdx N, G.k U τ i * gaugeDKer U 0 i φ) * G.inv U φ τ') =
        if τ = τ' then 1 else 0) ∧
    (∀ (g : Gauge R N) (τ : T) (i : Link R × LieIdx N), tg.comp τ →
      G.k (gaugeAct g U) τ i = ∑' τ' : T, if tg.comp τ' then ∑ γ', tg.rep g τ τ' * G.k U τ' (i.1, γ') *
        adSUMat (g i.1.1)⁻¹ γ' i.2 else 0) ∧
    (∀ v : Pt R, coarse v → ∀ (τ : T) (i : Link R × LieIdx N),
      G.k (translate v U) τ i = G.k U (tg.shift v τ) ((i.1.1 + v, i.1.2), i.2)) ∧
    (∀ (τ : T) (i : Link R × LieIdx N),
      AnalyticAt ℝ (fun A : lp (fun _ : Link R => Lie N) ∞ => G.k (expMul (fun e => A e) U) τ i) 0) ∧
    (∀ (φ : Pt R × LieIdx N) (τ : T),
      AnalyticAt ℝ (fun A : lp (fun _ : Link R => Lie N) ∞ => G.inv (expMul (fun e => A e) U) φ τ) 0) ∧
    (∀ (l : ℕ) (Ad : Fin l → lp (fun _ : Link R => Lie N) ∞) (τ : T) (i : Link R × LieIdx N),
      Summable (fun es : Fin l → Link R =>
        |dirDeriv (fun A => G.k (expMul A U) τ i) 0 es (fun r => Ad r (es r))|) ∧
      iteratedFDeriv ℝ l (fun A : lp (fun _ : Link R => Lie N) ∞ => G.k (expMul (fun e => A e) U) τ i) 0 Ad =
        ∑' es : Fin l → Link R, dirDeriv (fun A => G.k (expMul A U) τ i) 0 es (fun r => Ad r (es r))) ∧
    (∀ (l : ℕ) (Ad : Fin l → lp (fun _ : Link R => Lie N) ∞) (φ : Pt R × LieIdx N) (τ : T),
      Summable (fun es : Fin l → Link R =>
        |dirDeriv (fun A => G.inv (expMul A U) φ τ) 0 es (fun r => Ad r (es r))|) ∧
      iteratedFDeriv ℝ l (fun A : lp (fun _ : Link R => Lie N) ∞ => G.inv (expMul (fun e => A e) U) φ τ) 0 Ad =
        ∑' es : Fin l → Link R, dirDeriv (fun A => G.inv (expMul A U) φ τ) 0 es (fun r => Ad r (es r))) ∧
    (∀ (l : ℕ) (es : Fin l → Link R) (α : Fin l → LieIdx N) (τ : T) (i : Link R × LieIdx N),
      |dirDeriv (fun A => G.k (expMul A U) τ i) 0 es (fun r => lieBasis N (α r))| ≤
        C l * Real.exp (-(c * (tupleDiam (Matrix.vecCons (tg.site τ, (0 : Dir)) (Matrix.vecCons i.1 es)) : ℝ)))) ∧
    ∀ (l : ℕ) (es : Fin l → Link R) (α : Fin l → LieIdx N) (φ : Pt R × LieIdx N) (τ : T),
      |dirDeriv (fun A => G.inv (expMul A U) φ τ) 0 es (fun r => lieBasis N (α r))| ≤
        C l * Real.exp (-(c * (tupleDiam (Matrix.vecCons (φ.1, (0 : Dir))
          (Matrix.vecCons (tg.site τ, (0 : Dir)) es)) : ℝ)))

/-- **A gauge condition** (B:15), as data: the targets and the kernels on `ℤ⁴` (labels `T`) and on every torus
(labels `TT L`), and the projection of the target labels of `ℤ⁴` to those of the torus of side `L`. -/
structure GaugeCond (N : ℕ) (T : Type) (TT : ℕ+ → Type) where
  /-- The target on `ℤ⁴`. -/
  tgZ : GaugeTarget ℤ N T
  /-- The kernels on `ℤ⁴`. -/
  onZ : GaugeKernels ℤ N T
  /-- The target on the torus of side `L`. -/
  tgT : (L : ℕ+) → GaugeTarget (Torus L) N (TT L)
  /-- The kernels on the torus of side `L` (used for the sides which are multiples of `b`). -/
  onT : (L : ℕ+) → GaugeKernels (Torus L) N (TT L)
  /-- The projection of the target labels. -/
  tproj : (L : ℕ+) → T → TT L

/-- The convergence of the coefficients on the tori to those on `ℤ⁴` (B:15): for torus fields `U_m` on tori
whose sides tend to infinity which converge link by link to a field `U` of `ℤ⁴` (all with plaquettes at
most `δ`), the coefficients of the derivatives of the kernels at the projected labels converge. -/
def GaugeCond.Converges {T : Type} {TT : ℕ+ → Type} (b : ℕ) (δ : ℝ) (G : GaugeCond N T TT) : Prop :=
  ∀ (U : Field ℤ (SU N)) (Ls : ℕ → ℕ+) (Us : (m : ℕ) → Field (Torus (Ls m)) (SU N)),
    (∀ p, absSU (hol U p) ≤ δ) → (∀ m, b ∣ (Ls m : ℕ)) → (∀ m p, absSU (hol (Us m) p) ≤ δ) →
    Tendsto (fun m => (Ls m : ℕ)) atTop atTop →
    (∀ e, Tendsto (fun m => periodic (Ls m) (Us m) e) atTop (𝓝 (U e))) →
    ∀ (l : ℕ) (es : Fin l → Link ℤ) (α : Fin l → LieIdx N) (τ : T),
      (∀ i : FLab N, Tendsto (fun m => dirDeriv (fun A => (G.onT (Ls m)).k (expMul A (Us m))
          (G.tproj (Ls m) τ) (projLink (Ls m) i.1, i.2)) 0 (fun r => projLink (Ls m) (es r))
          (fun r => lieBasis N (α r))) atTop
        (𝓝 (dirDeriv (fun A => G.onZ.k (expMul A U) τ i) 0 es (fun r => lieBasis N (α r))))) ∧
      ∀ φ : GLab N, Tendsto (fun m => dirDeriv (fun A => (G.onT (Ls m)).inv (expMul A (Us m))
          (proj (Ls m) φ.1, φ.2) (G.tproj (Ls m) τ)) 0 (fun r => projLink (Ls m) (es r))
          (fun r => lieBasis N (α r))) atTop
        (𝓝 (dirDeriv (fun A => G.onZ.inv (expMul A U) φ τ) 0 es (fun r => lieBasis N (α r))))

/-- **`G` is a gauge condition** for the block side `b` (B:15): for some `δ > 0` and constants `c > 0`, `C_l`, the
targets satisfy `GaugeTarget.IsRepOn` and the kernels `IsGaugeCondOn` on `ℤ⁴` and on every torus whose side is a
multiple of `b` with the same constants ("uniformly in `U` and `Λ`"); the projection of the target labels commutes
with the points, preserves the components, is onto, and identifies exactly the labels which differ by a period of
the torus (so it maps the labels of `ℤ⁴` with their point in a cell bijectively to those of the torus with their
point in the projected cell; M3C finding 4); and the coefficients converge (`GaugeCond.Converges`). -/
def IsGaugeCond {T : Type} {TT : ℕ+ → Type} (b : ℕ) (G : GaugeCond N T TT) : Prop :=
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ C : ℕ → ℝ,
    G.tgZ.IsRepOn (InCoarseZ b) (InCellB b) ∧ IsGaugeCondOn (InCoarseZ b) G.tgZ δ c C G.onZ ∧
    (∀ L : ℕ+, b ∣ (L : ℕ) →
      (G.tgT L).IsRepOn (InCoarseT b (L := L)) (fun x => InCellB b (liftPt x)) ∧
      IsGaugeCondOn (InCoarseT b (L := L)) (G.tgT L) δ c C (G.onT L) ∧
      (∀ τ, (G.tgT L).site (G.tproj L τ) = proj L (G.tgZ.site τ)) ∧
      (∀ τ, (G.tgT L).comp (G.tproj L τ) ↔ G.tgZ.comp τ) ∧
      Function.Surjective (G.tproj L) ∧
      ∀ τ τ', G.tproj L τ = G.tproj L τ' ↔ ∃ v : Pt ℤ, (∀ k, (L : ℤ) ∣ v k) ∧ τ' = G.tgZ.shift v τ) ∧
    G.Converges b δ

/-- The target of the gauge conditions whose components are labelled like the internal functions, a point outside
the coarse points `coarse` and a colour index, on which `g` acts by `Ad(g(gpos x))` (the orthogonal gauge,
`gpos x = x`). -/
def ptTarget {R : Type} [CommRing R] (coarse : Pt R → Prop) (gpos : Pt R → Pt R) :
    GaugeTarget R N (Pt R × LieIdx N) where
  comp τ := ¬ coarse τ.1
  site τ := τ.1
  rep g τ τ' := if τ.1 = τ'.1 then adSUMat (g (gpos τ.1)) τ.2 τ'.2 else 0
  shift v τ := (τ.1 + v, τ.2)

/-- **The orthogonal gauge** (B:17, B:306): `𝔨_UA` is the restriction of `𝒟_U(0)*A` to the points outside
`bℤ⁴`, so its kernel is the transpose of `gaugeDKer`; the target is `ptTarget` with `gpos = id`. The kernels
`invZ`, `invT L` of the inverses of `𝔨_U𝒟_U(0)` are those of `IsGaugeCondOn` (unique; that they exist and satisfy
the requirements is the Combes-Thomas argument of B:17, a statement). -/
def orthoGauge (b : ℕ) (invZ : Field ℤ (SU N) → GLab N → GLab N → ℝ)
    (invT : (L : ℕ+) → Field (Torus L) (SU N) → Pt (Torus L) × LieIdx N → Pt (Torus L) × LieIdx N → ℝ) :
    GaugeCond N (GLab N) fun L => Pt (Torus L) × LieIdx N where
  tgZ := ptTarget (InCoarseZ b) id
  onZ := ⟨fun U τ i => gaugeDKer U 0 i τ, invZ⟩
  tgT := fun L => ptTarget (InCoarseT b (L := L)) id
  onT := fun L => ⟨fun U τ i => gaugeDKer U 0 i τ, invT L⟩
  tproj := fun L τ => (proj L τ.1, τ.2)

/-- The target of the tree gauge (B:17): the components are labelled by the links of the tree `𝒯` (`tree`) with a
colour index, at the starting point of the link, on which `g` acts by `Ad(g(x_e))`, as on the field coordinates. -/
def treeTarget {R : Type} [CommRing R] (tree : Link R → Prop) : GaugeTarget R N (Link R × LieIdx N) where
  comp τ := tree τ.1
  site τ := τ.1.1
  rep g τ τ' := if τ.1 = τ'.1 then adSUMat (g τ.1.1) τ.2 τ'.2 else 0
  shift v τ := ((τ.1.1 + v, τ.1.2), τ.2)

/-- **The tree gauge** (B:17): `𝔨_UA = A|_𝒯` (M1 `inTree`, AppB `treeGaugeK`), independent of `U`; the target is
`treeTarget`. The inverses `invZ`, `invT L` (sums of transports along the paths of `𝒯` in one cell) are those of
`IsGaugeCondOn`. -/
def treeGauge (b : ℕ) (invZ : Field ℤ (SU N) → GLab N → FLab N → ℝ)
    (invT : (L : ℕ+) → Field (Torus L) (SU N) → Pt (Torus L) × LieIdx N → Link (Torus L) × LieIdx N → ℝ) :
    GaugeCond N (FLab N) fun L => Link (Torus L) × LieIdx N where
  tgZ := treeTarget (inTree b)
  onZ := ⟨fun _ τ i => if τ = i then 1 else 0, invZ⟩
  tgT := fun L => treeTarget (inTreeT b (L := L))
  onT := fun L => ⟨fun _ τ i => if τ = i then 1 else 0, invT L⟩
  tproj := fun L τ => (projLink L τ.1, τ.2)

/-! ## Lines and vertices on `ℤ⁴` at `Ũ^{(t)}` (B:29, B:41, B:55) -/

/-- `𝒩_U = (𝔨_U𝒟_U(0))⁻¹𝔨_U` (B:29, B:309), from the field labels to the internal gauge labels, extended by `0`
at the gauge labels of `bℤ⁴` (where `G.inv` is not constrained). -/
def gaugeNZ {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) (b : ℕ) (U : Field ℤ (SU N)) (φ : GLab N)
    (i : FLab N) : ℝ :=
  if InCoarseZ b φ.1 then 0 else ∑' τ : T, if tg.comp τ then G.inv U φ τ * G.k U τ i else 0

/-- **`Π_𝔨 = I - 𝒟(0)(𝔨_*𝒟(0))⁻¹𝔨_*`** at `U_* = U` (B:29), a kernel on the field labels. -/
def gaugeProjZ {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) (b : ℕ) (U : Field ℤ (SU N))
    (i j : FLab N) : ℝ :=
  (if i = j then 1 else 0) -
    ∑' φ : GLab N, if InCoarseZ b φ.1 then 0 else gaugeDKer U 0 i φ * gaugeNZ tg G b U φ j

/-- **`[tⁿ] f(exp(tA))` by insertion** of a field `A` of polynomial growth into the Taylor series of `f` at the
flat field (11:184, "Fields of polynomial growth can be inserted in the Taylor series at $V=1$, order by
order"; B:55, "with every line and vertex expanded in powers of~$t$"):
`(n!)⁻¹ Σ_{e_1,…,e_n} D^n f(1)[A_{e_1} at e_1, …, A_{e_n} at e_n]` in the coordinates `exp(B)` (M1 `dirDeriv`).
It is used for the kernels of a gauge condition at `Ũ^{(t)} = exp(tÃ^{(1)})` (11:35), which depend on all links:
their analyticity along finitely many links does not give derivatives along the unbounded field
`Ã^{(1)}`. The sum converges absolutely under `IsGaugeCond` (the coefficients of the
derivatives decay exponentially in the diameter of all labels, `Ã^{(1)}` grows linearly), a statement;
for a function of finitely many links it is the Taylor coefficient. -/
def insertCoef (f : Field ℤ (SU N) → ℝ) (n : ℕ) (A : Field ℤ (Lie N)) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑' es : Fin n → Link ℤ, dirDeriv (fun B => f (expField B)) 0 es (fun r => A (es r))

section Graphs

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- `[tⁿ]` of the second derivative of `A ↦ Φ(exp(A)Ũ^{(t)}, U^{(t)})` on the free links (B:29, B:55; S11Crit
`critHessZ`). -/
def hessCoefT (n : ℕ) (p p' : FreeLinkZ K.b N) : ℝ :=
  taylorCoeff n fun t => critHessZ K W0 (magField X t) (magTilde K.b X t) p p'

/-- The inverse at `t = 0` of the second derivative on the free links, with an exponentially decaying kernel
(S11Crit `IsInvExpZ`); it is unique. -/
def IsTreeInv0 (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) : Prop :=
  IsInvExpZ (fun p p' => ((hessCoefT K W0 X 0 p p' : ℝ) : ℂ)) (fun p p' => ((G0 p p' : ℝ) : ℂ))

/-- **`[tⁿ]𝒢^𝒯`** (B:29, B:57): the inverse in the tree gauge as a power series in `t`, from the inverse
`G0` at `t = 0` (`IsTreeInv0`) by `𝒢^{[n]} = -Σ_{k=1}^n 𝒢^{[0]}H^{[k]}𝒢^{[n-k]}` ("the lines are sums of
products of the inverse at `t = 0` with kernels of polynomial growth"). -/
def treeInvCoef (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) :
    ℕ → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ
  | 0 => G0
  | n + 1 => fun p p'' => -∑' p' : FreeLinkZ K.b N, G0 p p' * ∑ k : Fin (n + 1),
      ∑' p''' : FreeLinkZ K.b N, hessCoefT K W0 X ((k : ℕ) + 1) p' p''' * treeInvCoef G0 (n - k) p''' p''
termination_by n => n
decreasing_by omega

/-- `[tⁿ]𝒢^𝒯` extended by zero to all field labels (B:29). -/
def treeInvExt (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (n : ℕ) (i j : FLab N) : ℝ :=
  if h : ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1 then treeInvCoef K W0 X G0 n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- **The line `[tⁿ](Π_𝔨𝒢^𝒯Π_𝔨*)(i,j)`** (B:29, B:41, B:55) at `U_* = Ũ^{(t)}`: the coefficients of `Π_𝔨` by
insertion of `Ã^{(1)}` (S11 `magTildeA1`, `Ũ^{(t)} = exp(tÃ^{(1)})`, 11:35) into its Taylor series at the flat
field (`insertCoef`), `𝒢^𝒯` by `treeInvCoef`. -/
def lineCoef {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T)
    (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (n : ℕ) (i j : FLab N) : ℝ :=
  ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), if (a : ℕ) + a' ≤ n then
    ∑' k : FLab N, ∑' l : FLab N,
      insertCoef (fun U => gaugeProjZ tg G K.b U i k) a (magTildeA1 K.b X) * treeInvExt K W0 X G0 a' k l *
        insertCoef (fun U => gaugeProjZ tg G K.b U j l) (n - a - a') (magTildeA1 K.b X)
  else 0

end Graphs

/-- The derivative of order `l ≥ 1` at `A = 0` of a local action `W = Σ_x Σ_X a_X ∘ θ_x` in the coordinates
`exp(A)U` on `ℤ⁴`, at the links `e_r` in the directions `Y_r`, summed over all translates (the formal sum has
these derivatives; AppBLat `transDerivW` in the transport coordinates). Positive orders only (`NeZero l`; M3A
finding 4h, M3C finding 6): the order `0`, the value of the formal sum, is not defined on `ℤ⁴` (03:12); the
vertices with `d = 0` are `cellVertex` (B:55). -/
def actionDerivZ {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (U : Field ℤ (SU N)) {l : ℕ} [NeZero l]
    (es : Fin l → Link ℤ) (Ys : Fin l → Lie N) : ℝ :=
  ∑' p : Pt ℤ × Finset (Link ℤ), dirDeriv (fun A => W.a p.2 (translate p.1 (expMul A U))) 0 es Ys

/-- `-log 𝔥(A)` on `ℤ⁴` (B:27), normalised by `𝔥(0)`: `𝔥` is the density of Haar measure in the coordinates
`exp(A)U_*`, which by the invariance of Haar measure is `Π_e J(A_e)` with the density `J` of the exponential
chart (M1 `HaarChart`, `logUpsilonNeg`). A `tsum`, finite for `A` of finite support. -/
def negLogHaarZ (H : HaarChart N) (A : Field ℤ (Lie N)) : ℝ := ∑' e : Link ℤ, logUpsilonNeg H (A e)

/-- The enumeration in increasing order of the elements of `Fin d` which a map `σ` sends to `k`. -/
def fiberEnum {d m : ℕ} (σ : Fin d → Fin m) (k : Fin m) :
    Fin (Finset.univ.filter fun r => σ r = k).card → Fin d :=
  fun r => (Finset.univ.filter fun r => σ r = k).orderEmbOfFin rfl r

/-- The derivative `𝒟_B` of `A ↦ 𝒟_U(A)` at `A = 0` at the field labels `is` (B:313, AppBLat `Dker` in the
transport coordinates), as a kernel from gauge labels to field labels. -/
def gaugeDDerivZ (U : Field ℤ (SU N)) {l : ℕ} (is : Fin l → FLab N) (i : FLab N) (φ : GLab N) : ℝ :=
  dirDeriv (fun A => gaugeDKer U A i φ) 0 (fun r => (is r).1) fun r => lieBasis N (is r).2

/-- The factor `k` of a term of the trace of `logDetDerivZ`: `Σ_i 𝒩(φ_k,i)(𝒟_{σ⁻¹(k)})(i,φ_{k+1})`. -/
def logDetFactor {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) (b : ℕ) (U : Field ℤ (SU N))
    {d m : ℕ} (is : Fin d → FLab N) (σ : Fin d → Fin m) (φs : Fin m → GLab N) (k : Fin m) : ℝ :=
  ∑' i : FLab N, gaugeNZ tg G b U (φs k) i * gaugeDDerivZ U (fun r => is (fiberEnum σ k r)) i (φs (finRotate m k))

/-- A term of the trace of `logDetDerivZ` at the internal gauge labels `φs`: the product of the factors. -/
def logDetTerm {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) (b : ℕ) (U : Field ℤ (SU N))
    {d m : ℕ} (is : Fin d → FLab N) (σ : Fin d → Fin m) (φs : Fin m → GLab N) : ℝ :=
  if ∀ k, ¬ InCoarseZ b (φs k).1 then ∏ k : Fin m, logDetFactor tg G b U is σ φs k else 0

/-- **The vertex of `-log|det(𝔨_*𝒟(A))|`** of order `d` (B:41) at the field labels `is`: with
`𝒩 = (𝔨_*𝒟(0))⁻¹𝔨_*`, `-log|det(𝔨_*𝒟(A))|` is a constant plus `-Tr log(I + 𝒩(𝒟(A) - 𝒟(0)))` (B:313), whose
derivative of order `d ≥ 1` at `A = 0` is `Σ_{m=1}^d ((-1)^m/m) Σ_σ Tr(𝒩𝒟_{σ⁻¹(0)}⋯𝒩𝒟_{σ⁻¹(m-1)})` over the
surjections `σ` from the `d` slots onto `m` factors; the trace runs over the internal gauge labels. -/
def logDetDerivZ {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) (b : ℕ) (U : Field ℤ (SU N)) {d : ℕ}
    (is : Fin d → FLab N) : ℝ :=
  ∑ m : Fin (d + 1), if (m : ℕ) = 0 then 0 else
    ((-1 : ℝ) ^ (m : ℕ) / (m : ℕ)) * ∑ σ : Fin d → Fin m, if Function.Surjective σ then
      ∑' φs : Fin m → GLab N, logDetTerm tg G b U is σ φs
    else 0

/-- The kinds of vertices (B:41): `Φ` (with at least three slots), `W_{∞,1}`, `W_{∞,2}`, `-log 𝔥` and
`-log|det(𝔨_*𝒟(A))|`. -/
inductive VKind
  | phi
  | w1
  | w2
  | logh
  | logdet
  deriving DecidableEq, Fintype

section Graphs

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 W1 W2 : LocalAction N c Cj) (H : HaarChart N)
  (X : Lie N) {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T)

/-- The vertices with `d = 0` in the convention of B:55: `Σ_x W°(θ_xU_*)` over the points `x` of the cell
`{0,…,b-1}⁴` for `W_{∞,1}` and `W_{∞,2}` (`Wcirc`); `-log 𝔥` and `-log|det|` are normalised at `A = 0`,
and `Φ` has no vertex with `d = 0`. Only the vertex `W_{∞,2}` enters `𝔉₂`. -/
def cellVertex (κ : VKind) (t : ℝ) : ℝ :=
  match κ with
  | .w1 => ∑ x : Dir → Fin K.b, Wcirc W1.toLocalTerms (translate (fun i => ((x i : ℕ) : ℤ)) (magTilde K.b X t))
  | .w2 => ∑ x : Dir → Fin K.b, Wcirc W2.toLocalTerms (translate (fun i => ((x i : ℕ) : ℤ)) (magTilde K.b X t))
  | _ => 0

/-- **The vertices** (B:41) at `U_* = Ũ^{(t)}`, `V = U^{(t)}` (B:55): the derivative at `A = 0` of order `d ≥ 1` at
the field labels `is` of `A ↦ Φ(exp(A)U_*, V)` (`PhiDiffZ`), of `W_{∞,1}` and `W_{∞,2}` at `exp(A)U_*`,
of `-log 𝔥` and of `-log|det(𝔨_*𝒟(A))|`; for `d = 0` the vertex `cellVertex` (M3C finding 6). The first four are
sums of terms which depend on finitely many links, and `graphFactor` takes their Taylor coefficients in `t` (that
these are the sums of the termwise coefficients, by the decay of part (i) of d.admissible, is a statement); the
coefficients of the last one, built from the kernels of the gauge condition, are taken by insertion (`insertCoef` in
`graphFactor`). -/
def vertexAt (κ : VKind) {d : ℕ} (is : Fin d → FLab N) (t : ℝ) : ℝ :=
  if hd : d = 0 then cellVertex K W1 W2 X κ t else
  haveI : NeZero d := ⟨hd⟩
  match κ with
  | .phi => dirDeriv (fun A => PhiDiffZ K W0 (magField X t) (magTilde K.b X t) (expMul A (magTilde K.b X t)))
      0 (fun r => (is r).1) fun r => lieBasis N (is r).2
  | .w1 => actionDerivZ W1.toLocalTerms (magTilde K.b X t) (fun r => (is r).1) fun r => lieBasis N (is r).2
  | .w2 => actionDerivZ W2.toLocalTerms (magTilde K.b X t) (fun r => (is r).1) fun r => lieBasis N (is r).2
  | .logh => dirDeriv (negLogHaarZ H) 0 (fun r => (is r).1) fun r => lieBasis N (is r).2
  | .logdet => logDetDerivZ tg G K.b (magTilde K.b X t) is

end Graphs

/-! ## Vacuum graphs (B:41) -/

/-- **A vacuum graph** with `n` vertices and `m` slots, encoded by the kinds of the vertices, the vertex of
each slot (the arguments of a vertex are its slots, in increasing order) and the partner of each slot (the
lines). -/
abbrev VacGraph (n m : ℕ) : Type := (Fin n → VKind) × (Fin m → Fin n) × (Fin m → Fin m)

namespace VacGraph

variable {n m : ℕ} (Γ : VacGraph n m)

/-- The kind of a vertex. -/
def kind (v : Fin n) : VKind := Γ.1 v

/-- The vertex of a slot. -/
def vert (s : Fin m) : Fin n := Γ.2.1 s

/-- The slot joined to a slot by a line. -/
def pair (s : Fin m) : Fin m := Γ.2.2 s

/-- The number of slots of a vertex, the order of its derivative. -/
def deg (v : Fin n) : ℕ := (Finset.univ.filter fun s => Γ.vert s = v).card

/-- The slots of a vertex in increasing order. -/
def slots (v : Fin n) : Fin (Γ.deg v) → Fin m :=
  fun r => (Finset.univ.filter fun s => Γ.vert s = v).orderEmbOfFin rfl r

/-- The lines join the slots in pairs and every vertex of `Φ` has at least three slots (B:41). -/
def IsValid : Prop :=
  (∀ s, Γ.pair (Γ.pair s) = s) ∧ (∀ s, Γ.pair s ≠ s) ∧ ∀ v, Γ.kind v = .phi → 3 ≤ Γ.deg v

/-- The graph is connected: the vertices with the adjacency of the lines form a connected graph (in
particular `n ≥ 1`). -/
def IsConnected : Prop :=
  (SimpleGraph.fromRel fun v w => ∃ s, Γ.vert s = v ∧ Γ.vert (Γ.pair s) = w).Connected

/-- The number of vertices of one kind. -/
def numKind (κ : VKind) : ℕ := (Finset.univ.filter fun v => Γ.kind v = κ).card

/-- Twice the order (B:41): the order is `#Φ - #W_{∞,2} - #lines`, and `#lines = m/2`. -/
def order2 : ℤ := 2 * ((Γ.numKind .phi : ℤ) - Γ.numKind .w2) - m

/-- `p` maps the graph `Γ` to `Γ'`: a permutation of the vertices and one of the slots which preserve the
kinds, the vertices of the slots and the lines. -/
def IsMap (Γ' : VacGraph n m) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) : Prop :=
  (∀ v, Γ'.kind (p.1 v) = Γ.kind v) ∧ (∀ s, Γ'.vert (p.2 s) = p.1 (Γ.vert s)) ∧
    ∀ s, Γ'.pair (p.2 s) = p.2 (Γ.pair s)

/-- **The order of the symmetry group** of the graph (B:41): the number of its automorphisms. -/
def symOrder : ℕ := Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) // Γ.IsMap Γ p}

/-- The number of encodings isomorphic to `Γ`: summing `1/classCard` over the encodings sums once over the
isomorphism classes. -/
def classCard : ℕ := Nat.card {Γ' : VacGraph n m // ∃ p, Γ.IsMap Γ' p}

end VacGraph

/-- `[tⁿ]` of a product of power series given by their coefficients. -/
def coefProdN {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ c : ι → Fin (n + 1), if ∑ k, (c k : ℕ) = n then ∏ k, f k (c k) else 0

section Graphs

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 W1 W2 : LocalAction N c Cj) (H : HaarChart N)
  (X : Lie N) {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ)

/-- The power series of the factors of the contraction of `Γ` at the labels `ℓ` of its slots: the vertices,
and the lines, each once at its smaller slot. The vertex of `-log|det(𝔨_*𝒟(A))|` is expanded by insertion of
`Ã^{(1)}` (`insertCoef`), the other vertices by their Taylor coefficients in `t`. -/
def graphFactor {n m : ℕ} (Γ : VacGraph n m) (ℓ : Fin m → FLab N) : Fin n ⊕ Fin m → ℕ → ℝ
  | .inl v => fun k => if Γ.kind v = .logdet then
        insertCoef (fun U => logDetDerivZ tg G K.b U fun r => ℓ (Γ.slots v r)) k (magTildeA1 K.b X)
      else taylorCoeff k fun t => vertexAt K W0 W1 W2 H X tg G (Γ.kind v) (fun r => ℓ (Γ.slots v r)) t
  | .inr s => fun k => if s < Γ.pair s then lineCoef K W0 X tg G G0 k (ℓ s) (ℓ (Γ.pair s))
      else if k = 0 then 1 else 0

/-- `[tⁿ]` of **the contraction** of the vertices of `Γ` with one line `Π_𝔨𝒢^𝒯Π_𝔨*` for each line (B:41, B:55):
the label of the first slot runs over the cell `{0,…,b-1}⁴` and the others over `ℤ⁴` (the choice of the slot
does not matter, by the covariance under the translations by `bℤ⁴`); a graph without lines is a vertex with
`d = 0` (`cellVertex`). -/
def contraction {n m : ℕ} (Γ : VacGraph n m) (nt : ℕ) : ℝ :=
  if h : 0 < m then
    ∑' ℓ : Fin m → FLab N, if InCellB K.b (ℓ ⟨0, h⟩).1.1 then
      coefProdN (graphFactor K W0 W1 W2 H X tg G G0 Γ ℓ) nt else 0
  else coefProdN (fun v k => taylorCoeff k fun t => cellVertex K W1 W2 X (Γ.kind v) t) nt

/-- `[tⁿ]` of **the value** of a graph with `n` vertices (B:41): `(-1)^{n+1}` times the contraction divided by
the order of the symmetry group. -/
def graphValue {n m : ℕ} (Γ : VacGraph n m) (nt : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) / Γ.symOrder * contraction K W0 W1 W2 H X tg G G0 Γ nt

/-- **`[tⁿ]𝔉₂(t)`** (B:55): the sum of the values of the connected vacuum graphs of order `β^{-1}` on `ℤ⁴` at
`U_* = Ũ^{(t)}`, `V = U^{(t)}`, for the gauge condition with the kernels `G` on `ℤ⁴` (`G.onZ` of an
`IsGaugeCond`) and the inverse `G0` at `t = 0` in the tree gauge (`IsTreeInv0`), with `Φ` from `W0 = W_{∞,0}`,
`W1 = W_{∞,1}`, `W2 = W_{∞,2}` and the Haar chart `H`; one term per isomorphism class (`classCard`). The graphs
have at most two vertices and six slots (M3A finding 4: a finite sum): with `#Φ` vertices of `Φ`, `m` slots and `n`
vertices, the order `-1` gives `m = 2(#Φ - #W₂) + 2 ≤ 2#Φ + 2`, and a connected graph with lines has
`m ≥ 3#Φ + (n - #Φ)`; so `n ≤ 2`, `#Φ ≤ 2` and `m ≤ 6` (without lines, `n = 1`). -/
def frakF2 (nt : ℕ) : ℝ :=
  ∑ nm ∈ Finset.range 3 ×ˢ Finset.range 7, ∑ Γ : VacGraph nm.1 nm.2,
    if Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = -2 then
      graphValue K W0 W1 W2 H X tg G G0 Γ nt / Γ.classCard
    else 0

/-- **The sums of `𝔉₂` converge absolutely** at the orders up to `nt` (B:41, B:57; M3A finding 4, M3C finding 3): for
every order `j ≤ nt`, the contraction over the labels of the slots of every graph of `frakF2`; the double sum of each
line (`lineCoef`); the sums of the insertion (`insertCoef`) for the coefficients of `Π_𝔨` and of the vertices of
`-log|det|`; the sums of the recursion of `𝒢^𝒯` (`treeInvCoef`); and the inner sums of `gaugeNZ` (over the target
labels), of `gaugeProjZ` (over the gauge labels) and of `logDetDerivZ` (over the gauge labels of a trace and in each
factor), with their derivatives at the flat field in the inserted directions `Ã^{(1)}` of the orders up to `nt`
(the order `0` is the value), whose sums are the derivatives of these functions. -/
def F2AbsConv (nt : ℕ) : Prop :=
  let ins := fun {k : ℕ} (es : Fin k → Link ℤ) (r : Fin k) => magTildeA1 K.b X (es r)
  (∀ j ≤ nt, ∀ (n m : ℕ) (Γ : VacGraph n m) (h : 0 < m), Γ.IsValid → Γ.IsConnected → Γ.order2 = -2 →
    Summable fun ℓ : Fin m → FLab N =>
      |if InCellB K.b (ℓ ⟨0, h⟩).1.1 then coefProdN (graphFactor K W0 W1 W2 H X tg G G0 Γ ℓ) j else 0|) ∧
  (∀ (a a' a'' : ℕ) (i j : FLab N), a + a' + a'' ≤ nt → Summable fun p : FLab N × FLab N =>
    |insertCoef (fun U => gaugeProjZ tg G K.b U i p.1) a (magTildeA1 K.b X) * treeInvExt K W0 X G0 a' p.1 p.2 *
      insertCoef (fun U => gaugeProjZ tg G K.b U j p.2) a'' (magTildeA1 K.b X)|) ∧
  (∀ k ≤ nt, ∀ i j : FLab N, Summable fun es : Fin k → Link ℤ =>
    |dirDeriv (fun B => gaugeProjZ tg G K.b (expField B) i j) 0 es (ins es)|) ∧
  (∀ k ≤ nt, ∀ (d : ℕ) (is : Fin d → FLab N), Summable fun es : Fin k → Link ℤ =>
    |dirDeriv (fun B => logDetDerivZ tg G K.b (expField B) is) 0 es (ins es)|) ∧
  (∀ n < nt, ∀ (k : ℕ) (p' p'' : FreeLinkZ K.b N), k ≤ n → Summable fun p''' : FreeLinkZ K.b N =>
    |hessCoefT K W0 X (k + 1) p' p''' * treeInvCoef K W0 X G0 (n - k) p''' p''|) ∧
  (∀ n < nt, ∀ p p'' : FreeLinkZ K.b N, Summable fun p' : FreeLinkZ K.b N =>
    |G0 p p' * ∑ k : Fin (n + 1), ∑' p''' : FreeLinkZ K.b N,
      hessCoefT K W0 X ((k : ℕ) + 1) p' p''' * treeInvCoef K W0 X G0 (n - k) p''' p''|) ∧
  (∀ k ≤ nt, ∀ (es : Fin k → Link ℤ) (φ : GLab N) (i : FLab N),
    let f := fun (τ : T) (B : Field ℤ (Lie N)) =>
      if tg.comp τ then G.inv (expField B) φ τ * G.k (expField B) τ i else 0
    Summable (fun τ : T => |dirDeriv (f τ) 0 es (ins es)|) ∧
    dirDeriv (fun B => gaugeNZ tg G K.b (expField B) φ i) 0 es (ins es) =
      if InCoarseZ K.b φ.1 then 0 else ∑' τ : T, dirDeriv (f τ) 0 es (ins es)) ∧
  (∀ k ≤ nt, ∀ (es : Fin k → Link ℤ) (i j : FLab N),
    let f := fun (φ : GLab N) (B : Field ℤ (Lie N)) =>
      if InCoarseZ K.b φ.1 then 0 else gaugeDKer (expField B) 0 i φ * gaugeNZ tg G K.b (expField B) φ j
    Summable (fun φ : GLab N => |dirDeriv (f φ) 0 es (ins es)|) ∧
    dirDeriv (fun B => gaugeProjZ tg G K.b (expField B) i j) 0 es (ins es) =
      (if k = 0 ∧ i = j then 1 else 0) - ∑' φ : GLab N, dirDeriv (f φ) 0 es (ins es)) ∧
  ∀ k ≤ nt, ∀ (es : Fin k → Link ℤ) (d m : ℕ) (is : Fin d → FLab N) (σ : Fin d → Fin m),
    Summable (fun φs : Fin m → GLab N =>
      |dirDeriv (fun B => logDetTerm tg G K.b (expField B) is σ φs) 0 es (ins es)|) ∧
    dirDeriv (fun B => ∑' φs : Fin m → GLab N, logDetTerm tg G K.b (expField B) is σ φs) 0 es (ins es) =
      ∑' φs : Fin m → GLab N, dirDeriv (fun B => logDetTerm tg G K.b (expField B) is σ φs) 0 es (ins es) ∧
    ∀ (φs : Fin m → GLab N) (kk : Fin m),
      let f := fun (i : FLab N) (B : Field ℤ (Lie N)) => gaugeNZ tg G K.b (expField B) (φs kk) i *
        gaugeDDerivZ (expField B) (fun r => is (fiberEnum σ kk r)) i (φs (finRotate m kk))
      Summable (fun i : FLab N => |dirDeriv (f i) 0 es (ins es)|) ∧
      dirDeriv (fun B => logDetFactor tg G K.b (expField B) is σ φs kk) 0 es (ins es) =
        ∑' i : FLab N, dirDeriv (f i) 0 es (ins es)

end Graphs

end YMFlow
