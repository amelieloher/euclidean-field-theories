module

public import YMFlow.Paper.Defs.AppBGraph

/-!
# Successors of Appendix B definitions: `F2AbsConvS` and the vacuum graphs on a torus

The paper, sections/B-twoloop.tex:19-57 and 306-317. `AppBGraph.lean` is not changed (a
definition found defective is never edited; a successor is written). Defined here:
* `F2AbsConvS`, the successor of `F2AbsConv` (AppBGraph.lean:509-548). The last clause of `F2AbsConv`
  quantifies over every `σ : Fin d → Fin m`; at `d = 0`, `m = 1`, `k = 0` its terms are `(𝒩𝒟(0))(φ,φ) = 1` at every
  gauge label outside `bℤ⁴` (the first clause of `IsGaugeCondOn`), so it is false for every gauge condition (job
  see the refutation `not_F2AbsConv`, from the proof of l.fieldenergy). The sums which the clause controls are
  those of `logDetDerivZ`, the vertex of `-log|det(𝔨_*𝒟(A))|` of order `d` (B:41, B:317): its trace terms have
  `1 ≤ m ≤ d` factors and a surjection `σ` of the `d` slots onto them. `F2AbsConvS` is `F2AbsConv` with this
  clause restricted to `0 < m` and surjective `σ` (which forces `d ≥ 1`); all other clauses are unchanged.
* on a torus whose side is a multiple of `b` (B:19-43, the claim of B:43 that `F_h(V)`, `h ≥ 2`, is the sum of the
  values of the connected vacuum graphs of order `β^{1-h}`): the kernels `𝒩` and `Π_𝔨` of a gauge condition at
  `U_* = U` (B:29), the inverse `𝒢^𝒯` (`CfieldT`) extended by zero, the lines `Π_𝔨𝒢^𝒯Π_𝔨*`, the vertices
  (B:39, B:41: the derivatives at `A = 0` of `A ↦ Φ(exp(A)U_*,V)`, `W_{∞,1}`, `W_{∞,2}` at `exp(A)U_*`, `-log 𝔥` and
  `-log|det(𝔨_*𝒟(A))|`), the contraction and value of a vacuum graph (the encoding `VacGraph` of AppBGraph) and the
  sum `graphSumT` of the values of the connected vacuum graphs of order `β^{1-h}`. On a torus every sum is finite
  (the sum over the target labels has finitely many nonzero terms under `IsGaugeCond`, see `gaugeNT`).
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped Classical ENNReal

namespace YMFlow

variable {N : ℕ}

section Graphs

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 W1 W2 : LocalAction N c Cj) (H : HaarChart N)
  (X : Lie N) {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ)

/-- **The sums of `𝔉₂` converge absolutely** at the orders up to `nt` (B:41, B:57): the successor of
`F2AbsConv`. The same clauses: for every order `j ≤ nt`, the contraction over the labels of the slots of
every graph of `frakF2`; the double sum of each line (`lineCoef`); the sums of the insertion (`insertCoef`) for the
coefficients of `Π_𝔨` and of the vertices of `-log|det|`; the sums of the recursion of `𝒢^𝒯` (`treeInvCoef`); and the
inner sums of `gaugeNZ` (over the target labels), of `gaugeProjZ` (over the gauge labels) and of `logDetDerivZ` (over
the gauge labels of a trace and in each factor), with their derivatives at the flat field in the inserted directions
`Ã^{(1)}` of the orders up to `nt` (the order `0` is the value), whose sums are the derivatives of these functions.
The last clause runs over the traces of `logDetDerivZ` only: `1 ≤ m` factors and a surjection `σ` of the `d` slots
onto them (B:317; so `d ≥ 1`). -/
def F2AbsConvS (nt : ℕ) : Prop :=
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
    0 < m → Function.Surjective σ →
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

/-! ## Vacuum graphs on a torus at the critical point (B:19-43) -/

section Torus

/-- The field labels of the torus of side `L`: a link and an index of the basis of the Lie algebra. -/
abbrev FLabT (L : ℕ+) (N : ℕ) : Type := Link (Torus L) × LieIdx N

/-- The gauge labels of the torus of side `L`: a point and an index of the basis of the Lie algebra. -/
abbrev GLabT (L : ℕ+) (N : ℕ) : Type := Pt (Torus L) × LieIdx N

variable {L : ℕ+} {TT : Type}

/-- `𝒩_U = (𝔨_U𝒟_U(0))⁻¹𝔨_U` on the torus of side `L` (B:29, B:309; as `gaugeNZ` on `ℤ⁴`), from the field labels to
the internal gauge labels, extended by `0` at the gauge labels of the coarse points. Under `IsGaugeCond` the sum
has finitely many nonzero terms: finitely many components of the target have their point in the cell, and every
component is the translate by a coarse vector of one of them (`GaugeTarget.IsRepOn`). -/
def gaugeNT (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (b : ℕ) (U : Field (Torus L) (SU N))
    (φ : GLabT L N) (i : FLabT L N) : ℝ :=
  if InCoarseT b φ.1 then 0 else ∑' τ : TT, if tg.comp τ then G.inv U φ τ * G.k U τ i else 0

/-- **`Π_𝔨 = I - 𝒟(0)(𝔨_*𝒟(0))⁻¹𝔨_*`** at `U_* = U` on the torus of side `L` (B:29; as `gaugeProjZ`). -/
def gaugeProjT (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (b : ℕ)
    (U : Field (Torus L) (SU N)) (i j : FLabT L N) : ℝ :=
  (if i = j then 1 else 0) -
    ∑ φ : GLabT L N, if InCoarseT b φ.1 then 0 else gaugeDKer U 0 i φ * gaugeNT tg G b U φ j

/-- `|det(𝔨_U𝒟_U(A))|²` on the torus of side `L` (B:25): the Gram determinant `det(MᵀM)` of the matrix `M` of
`𝔨_U𝒟_U(A)` from the internal gauge labels to the components of the target (as many as the internal gauge labels,
`GaugeTarget.IsRepOn`; for a square matrix `det(MᵀM) = det(M)²`, whatever the order of the labels). -/
def gaugeGramT (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (b : ℕ)
    (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)) : ℝ :=
  Matrix.det fun φ φ' : {φ : GLabT L N // ¬ InCoarseT b φ.1} =>
    ∑' τ : TT, if tg.comp τ then
      (∑ i : FLabT L N, G.k U τ i * gaugeDKer U A i φ.1) * (∑ i : FLabT L N, G.k U τ i * gaugeDKer U A i φ'.1)
    else 0

/-- **`-log|det(𝔨_*𝒟(A))|`** at `U_* = U` on the torus of side `L` (B:25, B:39): `-½ log det(MᵀM)`. Near `A = 0`
the determinant is positive (`𝔨_U𝒟_U(0)` is invertible, `IsGaugeCondOn`), which is where its derivatives at
`A = 0` are read. -/
def negLogDetT (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (b : ℕ)
    (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)) : ℝ :=
  -(Real.log (gaugeGramT tg G b U A) / 2)

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 W1 W2 : LocalAction N c Cj) (H : HaarChart N)
  {Lc Lf : ℕ+} (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N)) (tg : GaugeTarget (Torus Lf) N TT)
  (G : GaugeKernels (Torus Lf) N TT)

/-- **`𝒢^𝒯`** at `U_* = U` on the fine torus (B:29): the inverse in the tree gauge of the second derivative of
`A ↦ Φ(exp(A)U, V)`, i.e. the inverse `𝒞(V)` of the second derivative on the free links (`CfieldT`, the
paper's object at the critical point `U = U_*(V)` of a coarse field near the flat field, where l.criticalfield (i)
makes the second derivative positive), extended by zero to all field labels. -/
def treeInvT (i j : FLabT Lf N) : ℝ :=
  if h : ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1 then CfieldT K W0 V U ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- **The line `Π_𝔨𝒢^𝒯Π_𝔨*(i,j)`** at `U_* = U` on the fine torus (B:29, B:41), for the gauge condition with the
target `tg` and the kernels `G` on this torus. -/
def lineT (i j : FLabT Lf N) : ℝ :=
  ∑ k : FLabT Lf N, ∑ l : FLabT Lf N,
    gaugeProjT tg G K.b U i k * treeInvT K W0 V U k l * gaugeProjT tg G K.b U j l

/-- The functions of the vertices (B:39, B:41) at `U_* = U` and the coarse field `V`, in the coordinates
`A ↦ exp(A)U` of the fine torus: `Φ(exp(A)U, V)` (`torusPhi`), `W_{∞,1}` and `W_{∞,2}` at `exp(A)U`, `-log 𝔥(A)`
(the density of Haar measure in these coordinates is `Π_e J(A_e)` by the invariance of Haar measure; normalised by
`𝔥(0)`, `logUpsilonNeg`) and `-log|det(𝔨_*𝒟(A))|` (`negLogDetT`). -/
def vertexFnT (κ : VKind) (A : Field (Torus Lf) (Lie N)) : ℝ :=
  match κ with
  | .phi => torusPhi K W0 (expMul A U) V
  | .w1 => W1.onTorus (expMul A U)
  | .w2 => W2.onTorus (expMul A U)
  | .logh => ∑ e, logUpsilonNeg H (A e)
  | .logdet => negLogDetT tg G K.b U A

/-- **The vertex** of kind `κ` and order `d` at the field labels `is` (B:41): the derivative of order `d ≥ 0` at
`A = 0` of `vertexFnT κ` (M1 `dirDeriv`; the order `0` is the value). -/
def vertexT (κ : VKind) {d : ℕ} (is : Fin d → FLabT Lf N) : ℝ :=
  dirDeriv (vertexFnT K W0 W1 W2 H V U tg G κ) 0 (fun r => (is r).1) fun r => lieBasis N (is r).2

/-- **The contraction** of the vertices of `Γ` with one line `Π_𝔨𝒢^𝒯Π_𝔨*` for each line (B:41) on the fine torus:
the sum over the labels `ℓ` of the slots of the product of the vertices at the labels of their slots and of the
lines, each once at its smaller slot. -/
def contractionT {n m : ℕ} (Γ : VacGraph n m) : ℝ :=
  ∑ ℓ : Fin m → FLabT Lf N, (∏ v : Fin n, vertexT K W0 W1 W2 H V U tg G (Γ.kind v) fun r => ℓ (Γ.slots v r)) *
    ∏ s : Fin m, if s < Γ.pair s then lineT K W0 V U tg G (ℓ s) (ℓ (Γ.pair s)) else 1

/-- **The value** of a vacuum graph with `n` vertices (B:41): `(-1)^{n+1}` times the contraction divided by the order
of the symmetry group. -/
def graphValueT {n m : ℕ} (Γ : VacGraph n m) : ℝ :=
  (-1 : ℝ) ^ (n + 1) / Γ.symOrder * contractionT K W0 W1 W2 H V U tg G Γ

/-- **The sum of the values of the connected vacuum graphs of order `β^{1-h}`** (B:43) at `U_* = U`, `V` on the fine
torus, for `W0 = W_{∞,0}` (in `Φ`), `W1 = W_{∞,1}`, `W2 = W_{∞,2}`, the Haar chart `H` and the gauge condition with the
target `tg` and the kernels `G` on this torus; one term per isomorphism class (`classCard`). Only for `h ≥ 2` (the
guard; B:43: "for `h ≥ 2`"): the order gives `m = 2(#Φ - #W₂) + 2(h - 1)` slots, and a connected graph with lines
has `m ≥ 3#Φ + (n - #Φ)`, so `n ≤ 2(h - 1)` and `m ≤ 6(h - 1)`; without lines `n = 1 ≤ 2(h - 1)`. At `h = 1` the
range `n = m = 0` would omit the valid isolated vertices of order `β⁰` (`W_{∞,1}` with `d = 0`). For
`h = 2` the range of `frakF2`. -/
def graphSumT (h : ℕ) (_ : 2 ≤ h) : ℝ :=
  ∑ nm ∈ Finset.range (2 * (h - 1) + 1) ×ˢ Finset.range (6 * (h - 1) + 1), ∑ Γ : VacGraph nm.1 nm.2,
    if Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = 2 * (1 - (h : ℤ)) then
      graphValueT K W0 W1 W2 H V U tg G Γ / Γ.classCard
    else 0

end Torus

end YMFlow
