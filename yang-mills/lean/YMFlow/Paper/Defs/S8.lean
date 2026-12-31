module

public import YMFlow.Paper.Defs.Formal
public import YMFlow.Paper.Defs.S8Heat
public import YMFlow.M1.Defs.Gauge

/-!
# Further objects of Section 8

The paper, sections/08-formal.tex.

* `A^φ` (08:27-30) and gauge invariance up to order `n` ((e.invariant), 08:32-38).
* On a torus: the field `U^𝒯` and the gauge transformation which produces it (08:112-114), the region
  `𝒱_ε` and the integral `I_ε(V)` (08:114-118), and the regions of l.laplace (ii) (08:131-133).
* The heat recursion (module `S8Heat`) on `ℤ⁴` and on a torus: the seeds `Y_{j,d}`
  built from a construction (the functions `Q_e`), the exponential chart of Haar measure (`υ`) and input
  forms `G_{h,l}` (l.graphs, 08:168-171), and the outputs `G'_{h,l}` and `P_j` which l.graphs defines by
  graph sums (08:176, "On~$\Z^4$ we \emph{define} $P_j$ and~$G'_{h,l}$ by the same sum of graph sums";
  the recursion replaces the graph sums). On the torus the forms `G^Λ` are the periodic
  forms of 08:69-75, with their domain `Form.PerTDomain` and the domain `HeatTorusDomain` of the recursion
  on a torus.

The paper's torus objects for given local actions (`Φ`, `Y^s`, `Y_j`, `P_j` by cumulants) are those of
`YMFlow.Paper.Defs.Formal`; that the recursion on a torus gives the same `P_j` as the cumulants
(`PT K H q Kq G Lc Lf j = torusPj K W H Lf j` for `Lf = b Lc`, typable since the torus objects
of `Formal` take the fine side as a parameter) is a statement.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Gauge transformations of small fields and gauge invariance up to order `n` -/

/-- `A^φ` (08:27-30): `exp((A^φ)_{(x,i)}) = exp(φ(x)) exp(A_{(x,i)}) exp(-φ(x+e_i))`, with the logarithm of
M1 (`logSU`, the principal logarithm by its series). It is the paper's small field when the product is
in the domain of the series (M1 `LogRadius`), in particular for `A`, `φ` small; (e.invariant) uses it
only through its Taylor coefficients at `A = φ = 0`. -/
def gaugeLie (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) : Field ℤ (Lie N) := fun e =>
  logSU (expSU (φ e.1) * expSU (A e) * (expSU (φ e.tgt))⁻¹)

/-- A finite set of links outside which `A` and `A^φ` vanish, for finitely supported `A` and `φ`: the
support of `A` and the links with an endpoint in the support of `φ`. -/
def gaugeSupp (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) : Finset (Link ℤ) :=
  A.support ∪ φ.support.biUnion fun x => Finset.univ.biUnion fun i : Dir => {(x, i), (x - unit i, i)}

/-- The value `F(A,…,A) = Σ_{e_1,…,e_l ∈ S} F(e_1,…,e_l)[A_{e_1},…,A_{e_l}]` of a form at a field which
vanishes outside the finite set `S` (then it is M1 `Form.evalFin`). -/
def Form.evalOn {l : ℕ} (F : Form N l) (S : Finset (Link ℤ)) (A : Field ℤ (Lie N)) : ℝ :=
  ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), F es (fun i => A (es i))

/-- **Gauge invariance up to order `n`** ((e.invariant), 08:32-38) of the forms `F_1,…,F_n` (`F l` of
degree `l`): `n ≥ 1`, the forms `F_1, …, F_n` are symmetric (08:32, "symmetric forms": an
antisymmetric form is invisible on the diagonal), and for all finitely supported `A` and `φ` the power
series `Σ_{l=1}^n (1/l!)(F_l(A^φ,…,A^φ) - F_l(A,…,A))` in `(A,φ)` has no terms of degree at most `n`. The
terms of degree `u` are the coefficient of `z^u` after `A, φ` are replaced by `zA, zφ` (`taylorCoeff` at
`z = 0`; `[z^u] Σ_ℓ (F_ℓ[((zB)^{zφ})^ℓ] - F_ℓ[(zB)^ℓ])/ℓ! = 0` for `0 ≤ u ≤ n`). -/
def GaugeInvUpTo (n : ℕ) (F : (l : ℕ) → Form N l) : Prop :=
  1 ≤ n ∧ (∀ l, 1 ≤ l → l ≤ n → (F l).IsSymm) ∧
  ∀ (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (u : ℕ), u ≤ n →
    taylorCoeff u (fun z : ℝ => ∑ l ∈ Finset.Icc 1 n, (l.factorial : ℝ)⁻¹ *
      ((F l).evalOn (gaugeSupp A φ) (gaugeLie (z • ⇑A) (z • ⇑φ)) -
        (F l).evalOn (gaugeSupp A φ) (z • ⇑A))) = 0

/-! ## The region of integration on a torus -/

/-- The gauge transformation `x ↦ U(π_x)`, the product of `U` along the path `π_x` of the tree from the
coarse point `by` of the cell of `x` to `x` (M1 `pathProd`, `cellBase`, `cellOff`; the paths of M1
`inTree`). It is one at the points of the coarse torus. -/
def treeGaugeT (K : Construction N ε) {Lc : ℕ+} (U : Field (Torus (K.fineSide Lc)) (SU N)) :
    Gauge (Torus (K.fineSide Lc)) N := fun x =>
  pathProd U (coarsePt (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) (cellBase K.b x)) (cellOff K.b x)

/-- `U^𝒯` (08:112-113, "For every fine field~$U$ there is exactly one gauge transformation which is one at
the points of the coarse torus and transforms $U$ into a field, denoted by~$U^{\mathcal T}$, which is one
on~$\mathcal T$"): the transform of `U` by `treeGaugeT`. That it is one on `𝒯`, and the uniqueness, are
statements. -/
def treeFix (K : Construction N ε) {Lc : ℕ+} (U : Field (Torus (K.fineSide Lc)) (SU N)) :
    Field (Torus (K.fineSide Lc)) (SU N) :=
  gaugeAct (treeGaugeT K U) U

/-- `𝒱_ε` (08:114): the fine fields `U` with `|(U^𝒯)_e| ≤ ε` for every link `e` (Core `absSU`). The paper
uses it for `0 < ε ≤ δ₀/4`; statements assert this range. -/
def regionV (K : Construction N ε) (Lc : ℕ+) (ε' : ℝ) : Set (Field (Torus (K.fineSide Lc)) (SU N)) :=
  {U | ∀ e, absSU (treeFix K U e) ≤ ε'}

/-- A gauge transformation of the fine torus which is one at the points `by` of the coarse torus. -/
def IsCoarseOneGauge (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus (K.fineSide Lc)) N) : Prop :=
  ∀ y : Pt (Torus Lc), g (coarsePt (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) y) = 1

/-- **A region of l.laplace (ii)** (08:131): radii `0 < ε' ≤ ε₁ ≤ δ₀/4` (08:114, "For $0<\eps\le\delta_0/4$";
negative radii made the empty set a region), and a measurable set `𝒱` of fine fields with
`𝒱_{ε'} ⊂ 𝒱 ⊂ 𝒱_{ε₁}`, invariant under the gauge transformations which are one on the coarse torus. The lemma
takes `ε₁ ≤ ε₀`, the number of l.laplace, which its statement asserts. -/
def IsLaplaceRegion (K : Construction N ε) {Lc : ℕ+} (ε₁ ε' : ℝ)
    (𝒱 : Set (Field (Torus (K.fineSide Lc)) (SU N))) : Prop :=
  0 < ε' ∧ ε' ≤ ε₁ ∧ ε₁ ≤ K.δ₀ / 4 ∧
  MeasurableSet 𝒱 ∧ regionV K Lc ε' ⊆ 𝒱 ∧ 𝒱 ⊆ regionV K Lc ε₁ ∧
    ∀ g, IsCoarseOneGauge K g → ∀ U, U ∈ 𝒱 ↔ gaugeAct g U ∈ 𝒱

/-- The integral of (e.laplace) over a set `𝒱` of fine fields with respect to the Haar measure of all fine
links (08:115-118): `∫_𝒱 exp(-βΦ(U,V) - Σ_{h=1}^q β^{1-h} W_h(U)) Π_e dU_e`, with `Φ` of
(`torusPhi`, 08:63-67) and the torus sums of the local actions (Core `LocalTerms.onTorus`). It is the
paper's integral for `β > 0` and a measurable `𝒱 ⊂ 𝒱_ε` with `ε ≤ δ₀/4` (`IsLaplaceRegion`): there every
plaquette is at most `δ₀`, `Q_e` is the smooth function of part (iii) of Axiom a.average and the integrand
is continuous and bounded on `𝒱` (`q` is smooth only near small plaquettes, so the
integrand need not be continuous on all fields). -/
def laplaceOn (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (β : ℝ) {Lc : ℕ+}
    (𝒱 : Set (Field (Torus (K.fineSide Lc)) (SU N))) (V : Field (Torus Lc) (SU N)) : ℝ :=
  ∫ U in 𝒱, Real.exp (-(β * torusPhi K (W 0) U V) -
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), β ^ ((1 : ℝ) - h) * (W h).onTorus U)
    ∂(haarField (K.fineSide Lc))

/-- `I_ε(V)` (08:115-118): `laplaceOn` over `𝒱_ε`. -/
def Ieps (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (β ε' : ℝ) {Lc : ℕ+}
    (V : Field (Torus Lc) (SU N)) : ℝ :=
  laplaceOn K W β (regionV K Lc ε') V

/-! ## The heat recursion on `ℤ⁴` -/

/-- The fine links of `ℤ⁴` outside the tree `𝒯` (M1 `inTree`): the fine slots of the recursion. -/
abbrev FineZ (b : ℕ) : Type := {e : Link ℤ // ¬ inTree b e}

/-- The fine field of a mixed field, zero on `𝒯` ("fine fields which vanish on~$\mathcal T$", 08:170). -/
def fineFieldZ (b : ℕ) (X : FineZ b ⊕ Link ℤ → Lie N) : Field ℤ (Lie N) := fun e =>
  if h : inTree b e then 0 else X (Sum.inl ⟨e, h⟩)

/-- `g_f(A,B) = ρ(exp(B_f) Q_f(exp A)⁻¹)` on `ℤ⁴` for the coarse link `f = (y,i)`: `Q_f` is the translate
by `by` of the function `q_i` of part (iii) of Axiom a.average (Core `Construction.q`, 08:63-67). -/
def gZ (K : Construction N ε) (f : Link ℤ) (X : FineZ K.b ⊕ Link ℤ → Lie N) : ℝ :=
  rho (expSU (X (Sum.inr f)) * (K.q f.2 (translate (coarseZ K.b f.1) (expField (fineFieldZ K.b X))))⁻¹)

/-- `-log υ` with `υ = J/J(0)` the density of Haar measure in exponential coordinates normalised by
`υ(0) = 1` (08:81; M1 `HaarChart`, as in M1 `Ys` and `torusYs`). It is the paper's function on the
ball of the chart. -/
def logUpsilonNeg (H : HaarChart N) (X : Lie N) : ℝ := -Real.log (H.J X / H.J 0)

/-- The coordinate kernel of a form on the fine slots: `(x,α) ↦ G(x)[u_{α_1},…,u_{α_l}]`. -/
def Form.fineCoordZ (b : ℕ) {l : ℕ} (G : Form N l) : (Fin l → FineZ b × LieIdx N) → ℝ := fun s =>
  G (fun i => (s i).1.1) (fun i => lieBasis N (s i).2)

/-- The seeds `Y_{j,d}` on `ℤ⁴` (`heatSeed`) for the construction `K`, the chart `H` and
the input forms `G h l = G_{h,l}`, `0 ≤ h ≤ q`. They satisfy the degree and parity bound `HeatSeedDeg` of
the interface of `heatOut`. -/
def seedZ (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l) :
    ℕ → (d : ℕ) → MKern (FineZ K.b) (Link ℤ) N d :=
  heatSeed q (gZ K) (logUpsilonNeg H) (fun h l => (G h l).fineCoordZ K.b)

/-- `Γ = Γ[K]` on the fine slots (M1 `Kern.gamma`, l.fluctuation, for the quadratic form `Kq = K`). -/
def gammaZ (K : Construction N ε) (Kq : Kern) : FineZ K.b → FineZ K.b → ℝ := fun x y =>
  Kq.gamma K.params x.1 y.1

/-- `J = J[K]` from coarse to fine slots (M1 `Kern.jmap`). -/
def jZ (K : Construction N ε) (Kq : Kern) : FineZ K.b → Link ℤ → ℝ := fun x f => Kq.jmap K.params x.1 f

/-- The form on `ℤ⁴` (M1 `Form`) with the coordinates of a coarse kernel:
`F(e)[X_1,…,X_l] = Σ_α F(e,α) Π_i ⟨u_{α_i}, X_i⟩`. -/
def CKern.toForm {l : ℕ} (F : CKern (Link ℤ) N l) : Form N l := fun es =>
  ∑ α : Fin l → LieIdx N, F (fun i => (es i, α i)) •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin l) ℝ).compContinuousLinearMap
      (fun i => innerSL ℝ (lieBasis N (α i)))

/-- The kernels `U_{j,k,d}` of the heat recursion (1) on `ℤ⁴` for the quadratic form `Kq`
(`K` of l.graphs, 08:168) and the inputs `G_{h,l}`. -/
def heatUZ (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l) :
    ℕ → ℕ → (d : ℕ) → MKern (FineZ K.b) (Link ℤ) N d :=
  heatU (gammaZ K Kq) (seedZ K H q G)

/-- The coordinate kernel `K'(f,f')δ_{αα'}` of the form `G'_{0,2} = K'` (08:107) in degree `l` (zero unless
`l = 2`), for a kernel `Kp` on the coarse links acting in the same way on each component. -/
def primeCoord {Co : Type} (Kp : Co → Co → ℝ) (l : ℕ) : CKern Co N l := fun s =>
  if hl : l = 2 then
    Kp (s ⟨0, by omega⟩).1 (s ⟨1, by omega⟩).1 * (if (s ⟨0, by omega⟩).2 = (s ⟨1, by omega⟩).2 then 1 else 0)
  else 0

/-- **`G'_{h,l}` on `ℤ⁴`** (l.graphs, 08:176; (e.output) 08:104-109), as a form on `ℤ⁴`: for
`l ≥ 1` of weight `l + 2h - 2 ≥ 1` it is `heatOut` of this weight and degree `l` (the paper's `G'_{h,l}`
under `HeatConvZ`); the conventions of 08:107 are included: `G'_{0,2} = K'` (M1
`Kern.prime` of `Kq`) and `G'_{0,1} = 0`; `l = 0` gives `0`. -/
def GprimeZ (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l)
    (h l : ℕ) : Form N l :=
  CKern.toForm (if l = 0 then 0 else if h = 0 ∧ l ≤ 2 then primeCoord (Kq.prime K.params) l
    else heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) (l + 2 * h - 2) l)

/-- **`P_j` on `ℤ⁴`** (l.graphs, 08:176) at finitely supported coarse fields: for `j ≥ 1`,
`P_j(B) = Σ_{d+2h=j+2, d≥1} G'_{h,d}(B,…,B)/d!` (the paper's object under `HeatConvZ`); for `j = 0` the
quadratic term `P_0(B) = ½⟨B,K'B⟩` (03:68), as `torusPj` on the torus. -/
def PZ (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l)
    (j : ℕ) (B : Link ℤ →₀ Lie N) : ℝ :=
  if j = 0 then (1 / 2) * ∑ f ∈ B.support, ∑ f' ∈ B.support, Kq.prime K.params f f' * inner ℝ (B f) (B f')
  else heatP (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) j B

/-- Absolute convergence of the recursion on `ℤ⁴` up to the weight `n` (`HeatConv`) and of the sums in its
seeds (`HeatSeedConv`). With the degree and parity bound of the seeds (`HeatSeedDeg`,
which `seedZ` satisfies by construction) this is the domain of `GprimeZ`, `PZ` and `PjDerivZ` up to the
weight `n`. -/
def HeatConvZ (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l)
    (n : ℕ) : Prop :=
  HeatConv (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) n ∧ HeatSeedConv (gZ K) (logUpsilonNeg H) n

/-- The kernel `Sym F` of a coarse kernel (the average over the permutations of the slots). -/
def CKern.symC {Co : Type} {d : ℕ} (F : CKern Co N d) : CKern Co N d := fun s =>
  (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), F (s ∘ σ)

/-- The slots of a derivative of order `l` of a polynomial of degree `d` at a field `B`: the first `l` slots
are the links `e_i` with the directions `X_i`, the others the links `c_r` with the values `B_{c_r}`. -/
def derivSlots {Co : Type} {d l : ℕ} (B : Co → Lie N) (es : Fin l → Co) (Xs : Fin l → Lie N)
    (cs : Fin (d - l) → Co) (i : Fin d) : Co × Lie N :=
  if hi : (i : ℕ) < l then (es ⟨i, hi⟩, Xs ⟨i, hi⟩) else (cs ⟨i - l, by omega⟩, B (cs ⟨i - l, by omega⟩))

/-- The summand of `CKern.polyDeriv` at the links `c` of the slots which keep the field. -/
def polyDerivTerm {Co : Type} {d : ℕ} (F : CKern Co N d) (B : Co → Lie N) {l : ℕ} (es : Fin l → Co)
    (Xs : Fin l → Lie N) (cs : Fin (d - l) → Co) : ℝ :=
  ∑ α : Fin d → LieIdx N, F.symC (fun i => ((derivSlots B es Xs cs i).1, α i)) *
    ∏ i, inner ℝ (lieBasis N (α i)) (derivSlots B es Xs cs i).2

/-- **The derivative of order `l ≥ 1` of `B ↦ F[B^d]/d!`** at a field `B` of `ℤ⁴` (not only of finite support),
in the directions `X_i` at the links `e_i`: `((d-l)!)⁻¹ Σ_c (Sym F)(e, c)[X, B_c]` for `l ≤ d`, and `0` for
`l > d`; with the kernel `F` without factorial (`CKern.evalFin`). This is how a polynomial of `ℤ⁴` is used at
bounded or polynomially growing fields (04:16, 04:185, "only the derivatives of order at least one are
used"). A `tsum` over the links `c`; it converges absolutely for kernels of finite norm
and fields of polynomial growth (`PolyDerivSummable`), and only then is this the paper's derivative. -/
def CKern.polyDeriv {Co : Type} {d : ℕ} (F : CKern Co N d) (B : Co → Lie N) {l : ℕ} (es : Fin l → Co)
    (Xs : Fin l → Lie N) : ℝ :=
  if l ≤ d then ((d - l).factorial : ℝ)⁻¹ * ∑' cs : Fin (d - l) → Co, polyDerivTerm F B es Xs cs else 0

/-- The sum of `CKern.polyDeriv` converges absolutely. -/
def CKern.PolyDerivSummable {Co : Type} {d : ℕ} (F : CKern Co N d) (B : Co → Lie N) {l : ℕ}
    (es : Fin l → Co) (Xs : Fin l → Lie N) : Prop :=
  Summable fun cs : Fin (d - l) → Co => |polyDerivTerm F B es Xs cs|

/-- **The derivatives of order `l ≥ 1` of `P_j` on `ℤ⁴`**, `j ≥ 1`, at a field `B` of `ℤ⁴` (
"anchored `P_Z` derivatives at bounded or polynomial-growth fields"): the sum over the degrees
`1 ≤ d ≤ j + 2`, `d ≡ j mod 2`, of the derivatives (`CKern.polyDeriv`) of `G'_{h,d}[B^d]/d!` (`heatOut`). At
finitely supported fields it is the derivative of `PZ` (a statement); `P_0` is handled by `quadDeriv`. -/
def PjDerivZ (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l)
    (j : ℕ) (B : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0),
    (heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) j d).polyDeriv B es Xs

/-! ## The heat recursion on a torus -/

/-- The fine field on a fine torus of side `Lf` of a mixed field, zero on `𝒯`. -/
def fineFieldT (b : ℕ) {Lc Lf : ℕ+} (X : FreeT b Lf ⊕ Link (Torus Lc) → Lie N) : Field (Torus Lf) (Lie N) :=
  fun e => if h : inTreeT b e then 0 else X (Sum.inl ⟨e, h⟩)

/-- `g_f(A,B) = ρ(exp(B_f) Q_f(exp A)⁻¹)` on a torus (08:63-67), with `Q_f` given by
`Construction.qLocal` (the translate by `b f` of the periodic extension; an earlier definition wrote the
same formula out, before `qLocal` took the fine side as a parameter). It is the paper's function when
`Lf = b Lc`, which statements assert. -/
def gT (K : Construction N ε) {Lc Lf : ℕ+} (f : Link (Torus Lc)) (X : FreeT K.b Lf ⊕ Link (Torus Lc) → Lie N) :
    ℝ :=
  rho (expSU (X (Sum.inr f)) * (K.qLocal (expField (fineFieldT K.b X)) f)⁻¹)

/-- The periodic form `F^Λ` (08:69-75): `F^Λ(e_1,…,e_l) = Σ_{e_2',…,e_l'} F(e_1',e_2',…,e_l')`, `e_1'` the
lift of `e_1` (Core `liftPt`) and the sum over all links of `ℤ⁴` above `e_2,…,e_l` (the lifts translated by
`L ℤ⁴`). A `tsum`; it converges absolutely for forms of finite norm (08:69), and only then is this the
paper's `F^Λ`. -/
def Form.perT (L : ℕ+) {l : ℕ} (F : Form N l) :
    (Fin l → Link (Torus L)) → ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ := fun es =>
  ∑' w : Fin l → Pt ℤ, if ∀ i : Fin l, (i : ℕ) = 0 → w i = 0 then
    F (fun i => (liftPt (es i).1 + ((L : ℕ) : ℤ) • w i, (es i).2)) else 0

/-- **The domain of the periodisation** `F^Λ = Form.perT L F` (08:69-75, "Let $F$ be a form on~$\Z^4$ which
is invariant under the translations by~$b\Z^4$ and has a finite norm … By the invariance of~$F$, it does not
matter which link above~$e_1$ is chosen, or which of the $l$ links is fixed"): `F` is
invariant under the translations by the period lattice `Lℤ⁴` (the paper's forms are invariant under `bℤ⁴`,
which contains `Lℤ⁴` when `b ∣ L`), and the sum over the lifts converges absolutely in norm at every tuple of
links of the torus (a consequence of a finite norm, 08:69). Only then is `Form.perT L F` the paper's `F^Λ`. -/
def Form.PerTDomain (L : ℕ+) {l : ℕ} (F : Form N l) : Prop :=
  (∀ (w : Pt ℤ) (es : Fin l → Link ℤ), F (fun i => ((es i).1 + ((L : ℕ) : ℤ) • w, (es i).2)) = F es) ∧
  ∀ es : Fin l → Link (Torus L), Summable fun w : Fin l → Pt ℤ =>
    ‖if ∀ i : Fin l, (i : ℕ) = 0 → w i = 0 then
      F (fun i => (liftPt (es i).1 + ((L : ℕ) : ℤ) • w i, (es i).2)) else 0‖

/-- **The domain of the heat recursion on a torus** (`seedT`, `GprimeT`, `PT`; 08:63, 08:69-75, l.graphs (iv);
periodisation): the fine side is `L_f = b L_c` (08:63, "a torus whose side~$L$ is a multiple of~$b$"), and
the input forms `G_{h,l}` that enter the output weights `j ≤ n` (`h ≤ q`, `2 ≤ l`, `1 ≤ l + 2h - 2 ≤ n`; the
seed of weight `j = l + 2h - 2` reads `G_{h,l}`, and `P_j`, `G'_{h',d}` with `j = d + 2h' - 2` are the outputs
that need it) are in the domain of the periodisation (`Form.PerTDomain`). The form `G_{0,2}` is not required
to be periodic: its weight is `0`, unused (the quadratic part comes from `Kq`). The seeds satisfy the degree and parity bound `HeatSeedDeg` by construction, and
on the torus the sums of the recursion are finite (`HeatConv` holds trivially), so under this domain
`GprimeT` and `PT` are the paper's objects. -/
def HeatTorusDomain (K : Construction N ε) (q n : ℕ) (G : ℕ → (l : ℕ) → Form N l) (Lc Lf : ℕ+) : Prop :=
  (Lf : ℕ) = K.b * Lc ∧
    ∀ h ≤ q, ∀ l, 2 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n → Form.PerTDomain Lf (G h l)

/-- The seeds `Y_{j,d}` on a fine torus of side `Lf = b Lc` (08:79-93 with the forms `G^Λ`, l.graphs
(iv)); the paper's under `HeatTorusDomain`. -/
def seedT (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l) (Lc Lf : ℕ+) :
    ℕ → (d : ℕ) → MKern (FreeT K.b Lf) (Link (Torus Lc)) N d :=
  heatSeed q (gT K) (logUpsilonNeg H) (fun h l s =>
    Form.perT Lf (G h l) (fun i => (s i).1.1) (fun i => lieBasis N (s i).2))

/-- `Γ^Λ` on the free fine links of the torus (M1 `gammaT`). -/
def gammaTor (K : Construction N ε) (Kq : Kern) (Lc Lf : ℕ+) : FreeT K.b Lf → FreeT K.b Lf → ℝ :=
  fun x y => gammaT K.params Lc Lf Kq x.1 y.1

/-- `J^Λ` from coarse to free fine links of the torus (M1 `jmapT`). -/
def jTor (K : Construction N ε) (Kq : Kern) (Lc Lf : ℕ+) : FreeT K.b Lf → Link (Torus Lc) → ℝ :=
  fun x f => jmapT K.params Lc Lf Kq x.1 f

/-- **`G'_{h,l}` on a torus** (l.graphs (iv), 08:193-195), as a coordinate kernel on the coarse torus: for
weight `l + 2h - 2 ≥ 1`, `heatOut` of this weight with `Γ^Λ`, `J^Λ` and `G^Λ` (all sums of the recursion are
finite); the conventions of 08:107 are included: `G'_{0,2} = (K')^Λ` (M1 `primeT`),
`G'_{0,1} = 0`, and `0` for `l = 0`. The paper's object under `HeatTorusDomain`. -/
def GprimeT (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l)
    (Lc Lf : ℕ+) (h l : ℕ) : CKern (Link (Torus Lc)) N l :=
  if l = 0 then 0 else if h = 0 ∧ l ≤ 2 then primeCoord (primeT K.params Lc Lf Kq) l
  else heatOut (gammaTor K Kq Lc Lf) (jTor K Kq Lc Lf) (seedT K H q G Lc Lf) (l + 2 * h - 2) l

/-- `P_j` on a torus by the recursion (l.graphs (iv)) for `j ≥ 1`, and `P_0(B) = ½⟨B,(K')^ΛB⟩` (03:68); the
paper's under `HeatTorusDomain`. -/
def PT (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l)
    (Lc Lf : ℕ+) (j : ℕ) (B : Link (Torus Lc) →₀ Lie N) : ℝ :=
  if j = 0 then (1 / 2) * ∑ f, ∑ f', primeT K.params Lc Lf Kq f f' * inner ℝ (B f) (B f')
  else heatP (gammaTor K Kq Lc Lf) (jTor K Kq Lc Lf) (seedT K H q G Lc Lf) j B

/-- The coordinate kernel of a form on `ℤ⁴` (coarse slots). -/
def Form.coordZ {l : ℕ} (F : Form N l) : CKern (Link ℤ) N l := fun s =>
  F (fun i => (s i).1) (fun i => lieBasis N (s i).2)

end YMFlow
