module

public import YMFlow.Paper.Defs.AppBLat

/-!
# The two-loop functional (Appendix B, s.functional, s.slope)

The paper, sections/B-twoloop.tex:264-349 and 826-834. Defined here:
* the coefficient of `tⁿ` of a product of power series (`coefProd`);
* a space of fields for the functional (`LoopGauge`, `LoopPhi`, `LoopSpace`: the vertices, the positions and
  the labels of one cell, B:267-300) and on it the objects below, the functional with a weight `ψ` in its
  second line, and `⟨𝔭,𝒢𝔭⟩` per cell (e.graphs); two instances: one lattice (`oneLattice`, `ℤ⁴` at `U^{(t)}`,
  module `AppBLat`), with the paper's names below, and the fine lattice at the fixed coarse field
  (`fineLattice`, B:306-313) with the pair of (e.graphs) (`IsGraphsPair`) and the right side of (e.graphs)
  (`graphsRHS`), and the joint space of B:390-553 (`jointSpace`, `JointData`, `calV`);
* the tadpole `𝔭` (e.tadpole), the two-loop functional `ℱ_R(𝒢,𝒩)` (e.functional), its second line with a
  weight `ψ` in place of `χ_R` (`ℱ^ψ`, B:828) and the sum `∂ℱ^ψ[δ𝒢,δ𝒩]` of the terms with one line varied
  (B:828), the two-loop energy `ℰ_R` (e.energy);
* the kernels `Σ` and `𝒴` (e.cut), the variation (e.var), `𝔯_f` and `𝔟(ℳ)` (l.ward), the gauge variation
  (e.gen);
* the lattice polynomial generator `ℳ̇` (B:774 in transport frames) and the commutators `𝒢^χ`, `𝒩^χ`
  (B:829).
"In each term the label of one slot runs over one cell and the others over the whole lattice" (B:300): on
one lattice a cell is the point `0` with the four links which start there, on the fine lattice a coarse cell;
the slot in the cell is the first slot of the first vertex of each term. Every sum is a `tsum`; the paper
proves that they converge absolutely at each order in `t` for pairs and the cutoff (B:302) and for the
variations it uses; a statement reading `ℱ^ψ` with another weight asserts that `ψ` is bounded and the sums
converge absolutely (B:825).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow

variable {N : ℕ}

/-! ## Labels, entries, products of power series -/

/-- The gauge labels: a point and a colour index. -/
abbrev GLab (N : ℕ) : Type := Pt ℤ × LieIdx N

/-- The field label of the link `(0,i)` of the cell at the origin, with a colour index. -/
def cellF (a : Dir × LieIdx N) : FLab N := ((0, a.1), a.2)

/-- The entry of a kernel on fields at two field labels, as a power series (coefficients of `t⁰,t¹,t²`). -/
def TKer.entFF (F : TKer N (Link ℤ) (Link ℤ)) (i j : FLab N) : Fin 3 → ℝ := fun n => F n i.1 j.1 i.2 j.2

/-- The entry of a kernel from fields to gauge parameters. -/
def TKer.entGF (F : TKer N (Pt ℤ) (Link ℤ)) (φ : GLab N) (j : FLab N) : Fin 3 → ℝ :=
  fun n => F n φ.1 j.1 φ.2 j.2

/-- The entry of a kernel from gauge parameters to fields. -/
def TKer.entFG (F : TKer N (Link ℤ) (Pt ℤ)) (j : FLab N) (φ : GLab N) : Fin 3 → ℝ :=
  fun n => F n j.1 φ.1 j.2 φ.2

/-- `[tⁿ]` of the product of `m` power series given by their coefficients of `t⁰, t¹, t²`. -/
def coefProd {m : ℕ} (f : Fin m → Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ∑ c : Fin m → Fin 3, if ∑ k, (c k : ℕ) = n then ∏ k, f k (c k) else 0

/-! ## The two-loop functional on a space of fields -/

/-- **The gauge part of a space of fields** for the two-loop functional (B:267-302): field labels `F` and gauge
labels `Gp`; `dV l is k φ` is `[tⁿ]` of the entry `(k,φ)` of `𝒟_{i_1⋯i_l}`, the derivative of order `l` at
`A = 0` of the action `𝒟(A)` of the gauge parameters (B:275), as a power series in `t` (coefficients of
`t⁰,t¹,t²`); `pos` the position of a field label (the midpoint of its link, B:294); `cell` and `gcell`
enumerate the field labels and the gauge labels of one cell (B:300, "the label of one slot runs over one
cell"; the traces per cell). On one lattice the cell is the point `0` with its four links; on the fine
lattice at a fixed coarse field it is a coarse cell (B:313, "the traces are per coarse cell").
-/
structure LoopGauge (F Gp C CG : Type) where
  /-- `[tⁿ]` of the entry `(k,φ)` of `𝒟_{i_1⋯i_l}`. -/
  dV : (l : ℕ) → (Fin l → F) → F → Gp → Fin 3 → ℝ
  /-- The position of a field label. -/
  pos : F → Dir → ℝ
  /-- The field labels of the cell. -/
  cell : C → F
  /-- The gauge labels of the cell. -/
  gcell : CG → Gp

/-- The gauge part with the derivatives of the classical action `Φ` at the stationary point (B:269, B:273):
`phiV l is` is `[tⁿ]` of the derivative of order `l ≥ 1` at the field labels `is` (positive orders only, `NeZero l`;
M3C finding 6). -/
structure LoopPhi (F Gp C CG : Type) extends LoopGauge F Gp C CG where
  /-- `[tⁿ]` of the derivative of order `l ≥ 1` of `Φ`. -/
  phiV : (l : ℕ) → [NeZero l] → (Fin l → F) → Fin 3 → ℝ

/-- **A space of fields for the two-loop functional** (B:267-269): `LoopPhi` with the derivatives of the
one-loop density `𝒲 = W_{∞,1} - log 𝔥`. -/
structure LoopSpace (F Gp C CG : Type) extends LoopPhi F Gp C CG where
  /-- `[tⁿ]` of the derivative of order `l ≥ 1` of `𝒲`. -/
  wV : (l : ℕ) → [NeZero l] → (Fin l → F) → Fin 3 → ℝ

section Generic

variable {F Gp C CG : Type}

/-- The ghost graph of the second line of (e.functional) with the weight `ψ` and the lines `N₁, N₂, G`
(B:296-302, B:828): `Σ_{ij} ψ(m_i - m_j) Tr(N₁𝒟_iN₂𝒟_j) G_{ij}`, the centres being the positions of `i` and
`j`, the slot `i` in the cell; coefficient of `tⁿ`. -/
def LoopGauge.ghostSummand (S : LoopGauge F Gp C CG) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : Fin 3 → Gp → F → ℝ)
    (G : Fin 3 → F → F → ℝ) (n : Fin 3) (p : C × F × Gp × F × Gp × F) : ℝ :=
  let i := S.cell p.1
  let j := p.2.1
  let φ := p.2.2.1
  let k := p.2.2.2.1
  let φ' := p.2.2.2.2.1
  let l := p.2.2.2.2.2
  ψ (S.pos i - S.pos j) *
    coefProd ![fun m => N₁ m φ k, S.dV 1 ![i] k φ', fun m => N₂ m φ' l, S.dV 1 ![j] l φ,
      fun m => G m i j] n

/-- The ghost graph (B:296-302, B:828): the `tsum` of `ghostSummand`. -/
def LoopGauge.ghostGraph (S : LoopGauge F Gp C CG) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : Fin 3 → Gp → F → ℝ)
    (G : Fin 3 → F → F → ℝ) (n : Fin 3) : ℝ :=
  ∑' p : C × F × Gp × F × Gp × F, S.ghostSummand ψ N₁ N₂ G n p

/-- The cubic graph of the second line of (e.functional) with the weight `ψ` and the lines `G₁, G₂, G₃`
(B:296-302, B:828): `Σ ψ(y - y')Φ'''_{ijk}Φ'''_{i'j'k'}G₁_{ii'}G₂_{jj'}G₃_{kk'}`, `y`, `y'` the centres of
the two vertices (the means of the positions of their slots, B:294), the slot `i` in the cell; coefficient
of `tⁿ`. -/
def LoopPhi.cubicSummand (S : LoopPhi F Gp C CG) (ψ : (Dir → ℝ) → ℝ) (G₁ G₂ G₃ : Fin 3 → F → F → ℝ)
    (n : Fin 3) (p : C × (Fin 5 → F)) : ℝ :=
  let i := S.cell p.1
  let l := p.2
  ψ ((1 / 3 : ℝ) • (S.pos i + S.pos (l 0) + S.pos (l 1)) -
      (1 / 3 : ℝ) • (S.pos (l 2) + S.pos (l 3) + S.pos (l 4))) *
    coefProd ![S.phiV 3 ![i, l 0, l 1], S.phiV 3 ![l 2, l 3, l 4], fun m => G₁ m i (l 2),
      fun m => G₂ m (l 0) (l 3), fun m => G₃ m (l 1) (l 4)] n

/-- The cubic graph (B:296-302, B:828): the `tsum` of `cubicSummand`. -/
def LoopPhi.cubicGraph (S : LoopPhi F Gp C CG) (ψ : (Dir → ℝ) → ℝ) (G₁ G₂ G₃ : Fin 3 → F → F → ℝ)
    (n : Fin 3) : ℝ :=
  ∑' p : C × (Fin 5 → F), S.cubicSummand ψ G₁ G₂ G₃ n p

/-- **The second line of `ℱ^ψ(𝒢,𝒩)` converges absolutely** at the orders `n ≤ 2` (B:302, B:825;
the uncut sums need not converge; a bounded weight is not enough). -/
def LoopPhi.PsiAbsConv (S : LoopPhi F Gp C CG) (ψ : (Dir → ℝ) → ℝ) (G : Fin 3 → F → F → ℝ)
    (Nk : Fin 3 → Gp → F → ℝ) : Prop :=
  ∀ n : Fin 3, Summable (fun p => |S.cubicSummand ψ G G G n p|) ∧
    Summable (fun p => |S.toLoopGauge.ghostSummand ψ Nk Nk G n p|)

/-- **`ℱ^ψ(𝒢,𝒩)`** (B:828): the second line of (e.functional) with the weight `ψ(y - y')` in place of
`χ_R(y - y')`, `-(1/12)` times the cubic graph plus `½` times the ghost graph; coefficient of `tⁿ`. -/
def LoopPhi.functionalPsi (S : LoopPhi F Gp C CG) (ψ : (Dir → ℝ) → ℝ) (G : Fin 3 → F → F → ℝ)
    (Nk : Fin 3 → Gp → F → ℝ) (n : Fin 3) : ℝ :=
  -(1 / 12) * S.cubicGraph ψ G G G n + (1 / 2) * S.toLoopGauge.ghostGraph ψ Nk Nk G n

/-- **`∂ℱ^ψ[δ𝒢,δ𝒩]`** (B:828): the sum of the terms of `ℱ^ψ(𝒢,𝒩)` in which one line is replaced by its
variation, coefficient of `tⁿ`. -/
def LoopPhi.functionalPsiVar (S : LoopPhi F Gp C CG) (ψ : (Dir → ℝ) → ℝ) (G : Fin 3 → F → F → ℝ)
    (Nk : Fin 3 → Gp → F → ℝ) (dG : Fin 3 → F → F → ℝ) (dN : Fin 3 → Gp → F → ℝ) (n : Fin 3) : ℝ :=
  -(1 / 12) * (S.cubicGraph ψ dG G G n + S.cubicGraph ψ G dG G n + S.cubicGraph ψ G G dG n) +
    (1 / 2) * (S.toLoopGauge.ghostGraph ψ dN Nk G n + S.toLoopGauge.ghostGraph ψ Nk dN G n +
      S.toLoopGauge.ghostGraph ψ Nk Nk dG n)

namespace LoopSpace

variable (S : LoopSpace F Gp C CG) (G : Fin 3 → F → F → ℝ) (Nk : Fin 3 → Gp → F → ℝ)

/-- **The tadpole `𝔭_i`** (e.tadpole) (B:288-291), coefficient of `tⁿ`:
`∂_i𝒲 + ½Tr(𝒢Φ'''_i) - Tr(𝒩𝒟_i)`, the traces being the full sums over the slots other than `i`. -/
def tadpole (i : F) (n : Fin 3) : ℝ :=
  S.wV 1 ![i] n +
    (1 / 2) * ∑' p : F × F, coefProd ![fun m => G m p.1 p.2, S.phiV 3 ![i, p.2, p.1]] n -
    ∑' p : Gp × F, coefProd ![fun m => Nk m p.1 p.2, S.dV 1 ![i] p.2 p.1] n

/-- The first line of (e.functional) (B:296-299), coefficient of `tⁿ`:
`½Tr(𝒲''𝒢) + ⅛Σ Φ''''_{ijkl}𝒢_{ij}𝒢_{kl} - ½Σ_{ij} Tr(𝒩𝒟_{ij})𝒢_{ij}`, the slot `i` in the cell. -/
def functionalLocal (n : Fin 3) : ℝ :=
  (1 / 2) * ∑' p : C × F, coefProd ![S.wV 2 ![S.cell p.1, p.2], fun m => G m p.2 (S.cell p.1)] n +
    (1 / 8) * ∑' p : C × (Fin 3 → F),
      coefProd ![S.phiV 4 ![S.cell p.1, p.2 0, p.2 1, p.2 2], fun m => G m (S.cell p.1) (p.2 0),
        fun m => G m (p.2 1) (p.2 2)] n -
    (1 / 2) * ∑' p : C × F × Gp × F,
      coefProd ![fun m => Nk m p.2.2.1 p.2.2.2, S.dV 2 ![S.cell p.1, p.2.1] p.2.2.2 p.2.2.1,
        fun m => G m (S.cell p.1) p.2.1] n

/-- **The two-loop functional** (e.functional) (B:293-302) with the weight `ψ` in the second line
(`ψ = χ_R` for `ℱ_R`; `ψ = 1` for `ℱ_∞`, B:313), coefficient of `tⁿ`. -/
def functional (ψ : (Dir → ℝ) → ℝ) (n : Fin 3) : ℝ :=
  S.functionalLocal G Nk n + S.toLoopPhi.functionalPsi ψ G Nk n

/-- **`⟨𝔭,𝒢𝔭⟩`** per cell (e.graphs) (B:311), coefficient of `tⁿ`: `Σ_{ij} 𝔭_i𝒢_{ij}𝔭_j`, the label `i` in the
cell. -/
def tadpolePair (n : Fin 3) : ℝ :=
  ∑' p : C × F, coefProd ![fun m => S.tadpole G Nk (S.cell p.1) m, fun m => G m (S.cell p.1) p.2,
    fun m => S.tadpole G Nk p.2 m] n

/-- **All sums of `ℱ^ψ(𝒢,𝒩)` and of the tadpole converge absolutely** at the orders `n ≤ 2` (B:302-304, B:825; M3A
finding 4): the two graphs of the second line (`PsiAbsConv`), the two traces of the tadpole at every label and the
three sums of the first line. Only then are the `tsum`s the paper's sums. The sum `⟨𝔭,𝒢𝔭⟩` is not part of it
(`TadpolePairAbsConv`; M3C finding 3: for a pair of polynomial growth it need not converge, B:553 uses `𝒢∘`). -/
def AbsConv (ψ : (Dir → ℝ) → ℝ) : Prop :=
  S.toLoopPhi.PsiAbsConv ψ G Nk ∧ ∀ n : Fin 3,
    (∀ i : F, Summable (fun p : F × F => |coefProd ![fun m => G m p.1 p.2, S.phiV 3 ![i, p.2, p.1]] n|) ∧
      Summable (fun p : Gp × F => |coefProd ![fun m => Nk m p.1 p.2, S.dV 1 ![i] p.2 p.1] n|)) ∧
    Summable (fun p : C × F => |coefProd ![S.wV 2 ![S.cell p.1, p.2], fun m => G m p.2 (S.cell p.1)] n|) ∧
    Summable (fun p : C × (Fin 3 → F) =>
      |coefProd ![S.phiV 4 ![S.cell p.1, p.2 0, p.2 1, p.2 2], fun m => G m (S.cell p.1) (p.2 0),
        fun m => G m (p.2 1) (p.2 2)] n|) ∧
    Summable (fun p : C × F × Gp × F =>
      |coefProd ![fun m => Nk m p.2.2.1 p.2.2.2, S.dV 2 ![S.cell p.1, p.2.1] p.2.2.2 p.2.2.1,
        fun m => G m (S.cell p.1) p.2.1] n|)

/-- **The sum `⟨𝔭,𝒢𝔭⟩` per cell converges absolutely** at the orders `n ≤ 2` (B:311; asked by x.graphs only, M3C
finding 3). -/
def TadpolePairAbsConv : Prop :=
  ∀ n : Fin 3, Summable (fun p : C × F => |coefProd ![fun m => S.tadpole G Nk (S.cell p.1) m,
    fun m => G m (S.cell p.1) p.2, fun m => S.tadpole G Nk p.2 m] n|)

/-- **`Σ_{ij}`** (e.cut) (B:330-333), coefficient of `tⁿ`: `∂_i∂_j𝒲 + ½Σ_{kl}Φ''''_{ijkl}𝒢_{kl}
- ½Tr(𝒢Φ'''_i𝒢Φ'''_j) - Tr(𝒩𝒟_{ij}) + Tr(𝒩𝒟_i𝒩𝒟_j)`, full sums over the internal slots. -/
def cutSigma (i j : F) (n : Fin 3) : ℝ :=
  S.wV 2 ![i, j] n +
    (1 / 2) * ∑' p : F × F, coefProd ![S.phiV 4 ![i, j, p.1, p.2], fun m => G m p.1 p.2] n -
    (1 / 2) * ∑' p : Fin 4 → F,
      coefProd ![fun m => G m (p 0) (p 1), S.phiV 3 ![i, p 1, p 2], fun m => G m (p 2) (p 3),
        S.phiV 3 ![j, p 3, p 0]] n -
    ∑' p : Gp × F, coefProd ![fun m => Nk m p.1 p.2, S.dV 2 ![i, j] p.2 p.1] n +
    ∑' p : Gp × F × Gp × F,
      coefProd ![fun m => Nk m p.1 p.2.1, S.dV 1 ![i] p.2.1 p.2.2.1, fun m => Nk m p.2.2.1 p.2.2.2,
        S.dV 1 ![j] p.2.2.2 p.1] n

/-- **`𝒴 = Σ_{ij}(𝒟_i𝒩𝒟_j - ½𝒟_{ij})𝒢_{ij}`** (e.cut) (B:333), a kernel from gauge parameters to fields; entry
`(k,φ)`, coefficient of `tⁿ`. -/
def cutY (k : F) (φ : Gp) (n : Fin 3) : ℝ :=
  ∑' p : F × F,
    ((∑' q : Gp × F, coefProd ![S.dV 1 ![p.1] k q.1, fun m => Nk m q.1 q.2, S.dV 1 ![p.2] q.2 φ,
        fun m => G m p.1 p.2] n) -
      (1 / 2) * coefProd ![S.dV 2 ![p.1, p.2] k φ, fun m => G m p.1 p.2] n)

/-- **The variation (e.var)** (B:336-340) `½Tr(Σδ𝒢) + Tr(δ𝒩𝒴)`, coefficient of `tⁿ`, for kernels `δ𝒢`, `δ𝒩`
of the kind of `𝒢`, `𝒩` which decay faster than every power; traces per cell (the slot of `Σ` in the cell
for the first, the gauge label of `δ𝒩` in the cell for the second). -/
def functionalVar (dG : Fin 3 → F → F → ℝ) (dN : Fin 3 → Gp → F → ℝ) (n : Fin 3) : ℝ :=
  (1 / 2) * ∑' p : C × F,
      coefProd ![fun m => S.cutSigma G Nk (S.cell p.1) p.2 m, fun m => dG m p.2 (S.cell p.1)] n +
    ∑' p : CG × F, coefProd ![fun m => dN m (S.gcell p.1) p.2, fun m => S.cutY G Nk p.2 (S.gcell p.1) m] n

end LoopSpace

end Generic

/-! ## The functional on one lattice -/

/-- The entries of a kernel on fields at the field labels, `[tⁿ]` (AppBLat `TKer`). -/
def TKer.labFF (F : TKer N (Link ℤ) (Link ℤ)) : Fin 3 → FLab N → FLab N → ℝ := fun n i j => F.entFF i j n

/-- The entries of a kernel from fields to gauge parameters at the labels, `[tⁿ]`. -/
def TKer.labGF (F : TKer N (Pt ℤ) (Link ℤ)) : Fin 3 → GLab N → FLab N → ℝ := fun n φ j => F.entGF φ j n

/-- The gauge part of one lattice (B:267, B:300): `𝒟_{i_1⋯i_l}` at `U^{(t)}` in transport coordinates
(AppBLat `Dker`), midpoints, the cell `{0}` with its four links. -/
def oneLatticeG (X : Lie N) : LoopGauge (FLab N) (GLab N) (Dir × LieIdx N) (LieIdx N) where
  dV _ is k φ n := (Dker X is).entFG k φ n
  pos i := midpt i.1
  cell := cellF
  gcell α := (0, α)

/-- One lattice with `Φ = W0` (B:269, "On one lattice `Φ = W_{∞,0}`"; AppBLat `phiVert`). -/
def oneLatticePhi {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalTerms N c₀ Cj₀) (X : Lie N) :
    LoopPhi (FLab N) (GLab N) (Dir × LieIdx N) (LieIdx N) where
  toLoopGauge := oneLatticeG X
  phiV _ _ is n := phiVert W0 X is n

/-- **One lattice** (B:267, s.kernels): `ℤ⁴` at `U^{(t)}` in transport coordinates, `Φ = W0`, `𝒲 = W1 - log 𝔥`
(AppBLat `calWVert`). -/
def oneLattice {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁)
    (H : HaarChart N) (X : Lie N) : LoopSpace (FLab N) (GLab N) (Dir × LieIdx N) (LieIdx N) where
  toLoopPhi := oneLatticePhi W0 X
  wV _ _ is n := calWVert W1 H X is n

section Functional

variable {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁)
  (H : HaarChart N) (X : Lie N)

/-- **The tadpole `𝔭_i`** (e.tadpole) (B:288-291) on one lattice, coefficient of `tⁿ` (`LoopSpace.tadpole`). -/
def tadpole (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) (i : FLab N) (n : Fin 3) : ℝ :=
  (oneLattice W0 W1 H X).tadpole G.labFF Nk.labGF i n

/-- The first line of (e.functional) (B:296-299) on one lattice, coefficient of `tⁿ`. -/
def functionalLocal (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) (n : Fin 3) : ℝ :=
  (oneLattice W0 W1 H X).functionalLocal G.labFF Nk.labGF n

/-- The cubic graph (B:296-302, B:828) on one lattice, coefficient of `tⁿ`. -/
def cubicGraph (ψ : (Dir → ℝ) → ℝ) (G₁ G₂ G₃ : TKer N (Link ℤ) (Link ℤ)) (n : Fin 3) : ℝ :=
  (oneLatticePhi W0 X).cubicGraph ψ G₁.labFF G₂.labFF G₃.labFF n

/-- The ghost graph (B:296-302, B:828) on one lattice, coefficient of `tⁿ`. -/
def ghostGraph (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ))
    (n : Fin 3) : ℝ :=
  (oneLatticeG X).ghostGraph ψ N₁.labGF N₂.labGF G.labFF n

/-- **`ℱ^ψ(𝒢,𝒩)`** (B:828) on one lattice, coefficient of `tⁿ`. -/
def functionalPsi (ψ : (Dir → ℝ) → ℝ) (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ))
    (n : Fin 3) : ℝ :=
  (oneLatticePhi W0 X).functionalPsi ψ G.labFF Nk.labGF n

/-- **The two-loop functional `ℱ_R(𝒢,𝒩)`** (e.functional) (B:293-302) on one lattice, coefficient of `tⁿ`, for
`R ≥ 2`, a pair `(𝒢,𝒩)` and the cutoff `χ` (statements take it `IsCutoff`; `chiR`), with the actions `Φ = W0` and `W1`. -/
def functionalF (χ : ℝ → ℝ) (R : ℝ) (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ))
    (n : Fin 3) : ℝ :=
  (oneLattice W0 W1 H X).functional G.labFF Nk.labGF (chiR χ R) n

/-- **`∂ℱ^ψ[δ𝒢,δ𝒩]`** (B:828) on one lattice, coefficient of `tⁿ` (the paper takes `(𝒢,𝒩) = (𝒢_R,𝒩_R)`). -/
def functionalPsiVar (ψ : (Dir → ℝ) → ℝ) (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ))
    (dG : TKer N (Link ℤ) (Link ℤ)) (dN : TKer N (Pt ℤ) (Link ℤ)) (n : Fin 3) : ℝ :=
  (oneLatticePhi W0 X).functionalPsiVar ψ G.labFF Nk.labGF dG.labFF dN.labGF n

/-- **The two-loop energy `ℰ_R = 2[t²]ℱ_R(𝒢_R,𝒩_R)`** (e.energy) (B:322-325), with `𝒩_R = 𝒮_R𝒟*`. The paper's
`ℰ_R` for `W0 = W_{∞,0}`, `W1 = W_{∞,1}`, the cutoff `χ` of B:186 and the families `𝒢_R`, `𝒮_R` of
l.kernels (`IsFundSol`), evaluated at `R`. -/
def twoLoopEnergy (χ : ℝ → ℝ) (R : ℝ) (G : TKer N (Link ℤ) (Link ℤ)) (S : TKer N (Pt ℤ) (Pt ℤ)) : ℝ :=
  2 * functionalF W0 W1 H X χ R G (S.mul (Dker0 X).adj) 2

/-! ## The cut kernels, the variation and the Ward identities -/

/-- **`Σ_{ij}`** (e.cut) (B:330-333) on one lattice, coefficient of `tⁿ`. -/
def cutSigma (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) (i j : FLab N) (n : Fin 3) : ℝ :=
  (oneLattice W0 W1 H X).cutSigma G.labFF Nk.labGF i j n

/-- **`𝒴`** (e.cut) (B:333) on one lattice; entry `(k,φ)`, coefficient of `tⁿ`. It involves only `𝒟`. -/
def cutY (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) (k : FLab N) (φ : GLab N) (n : Fin 3) :
    ℝ :=
  ∑' p : FLab N × FLab N,
    ((∑' q : GLab N × FLab N, coefProd ![(Dker X ![p.1]).entFG k q.1, Nk.entGF q.1 q.2,
        (Dker X ![p.2]).entFG q.2 φ, G.entFF p.1 p.2] n) -
      (1 / 2) * coefProd ![(Dker X ![p.1, p.2]).entFG k φ, G.entFF p.1 p.2] n)

/-- **The variation (e.var)** (B:336-340) on one lattice, coefficient of `tⁿ`; traces per cell (the slot of
`Σ` in the cell for the first, the gauge label of `δ𝒩` at the origin for the second). -/
def functionalVar (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) (dG : TKer N (Link ℤ) (Link ℤ))
    (dN : TKer N (Pt ℤ) (Link ℤ)) (n : Fin 3) : ℝ :=
  (oneLattice W0 W1 H X).functionalVar G.labFF Nk.labGF dG.labFF dN.labGF n

/-- **`𝔯_f`** (l.ward, B:345): the kernel from gauge parameters to fields with `(𝔯_fφ)_i = ⟨f,𝒟_iφ⟩` (full
sum), for a field `f` given by its coefficients; entry `(i,φ)`, coefficient of `tⁿ`. -/
def wardR (f : Fin 3 → FLab N → ℝ) (i : FLab N) (φ : GLab N) (n : Fin 3) : ℝ :=
  ∑' k : FLab N, coefProd ![fun m => f m k, (Dker X ![i]).entFG k φ] n

/-- **`𝔟(ℳ)_i = Σ_j(𝒟_jℳ)_{ij}`** (l.ward, B:350), for a kernel `ℳ` from fields to gauge parameters;
coefficient of `tⁿ`. -/
def wardB (M : TKer N (Pt ℤ) (Link ℤ)) (i : FLab N) (n : Fin 3) : ℝ :=
  ∑' p : FLab N × GLab N, coefProd ![(Dker X ![p.1]).entFG i p.2, M.entGF p.2 p.1] n

/-- **The gauge variation by `ℳ`** (e.gen) (B:282-284): `(𝒢 - 𝒟ℳ - ℳ*𝒟*, 𝒩 + ℳ𝒦)`. -/
def gaugeVariation (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) (M : TKer N (Pt ℤ) (Link ℤ)) :
    TKer N (Link ℤ) (Link ℤ) × TKer N (Pt ℤ) (Link ℤ) :=
  (G - (Dker0 X).mul M - M.adj.mul (Dker0 X).adj, Nk + M.mul (Kker W0 X))

end Functional

/-! ## The fine lattice at a fixed coarse field (e.graphs) (B:306-313) -/

section Graphs

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj)

/-- `[tⁿ]` of the derivative of order `l` at the field labels `is` of `A ↦ Φ(U, U^{(t)})` (S11 `PhiDiffZ`) in the
transport coordinates at `U^{(t/b²)}` on the fine lattice (B:306, "the fine fields at the fixed coarse field
`U^{(t)}`, around `U^{(t/b²)}`"). -/
def finePhiVert (X : Lie N) {l : ℕ} (is : Fin l → FLab N) (n : Fin 3) : ℝ :=
  taylorCoeff n fun t => dirDeriv (fun A => PhiDiffZ K W0 (magField X t) (magField (fineX K.b X) t)
    (transField (fineX K.b X) t A)) 0 (fun m => (is m).1) fun m => lieBasis N (is m).2

/-- The second derivative `𝒦` of `Φ(·,U^{(t)})` at `U^{(t/b²)}` (B:307), a kernel on the fine fields. -/
def fineKker (X : Lie N) : TKer N (Link ℤ) (Link ℤ) := fun n e e' α β =>
  finePhiVert K W0 X ![(e, α), (e', β)] n

open scoped Classical in
/-- `𝒟` on the internal functions (B:19, B:306): AppBLat `Dker0` at `U^{(t/b²)}` with the columns of the points
of `bℤ⁴` set to `0`. -/
def fineD (b : ℕ) (X : Lie N) : TKer N (Link ℤ) (Pt ℤ) := fun n e x =>
  if InCoarseZ b x then 0 else Dker0 (fineX b X) n e x

open scoped Classical in
/-- The identity on the internal functions (the gauge parameters of B:306). -/
def intOne (b : ℕ) : TKer N (Pt ℤ) (Pt ℤ) := fun n x x' =>
  if n = 0 ∧ x = x' ∧ ¬ InCoarseZ b x then 1 else 0

open scoped Classical in
/-- **The fine lattice at the fixed coarse field** (B:306-313): the fine links of `ℤ⁴` in the
transport coordinates at `U^{(t/b²)}`, `Φ = Φ(·,U^{(t)})` (`finePhiVert`), `𝒲 = W1 - log 𝔥` at `U^{(t/b²)}`,
`𝒟_{i_1⋯i_l}` on the internal functions (columns of `bℤ⁴` set to `0`), and the coarse cell: the links which start
at the points of `{0,…,b-1}⁴` and the internal points of the cell (all but `0`). Positions in fine units (on
this space only `ℱ_∞`, with the weight one, is taken). -/
def fineLattice {c₁ : ℝ} {Cj₁ : ℕ → ℝ} (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) :
    LoopSpace (FLab N) (GLab N) ((Dir → Fin K.b) × Dir × LieIdx N)
      {p : (Dir → Fin K.b) × LieIdx N // ∃ i, (p.1 i : ℕ) ≠ 0} where
  dV _ is k φ n := if InCoarseZ K.b φ.1 then 0 else (Dker (fineX K.b X) is).entFG k φ n
  pos i := midpt i.1
  cell p := ((fun i => ((p.1 i : ℕ) : ℤ), p.2.1), p.2.2)
  gcell p := (fun i => ((p.1.1 i : ℕ) : ℤ), p.1.2)
  phiV _ _ is n := finePhiVert K W0 X is n
  wV _ _ is n := calWVert W1 H (fineX K.b X) is n

/-- **The pair of (e.graphs)** (B:306-308) for the orthogonal gauge `𝔨 = 𝒟*` on the internal functions
(AppBGraph `orthoGauge`): `𝒢` the inverse of the second derivative of `Φ(·,U^{(t)})` on `ker 𝔨`, extended by
zero, and `𝒩 = (𝔨𝒟)⁻¹𝔨`, as power series in `t` up to `t²`. Characterised by: `𝒢` has self-adjoint
coefficients, `𝔨𝒢 = 0`, `𝒢𝒦 + 𝒟𝒩 = I`, `𝒩𝒟 = I` on the internal functions, the values of `𝒩` are internal
functions, and both have polynomial growth (the products converging absolutely). Indeed `𝔨𝒢 = 0` and the
first identity give `𝔨𝒟𝒩 = 𝔨`, so `𝒩 = (𝔨𝒟)⁻¹𝔨`; then `𝒢𝒦 = I` on `ker 𝔨` and `𝒢 = 0` on `ran 𝒟`. That `(𝒢,𝒩)`
is a pair for the translations of the coarse lattice (`IsPairOn (fineX K.b X) (InCoarseZ K.b) (fineKker K W0 X)
(fineD K.b X) (intOne K.b)`, B:308) and decays exponentially is part of the conclusion of x.graphs
(`M3.Graphs.Stmt`; M3A finding 4, M3B finding 7). -/
def IsGraphsPair (X : Lie N) (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) : Prop :=
  (∀ n e e', G n e' e = (G n e e').transpose) ∧
  G.PolyGrowth linkSites linkSites ∧ Nk.PolyGrowth ptSites linkSites ∧
  (∀ n x e, InCoarseZ K.b x → Nk n x e = 0) ∧
  G.MulSummable (fineKker K W0 X) ∧ (fineD K.b X).MulSummable Nk ∧ Nk.MulSummable (fineD K.b X) ∧
  (fineD K.b X).adj.MulSummable G ∧
  G.mul (fineKker K W0 X) + (fineD K.b X).mul Nk = TKer.one ∧ Nk.mul (fineD K.b X) = intOne K.b ∧
  (fineD K.b X).adj.mul G = 0

/-- **The right side of (e.graphs)** (B:311-313), coefficient of `tⁿ`:
`b⁴W°_{∞,2}(U^{(t/b²)}) + ℱ_∞(𝒢,𝒩) - ½⟨𝔭,𝒢𝔭⟩` on the fine lattice at the fixed coarse field (`fineLattice`),
`ℱ_∞` the functional with the weight one, traces per coarse cell, `W°` of S11 (`Wcirc`). The claim (e.graphs)
is that AppBGraph's `frakF2` for the orthogonal gauge equals this for `n ≤ 2` and the pair of `IsGraphsPair`,
with `W1 = W_{∞,1}`, `W2 = W_{∞,2}`. -/
def graphsRHS {c₁ c₂ : ℝ} {Cj₁ Cj₂ : ℕ → ℝ} (W1 : LocalTerms N c₁ Cj₁) (W2 : LocalTerms N c₂ Cj₂)
    (H : HaarChart N) (X : Lie N) (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) (n : Fin 3) :
    ℝ :=
  taylorCoeff n (fun t => (K.b : ℝ) ^ 4 * Wcirc W2 (magField X (t / (K.b : ℝ) ^ 2))) +
    (fineLattice K W0 W1 H X).functional G.labFF Nk.labGF (fun _ => 1) n -
    (1 / 2) * (fineLattice K W0 W1 H X).tadpolePair G.labFF Nk.labGF n

end Graphs

/-! ## The generator and the commutators with the cutoff (B:770-829) -/

/-- The kernel `ψ(x - y)F(x,y)` (B:826-829, "`χ_R(𝒟ℳ̇)`", "`χ_Rℳ̇`"), `x`, `y` the positions of the sites. -/
def TKer.cutoff {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (ψ : (Dir → ℝ) → ℝ) (F : TKer N S S') :
    TKer N S S' := fun n s s' => ψ (dS.pos s - dS'.pos s') • F n s s'

/-- **The lattice kernel `ℳ̇`** from fields to gauge parameters whose value in transport frames is the
polynomial `Ṁ` of B:774 (`Mdot`) at the displacement of the point from the midpoint:
`ℳ̇(x,e) = Υ(x,m_e)Ṁ(x - m_e)`, coefficients of `t⁰,t¹,t²`. -/
def MdotKer (X : Lie N) : TKer N (Pt ℤ) (Link ℤ) := fun n x e α β =>
  taylorCoeff n fun t => (Upsilon X t (ptR x) (midpt e) * Mdot X t e.2 (ptR x - midpt e)) α β

/-- **`𝒢^χ = 𝒟(χ_Rℳ̇) - χ_R(𝒟ℳ̇) + (𝒟(χ_Rℳ̇) - χ_R(𝒟ℳ̇))*`** (B:829). -/
def GchiKer (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) : TKer N (Link ℤ) (Link ℤ) :=
  let A := (Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R)) -
    ((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites (chiR χ R)
  A + A.adj

/-- **`𝒩^χ = -(χ_Rℳ̇)𝒦`** (B:829). -/
def NchiKer {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) :
    TKer N (Pt ℤ) (Link ℤ) :=
  -(((MdotKer X).cutoff ptSites linkSites (chiR χ R)).mul (Kker W0 X))

/-! ## The joint space (B:390-553) -/

/-- The entries of a kernel at two labels (a site and a colour index), `[tⁿ]`. -/
def TKer.lab {S S' : Type} (F : TKer N S S') : Fin 3 → S × LieIdx N → S' × LieIdx N → ℝ :=
  fun n i j => F n i.1 j.1 i.2 j.2

/-- The kernel on the joint links with the blocks fine-fine, fine-coarse, coarse-fine and coarse-coarse. -/
def TKer.jblock (Fff Ffc Fcf Fcc : TKer N (Link ℤ) (Link ℤ)) : TKer N JLink JLink := fun n e e' =>
  match e, e' with
  | .inl e, .inl e' => Fff n e e'
  | .inl e, .inr e' => Ffc n e e'
  | .inr e, .inl e' => Fcf n e e'
  | .inr e, .inr e' => Fcc n e e'

/-- The kernel from the sites `S` to the joint links with the fine and the coarse parts `Af`, `Ac`. -/
def TKer.jcol {S : Type} (Af Ac : TKer N (Link ℤ) S) : TKer N JLink S := fun n e s =>
  match e with
  | .inl e => Af n e s
  | .inr e => Ac n e s

/-- The kernel from the joint links to the sites `S`, `(A,B) ↦ N_fA + N_cB`. -/
def TKer.jrow {S : Type} (Nf Nc : TKer N S (Link ℤ)) : TKer N S JLink := fun n s e =>
  match e with
  | .inl e => Nf n s e
  | .inr e => Nc n s e

/-- The joint labels of the coarse cell at the origin (B:300, "the traces are per coarse cell"): the fine links
which start at the fine points `{0,…,b-1}⁴` and the coarse links which start at `0`, with a colour index; an
injective enumeration of a fundamental domain of the coarse translations. -/
def jointCell (b : ℕ) : ((Dir → Fin b) × Dir ⊕ Dir) × LieIdx N → JLab N
  | (.inl p, α) => (.inl (fun k => ((p.1 k : ℕ) : ℤ), p.2), α)
  | (.inr i, α) => (.inr (0, i), α)

/-- The gauge labels of the coarse cell at the origin: the fine points of `{0,…,b-1}⁴` with a colour index. -/
def jointGCell (b : ℕ) (p : (Dir → Fin b) × LieIdx N) : GLab N := (fun k => ((p.1 k : ℕ) : ℤ), p.2)

/-- The fine field labels of the coarse cell at the origin. -/
def fineCellLab (b : ℕ) (p : ((Dir → Fin b) × Dir) × LieIdx N) : FLab N :=
  ((fun k => ((p.1.1 k : ℕ) : ℤ), p.1.2), p.2)

/-- The affine field `𝕊f` (B:404) on a space of links with positions `pos`, lengths `len` and directions `dir`:
the component `|e|f_i(m_e)` on a link `e` in the direction `e_i`, for the affine function
`f(x)_i = c_i + Σ_k x_k d_{ki}`. A constant field if `d = 0`. -/
def affineField {S : Type} (pos : S → Dir → ℝ) (len : S → ℝ) (dir : S → Dir) (c : Dir → Lie N)
    (d : Dir → Dir → Lie N) : S → Lie N :=
  fun s => len s • (c (dir s) + ∑ k, pos s k • d k (dir s))

/-- The affine function `c + Σ_k x_k d_k` at the sites with positions `pos`. -/
def affineFun {S : Type} (pos : S → Dir → ℝ) (c : Lie N) (d : Dir → Lie N) : S → Lie N :=
  fun s => c + ∑ k, pos s k • d k

/-- At `t = 0` the kernel maps `f` to `g`: the sums `Σ_{s'}F^{[0]}(s,s')f(s')` converge absolutely and equal `g`. -/
def TKer.MapsAtZero {S S' : Type} (F : TKer N S S') (f : S' → Lie N) (g : S → Lie N) : Prop :=
  ∀ s, Summable (fun s' => ‖matAct (F 0 s s') (f s')‖) ∧ F.apply 0 f s = g s

/-- `F` **reproduces the affine fields** at `t = 0` (B:404): it maps the affine field `f` of the source to the
affine field `f` of the target, for every `f`. -/
def TKer.ReproducesAffine {S S' : Type} (F : TKer N S S') (pos : S → Dir → ℝ) (len : S → ℝ) (dir : S → Dir)
    (pos' : S' → Dir → ℝ) (len' : S' → ℝ) (dir' : S' → Dir) : Prop :=
  ∀ c d, F.MapsAtZero (affineField pos' len' dir' c d) (affineField pos len dir c d)

/-- `F` **reproduces the affine functions** at `t = 0`. -/
def TKer.ReproducesAffineFun {S S' : Type} (F : TKer N S S') (pos : S → Dir → ℝ) (pos' : S' → Dir → ℝ) :
    Prop :=
  ∀ c d, F.MapsAtZero (affineFun pos' c d) (affineFun pos c d)

section Joint

variable {ε c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (X : Lie N)

/-- **The joint space** (B:390-402) for the two-loop functional: the joint labels, `𝒟_{i_1⋯i_l}` of `jointDker`,
positions in coarse units, the coarse cell (`jointCell`, `jointGCell`), `Φ` of s.fixedfield (`jointPhiVert`) and
`𝒲 = W_{∞,1} - log 𝔥` with the Haar densities of both fields (`jointWVert`). -/
def jointSpace (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) :
    LoopSpace (JLab N) (GLab N) (((Dir → Fin K.b) × Dir ⊕ Dir) × LieIdx N) ((Dir → Fin K.b) × LieIdx N) where
  dV _ is k φ n := jointDker K.b X is n k.1 φ.1 k.2 φ.2
  pos i := (jointLinkSites K.b).pos i.1
  cell := jointCell K.b
  gcell := jointGCell K.b
  phiV _ _ is n := jointPhiVert K W0 X is n
  wV _ _ is n := jointWVert K W1 H X is n

/-- **`(𝒟∘*𝒟∘)⁻¹`** (B:406-408): `S` is supported on the internal points, decays exponentially in transport frames
and is the two-sided inverse of `𝒟∘*𝒟∘` on the internal functions (`𝒟∘` is `fineD`, `𝒟_f` restricted to the
internal functions). Unique among the bounded kernels. -/
def IsGappedLapInv (S : TKer N (Pt ℤ) (Pt ℤ)) : Prop :=
  let L := (fineD K.b X).adj.mul (fineD K.b X)
  (∀ n x x', InCoarseZ K.b x ∨ InCoarseZ K.b x' → S n x x' = 0) ∧
  S.ExpDecay X (finePtSites K.b) (finePtSites K.b) ∧ S.MulSummable L ∧ L.MulSummable S ∧
  S.mul L = intOne K.b ∧ L.mul S = intOne K.b

/-- **`𝒟∘⁺ = (𝒟∘*𝒟∘)⁻¹𝒟∘*`** (B:408), with `S` of `IsGappedLapInv`; its values are internal functions. -/
def DcircPlus (S : TKer N (Pt ℤ) (Pt ℤ)) : TKer N (Pt ℤ) (Link ℤ) := S.mul (fineD K.b X).adj

/-- **`Π = I - 𝒟∘𝒟∘⁺`** (B:408), the orthogonal projection onto the fine fields orthogonal to the internal
gradients. -/
def PiCirc (S : TKer N (Pt ℤ) (Pt ℤ)) : TKer N (Link ℤ) (Link ℤ) :=
  TKer.one - (fineD K.b X).mul (DcircPlus K X S)

/-- `𝒦_f + Q'*Q'` (B:410), `𝒦_f` the second derivative of `W_{∞,0}` at `U^{(t/b²)}` in the joint coordinates. -/
def KfQ : TKer N (Link ℤ) (Link ℤ) :=
  Kker W0.toLocalTerms (fineX K.b X) + (QprimeKer K X).adj.mul (QprimeKer K X)

/-- **`𝒦∘ = Π(𝒦_f + Q'*Q')Π`** (B:410). -/
def Kcirc (S : TKer N (Pt ℤ) (Pt ℤ)) : TKer N (Link ℤ) (Link ℤ) :=
  (PiCirc K X S).mul ((KfQ K W0 X).mul (PiCirc K X S))

/-- **`𝒢∘ = Π𝒦∘⁻¹Π`** (B:410-424): self-adjoint coefficients, `Π𝒢∘ = 𝒢∘Π = 𝒢∘`, `𝒢∘𝒦∘ = Π`, exponential decay
in transport frames (Combes-Thomas, B:422-424; unique among the bounded kernels, by the gap of B:412-420). -/
def IsGcirc (S : TKer N (Pt ℤ) (Pt ℤ)) (Go : TKer N (Link ℤ) (Link ℤ)) : Prop :=
  (∀ n e e', Go n e' e = (Go n e e').transpose) ∧ Go.ExpDecay X (fineLinkSites K.b) (fineLinkSites K.b) ∧
  (PiCirc K X S).MulSummable Go ∧ Go.MulSummable (PiCirc K X S) ∧ Go.MulSummable (Kcirc K W0 X S) ∧
  (PiCirc K X S).mul Go = Go ∧ Go.mul (PiCirc K X S) = Go ∧ Go.mul (Kcirc K W0 X S) = PiCirc K X S

open scoped Classical in
/-- **`𝓘₀`** (B:430): the extension of the functions on `ℤ⁴` to the fine points, constant on cells in transport
frames, `(𝓘₀φ)(x) = Υ(x,y)φ(y)` for `x` in the cell `y + b⁻¹{0,…,b-1}⁴` (coarse units); a kernel from the coarse
points to the fine points. -/
def IzeroKer : TKer N (Pt ℤ) (Pt ℤ) := fun n x y α β =>
  if cellBaseZ K.b x = coarseZ K.b y then
    taylorCoeff n fun t => Upsilon X t ((finePtSites K.b).pos x) (ptR y) α β
  else 0

/-- **An interpolation `𝓘`** (B:428): a kernel of finite range from the coarse links to the fine links with the
symmetries of a pair (the magnetic translations by the coarse vectors, the conjugation by `exp(sX)`, the
inversion) which reproduces the affine fields at `t = 0`. -/
def IsInterp (I : TKer N (Link ℤ) (Link ℤ)) : Prop :=
  (∃ r : ℝ, ∀ n e f, r < enorm4 ((fineLinkSites K.b).pos e - linkSites.pos f) → I n e f = 0) ∧
  I.CommMagnetic X (fineLinkSites K.b) linkSites ∧ I.CommColourX X ∧
  I.CommInversion (fineLinkSites K.b) linkSites ∧
  I.ReproducesAffine (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd linkSites.pos (fun _ => 1) Prod.snd

/-- **`Ĩ = 𝒢∘Q'* + (I - Π)𝓘`** (B:430). -/
def Itilde (S : TKer N (Pt ℤ) (Pt ℤ)) (Go I : TKer N (Link ℤ) (Link ℤ)) : TKer N (Link ℤ) (Link ℤ) :=
  Go.mul (QprimeKer K X).adj + (TKer.one - PiCirc K X S).mul I

/-- `I0 - 𝒟∘⁺(𝒟_fI0 - Ĩ𝒟_c)` for an extension `I0` of the functions on `ℤ⁴` to the fine points (B:430, B:439: the
result does not depend on the extension, which x.joint states). -/
def Itilde0Of (I0 S : TKer N (Pt ℤ) (Pt ℤ)) (Go I : TKer N (Link ℤ) (Link ℤ)) : TKer N (Pt ℤ) (Pt ℤ) :=
  I0 - (DcircPlus K X S).mul ((Dker0 (fineX K.b X)).mul I0 - (Itilde K X S Go I).mul (Dker0 X))

/-- **`Ĩ₀ = 𝓘₀ - 𝒟∘⁺(𝒟_f𝓘₀ - Ĩ𝒟_c)`** (B:430), from the functions on `ℤ⁴` to the functions on the fine points. -/
def Itilde0 (S : TKer N (Pt ℤ) (Pt ℤ)) (Go I : TKer N (Link ℤ) (Link ℤ)) : TKer N (Pt ℤ) (Pt ℤ) :=
  Itilde0Of K X (IzeroKer K X) S Go I

/-- **`Ξ_fA = (A, Q'A)`** (B:418). -/
def XiF : TKer N JLink (Link ℤ) := TKer.jcol TKer.one (QprimeKer K X)

/-- **`Ξ_cB = (ĨB, B)`** (B:440), for `Ĩ = Itil`. -/
def XiC (Itil : TKer N (Link ℤ) (Link ℤ)) : TKer N JLink (Link ℤ) := TKer.jcol Itil TKer.one

/-- **`𝒢₋`** (e.minus) (B:418-420), from the kernel `𝒢_f` of the pair of l.kernels on the fine lattice. -/
def Gminus (Gf : TKer N (Link ℤ) (Link ℤ)) : TKer N JLink JLink :=
  (XiF K X).mul (Gf.mul (XiF K X).adj) + TKer.jblock 0 0 0 TKer.one

/-- **`𝒩₋ = (𝒩_f, 0)`** (e.minus) (B:418-420). -/
def Nminus (Nf : TKer N (Pt ℤ) (Link ℤ)) : TKer N (Pt ℤ) JLink := TKer.jrow Nf 0

/-- **`𝒢₊`** (e.plus) (B:440-442), from `𝒢∘`, `Ĩ` and the kernel `𝒢_c` of the pair of l.kernels on the coarse
lattice. -/
def Gplus (Go Itil Gc : TKer N (Link ℤ) (Link ℤ)) : TKer N JLink JLink :=
  TKer.jblock Go 0 0 0 + (XiC Itil).mul (Gc.mul (XiC Itil).adj)

/-- **`𝒩₊ = (𝒟∘⁺, -𝒟∘⁺𝓘 + Ĩ₀𝒩_c)`** (e.plus) (B:440-442). -/
def Nplus (S : TKer N (Pt ℤ) (Pt ℤ)) (Go I : TKer N (Link ℤ) (Link ℤ)) (Nc : TKer N (Pt ℤ) (Link ℤ)) :
    TKer N (Pt ℤ) JLink :=
  TKer.jrow (DcircPlus K X S) (-((DcircPlus K X S).mul I) + (Itilde0 K X S Go I).mul Nc)

/-- **The kernels of the joint construction** (B:394-445) for given input data: the families of l.kernels on the
coarse lattice (`Gc`, `Sc` at `R`), the inverse `S∘ = (𝒟∘*𝒟∘)⁻¹`, `𝒢∘` and `𝓘`. The families on the fine lattice are
not data: they are the coarse families at the flux `b⁻²t` (`JointData.Gf`, `JointData.Sf`; B:418, B:616, M3B
finding 4: l.kernels does not determine its families, and l.ends compares the fine energy with `ℰ_{bR}` of the
coarse families). Bundled so that the statements read one object. -/
structure JointData (N : ℕ) where
  /-- `(𝒟∘*𝒟∘)⁻¹`. -/
  So : TKer N (Pt ℤ) (Pt ℤ)
  /-- `𝒢∘`. -/
  Go : TKer N (Link ℤ) (Link ℤ)
  /-- The interpolation `𝓘`. -/
  I : TKer N (Link ℤ) (Link ℤ)
  /-- The families `𝒢_R`, `𝒮_R` of l.kernels for `X` (coarse lattice). -/
  Gc : ℝ → TKer N (Link ℤ) (Link ℤ)
  /-- See `Gc`. -/
  Sc : ℝ → TKer N (Pt ℤ) (Pt ℤ)

/-- **The kernel at the flux `b⁻²t`**: `[tⁿ]` multiplied by `b^{-2n}` (B:418, B:616). Every object of s.kernels at
`U^{(t)}` depends on `t` and `X` through `tX` (`magField`, `Upsilon`, `adMat`), so for `X/b²` the coefficients of `tⁿ`
are `b^{-2n}` times those for `X` (x.scaling). -/
def TKer.fluxScale {S S' : Type} (b : ℕ) (F : TKer N S S') : TKer N S S' :=
  fun n => (((b : ℝ) ^ (2 * (n : ℕ)))⁻¹) • F n

/-- **The family `𝒢_R` on the fine lattice** (B:418, "with the length `bR` in fine units"): the coarse family at the
flux `b⁻²t` (M3B finding 4). -/
def JointData.Gf (J : JointData N) (b : ℕ) (R : ℝ) : TKer N (Link ℤ) (Link ℤ) := (J.Gc R).fluxScale b

/-- **The family `𝒮_R` on the fine lattice**: the coarse family at the flux `b⁻²t`. -/
def JointData.Sf (J : JointData N) (b : ℕ) (R : ℝ) : TKer N (Pt ℤ) (Pt ℤ) := (J.Sc R).fluxScale b

/-- The requirements on the gapped part of `JointData` (B:404-430): the gapped inverses (`IsGappedLapInv`,
`IsGcirc`) and an interpolation (`IsInterp`). -/
def JointData.ValidGap (J : JointData N) : Prop :=
  IsGappedLapInv K X J.So ∧ IsGcirc K W0 X J.So J.Go ∧ IsInterp K X J.I

/-- The requirements on `JointData` (B:394-445): the coarse families are those of l.kernels (`IsFundSol`;
AppBLat) and `ValidGap`. The fine families `J.Gf`, `J.Sf` are then those of l.kernels for `X/b²` (x.scaling). -/
def JointData.Valid (J : JointData N) : Prop :=
  IsFundSol W0.toLocalTerms X J.Gc J.Sc ∧ J.ValidGap K W0 X

/-- `Ĩ` of the data. -/
def JointData.Itil (J : JointData N) : TKer N (Link ℤ) (Link ℤ) := Itilde K X J.So J.Go J.I

/-- **The pair `(𝒢₋,𝒩₋)`** (e.minus) at the length `R` (coarse units; `bR` in fine units), from the fine families
`J.Gf`, `J.Sf` at `bR`. -/
def JointData.pairMinus (J : JointData N) (R : ℝ) : TKer N JLink JLink × TKer N (Pt ℤ) JLink :=
  (Gminus K X (J.Gf K.b (K.b * R)), Nminus ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj))

/-- **The pair `(𝒢₊,𝒩₊)`** (e.plus) at the length `R`. -/
def JointData.pairPlus (J : JointData N) (R : ℝ) : TKer N JLink JLink × TKer N (Pt ℤ) JLink :=
  (Gplus J.Go (J.Itil K X) (J.Gc R), Nplus K X J.So J.Go J.I ((J.Sc R).mul (Dker0 X).adj))

/-- **`(𝒢_ϑ,𝒩_ϑ) = (1-ϑ)(𝒢₋,𝒩₋) + ϑ(𝒢₊,𝒩₊)`** (B:549). -/
def JointData.pairTheta (J : JointData N) (R ϑ : ℝ) : TKer N JLink JLink × TKer N (Pt ℤ) JLink :=
  ((1 - ϑ) • (J.pairMinus K X R).1 + ϑ • (J.pairPlus K X R).1,
    (1 - ϑ) • (J.pairMinus K X R).2 + ϑ • (J.pairPlus K X R).2)

/-- **`𝒱_R(ϑ)`** (B:549-553), coefficient of `tⁿ`: `ℱ_R(𝒢_ϑ,𝒩_ϑ) - ½⟨𝔭_ϑ,𝒢∘𝔭_ϑ⟩` on the joint space, with the cutoff
`χ_R` in coarse units, `𝒢∘` acting on the fine component, traces per coarse cell. -/
def JointData.calV (J : JointData N) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (χ : ℝ → ℝ) (R ϑ : ℝ)
    (n : Fin 3) : ℝ :=
  let S := jointSpace K W0 X W1 H
  let P := J.pairTheta K X R ϑ
  S.functional P.1.lab P.2.lab (chiR χ R) n -
    (1 / 2) * ∑' p : (((Dir → Fin K.b) × Dir) × LieIdx N) × FLab N,
      coefProd ![fun m => S.tadpole P.1.lab P.2.lab ((Sum.inl (fineCellLab K.b p.1).1, (fineCellLab K.b p.1).2)) m,
        fun m => J.Go m (fineCellLab K.b p.1).1 p.2.1 (fineCellLab K.b p.1).2 p.2.2,
        fun m => S.tadpole P.1.lab P.2.lab (Sum.inl p.2.1, p.2.2) m] n

/-- **The sums of `𝒱_R(ϑ)` converge absolutely** (B:302, B:553, "converges because `𝒢∘` decays exponentially"; M3A
finding 4): all sums of `ℱ_R(𝒢_ϑ,𝒩_ϑ)` and of the tadpoles on the joint space (`LoopSpace.AbsConv`, which does not
contain the uncut `⟨𝔭_ϑ,𝒢_ϑ𝔭_ϑ⟩`; M3C finding 3) and the sum of `⟨𝔭_ϑ,𝒢∘𝔭_ϑ⟩` per coarse cell with the gapped
`𝒢∘`, at the orders `n ≤ 2`. -/
def JointData.CalVAbsConv (J : JointData N) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (χ : ℝ → ℝ)
    (R ϑ : ℝ) : Prop :=
  let S := jointSpace K W0 X W1 H
  let P := J.pairTheta K X R ϑ
  S.AbsConv P.1.lab P.2.lab (chiR χ R) ∧ ∀ n : Fin 3,
    Summable fun p : (((Dir → Fin K.b) × Dir) × LieIdx N) × FLab N =>
      |coefProd ![fun m => S.tadpole P.1.lab P.2.lab ((Sum.inl (fineCellLab K.b p.1).1, (fineCellLab K.b p.1).2)) m,
        fun m => J.Go m (fineCellLab K.b p.1).1 p.2.1 (fineCellLab K.b p.1).2 p.2.2,
        fun m => S.tadpole P.1.lab P.2.lab (Sum.inl p.2.1, p.2.2) m] n|

end Joint

/-! ## Classes of kernels and sizes (B:466-511) -/

/-- **The class `O_a`** (B:466-470) of a family `F_R` (`R ≥ 2`) of kernels: the kernels commute with the magnetic
translations and with `ad_X` (B:470, "in transport frames": the kernels of B:104; M3A finding 1), and for `j ≤ 2`
and every pair of types (`typ`, `typ'`), the coefficient of `t^j` in transport frames is at most `C(1 + log R)^C`
at the displacements with `|x| ≤ 1`, and at the displacements with `|x| ≥ 1` the value of a smooth function `F`
with `|∂^qF(x)| ≤ C_q|x|^{a-4+2j-q}(log R + log(2+|x|))^C`. The paper's `C(log R)^C` is a bound up to constants
for large `R`; with `R ≥ 2` it is written `C(1 + log R)^C` (M3B finding 1: `C(log 2)^C < 1.2` for every `C`). -/
def IsClassO {S S' T T' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (typ : S → T) (typ' : S' → T')
    (a : ℤ) (F : ℝ → TKer N S S') : Prop :=
  (∀ R : ℝ, 2 ≤ R → (F R).CommMagnetic X dS dS' ∧ (F R).CommColourX X) ∧
  ∃ C : ℝ, ∃ Cq : ℕ → ℝ, ∃ Fn : ℝ → Fin 3 → T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ,
    ∀ R : ℝ, 2 ≤ R → ∀ j : Fin 3,
      (∀ s s' α β, enorm4 (dS.pos s - dS'.pos s') ≤ 1 →
        |taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β)| ≤ C * (1 + Real.log R) ^ C) ∧
      (∀ s s' α β, 1 ≤ enorm4 (dS.pos s - dS'.pos s') →
        taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β) =
          Fn R j (typ s) (typ' s') α β (dS.pos s - dS'.pos s')) ∧
      ∀ τ τ' α β, ContDiff ℝ ∞ (Fn R j τ τ' α β) ∧
        ∀ (q : ℕ) (x : Dir → ℝ), 1 ≤ enorm4 x →
          ‖iteratedFDeriv ℝ q (Fn R j τ τ' α β) x‖ ≤
            Cq q * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) *
              (Real.log R + Real.log (2 + enorm4 x)) ^ C

/-- **A family of power series of the size `S`** (B:504): the size is nonnegative and, for `j ≤ 2`, the coefficient of
`t^j` is at most `C S R^{2j}(1 + log R)^C` (`R ≥ 2`; the paper's `(log R)^C` up to constants, M3B finding 1; a negative
size would bound nothing, M3C finding 7). -/
def HasSizeSeries (f : ℝ → Fin 3 → ℝ) (S : ℝ → ℝ) : Prop :=
  (∀ R : ℝ, 2 ≤ R → 0 ≤ S R) ∧ ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ j : Fin 3, |f R j| ≤ C * S R * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C

/-- **A family of smooth functions of the displacement of the size `S`** (B:506): the size is nonnegative and, for
`R/4 ≤ |x| ≤ 4R`, the derivatives of order `q` of the coefficient of `t^j` are at most
`C_q S R^{-q} R^{2j}(1 + log R)^C`. -/
def HasSizeFun (F : ℝ → Fin 3 → (Dir → ℝ) → ℝ) (S : ℝ → ℝ) : Prop :=
  (∀ R : ℝ, 2 ≤ R → 0 ≤ S R) ∧ ∃ C : ℝ, ∃ Cq : ℕ → ℝ, ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) (x : Dir → ℝ), R / 4 ≤ enorm4 x → enorm4 x ≤ 4 * R →
    ContDiffAt ℝ ∞ (F R j) x ∧ ∀ q : ℕ,
      ‖iteratedFDeriv ℝ q (F R j) x‖ ≤ Cq q * S R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C

/-- **A family of kernels of the size `S`** (B:508): the size is nonnegative, its functions in transport frames
(one per pair of types and colour indices) have the size `S`, and at every displacement the coefficients of `t^j`
are at most `C S (R + |x|)^C`. -/
def TKer.HasSize {S S' T T' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (typ : S → T)
    (typ' : S' → T') (F : ℝ → TKer N S S') (Sz : ℝ → ℝ) : Prop :=
  (∀ R : ℝ, 2 ≤ R → 0 ≤ Sz R) ∧ (∃ Fn : T → T' → LieIdx N → LieIdx N → ℝ → Fin 3 → (Dir → ℝ) → ℝ,
    (∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β, R / 4 ≤ enorm4 (dS.pos s - dS'.pos s') →
      enorm4 (dS.pos s - dS'.pos s') ≤ 4 * R →
      taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β) = Fn (typ s) (typ' s') α β R j (dS.pos s - dS'.pos s')) ∧
    ∀ τ τ' α β, HasSizeFun (Fn τ τ' α β) Sz) ∧
  ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β,
    |taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β)| ≤ C * Sz R * (R + enorm4 (dS.pos s - dS'.pos s')) ^ C

end YMFlow
