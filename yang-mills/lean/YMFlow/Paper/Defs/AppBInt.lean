module

public import YMFlow.Paper.Defs.AppB

/-!
# The continuum integrand of Appendix B (l.annulus, x.table)

The paper, sections/B-twoloop.tex:928-955. Defined here: lines (B:931-932), the pairing
`⟨𝔠,(L_0 ⊗ L_1 ⊗ L_2)𝔠⟩` of the colour tensor (B:882, 931), the cubic graph `𝔙_x` (e.vgraph) (B:933-937),
the ghost graph `𝔑_x` (e.ggraph) (B:939-944), the adjoint `(N̊^χ)*` (B:946) and the integrand `𝔄_R`
(e.integrand) (B:947-953). The lines themselves (`G̊_R`, `N̊_R`, `N̊_R^*`, `G̊^χ`, `N̊^χ`, `G̊^χ_x`) are defined
(module `AppB`).

A line is a function of `t` (through `𝔷 = t ad_X`) and of the position; its entries are polynomials of
degree at most two in `𝔷` (B:931), so every expression below is a polynomial in `t` and its coefficient
`[t²]` is `taylorCoeff 2`. The numbers of x.table are computed by a program in the paper and are
not defined here (task rule).
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ}

/-- A matrix line (B:931): for each `t`, a function of the position in `ℝ⁴` with values in the `4 × 4`
matrices of linear maps of the Lie algebra (entry `(i,j)`). -/
abbrev MatLine (N : ℕ) : Type := ℝ → Dir → Dir → (Dir → ℝ) → LieEnd N

/-- A row or a column line (B:931): for each `t`, a function of the position with values in the rows or
columns of length four of linear maps of the Lie algebra. -/
abbrev VecLine (N : ℕ) : Type := ℝ → Dir → (Dir → ℝ) → LieEnd N

/-- The components `𝔠_{αβγ} = 𝔠(u_α,u_β,u_γ)` of the colour tensor in the basis `lieBasis` (B:882: `𝔠` is
regarded as an element of the threefold tensor product by means of the inner product). -/
def cComp (α β γ : LieIdx N) : ℝ := cfrak (lieBasis N α) (lieBasis N β) (lieBasis N γ)

/-- `⟨𝔠, (L_0 ⊗ L_1 ⊗ L_2)𝔠⟩` (B:931, (e.vgraph), (e.ggraph)), with `⟨·,·⟩` the inner product of the threefold
tensor product: `Σ 𝔠_{α'β'γ'} (L_0)_{α'α}(L_1)_{β'β}(L_2)_{γ'γ} 𝔠_{αβγ}`. -/
def cPair (L0 L1 L2 : LieEnd N) : ℝ :=
  ∑ α, ∑ β, ∑ γ, ∑ α', ∑ β', ∑ γ',
    cComp α' β' γ' * L0 α' α * L1 β' β * L2 γ' γ * cComp α β γ

/-- The factor `L_b` of (e.vgraph) (B:935-937) for the permutation `σ` and the indices `i, j, i', j'`: the
value at `x` of the entry `(ℓ_b, ℓ'_{σ(b)})` of `G_b`, with `(ℓ_0,ℓ_1,ℓ_2) = (j,i,j)` and
`(ℓ'_0,ℓ'_1,ℓ'_2) = (j',i',j')`, to which `D^{(2)}_{i'}` is applied if `σ(b) = 0` and `D^{(1)}_i` if `b = 0`
(`Dop2`, `Dop1`; the two operators commute, since `Ω` is antisymmetric). -/
def vgraphFactor (X : Lie N) (G : MatLine N) (b : Fin 3) (σ : Equiv.Perm (Fin 3)) (i j i' j' : Dir) (t : ℝ)
    (x : Dir → ℝ) : LieEnd N :=
  let ℓ : Fin 3 → Dir := ![j, i, j]
  let ℓ' : Fin 3 → Dir := ![j', i', j']
  let f0 : (Dir → ℝ) → LieEnd N := G t (ℓ b) (ℓ' (σ b))
  let f1 : (Dir → ℝ) → LieEnd N := if σ b = 0 then fun y => Dop2 X t f0 i' y else f0
  if b = 0 then Dop1 X t f1 i x else f1 x

/-- **The cubic graph `𝔙_x(G_0,G_1,G_2)`** (e.vgraph) (B:933-937):
`-½ Σ_σ sgn(σ) Σ_{i,j,i',j'} [t²]⟨𝔠,(L_0 ⊗ L_1 ⊗ L_2)𝔠⟩`, `σ` over the permutations of `{0,1,2}` and `L_b`
as in `vgraphFactor`. The paper's object for `x ≠ 0` and lines whose entries are smooth near `x` and
polynomials of degree at most two in `𝔷`. -/
def Vgraph (X : Lie N) (x : Dir → ℝ) (G : Fin 3 → MatLine N) : ℝ :=
  -(1 / 2) * ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∑ i : Dir, ∑ j : Dir, ∑ i' : Dir, ∑ j' : Dir, taylorCoeff 2 fun t =>
      cPair (vgraphFactor X (G 0) 0 σ i j i' j' t x) (vgraphFactor X (G 1) 1 σ i j i' j' t x)
        (vgraphFactor X (G 2) 2 σ i j i' j' t x)

/-- **The ghost graph `𝔑_x(N',G,N)`** (e.ggraph) (B:939-944), for a column line `N'`, a matrix line `G` and a
row line `N`: `-½ Σ_{i,i'} [t²]⟨𝔠,(N'_i(x) ⊗ G_{ii'}(x) ⊗ N_{i'}(x))𝔠⟩`. -/
def Ngraph (x : Dir → ℝ) (N' : VecLine N) (G : MatLine N) (Nr : VecLine N) : ℝ :=
  -(1 / 2) * ∑ i : Dir, ∑ i' : Dir, taylorCoeff 2 fun t => cPair (N' t i x) (G t i i' x) (Nr t i' x)

/-- The column line `(N̊^χ)*` (B:946): `y ↦ N̊^χ(-y)*`, the adjoint (transpose) of the row `N̊^χ`
(`NchiCirc`) at `-y`. -/
def NchiStar (χ : ℝ → ℝ) (X : Lie N) (t R : ℝ) (j : Dir) (y : Dir → ℝ) : LieEnd N :=
  (NchiCirc χ X t R j (-y)).transpose

/-- **The integrand `𝔄_R(x)`** (e.integrand) (B:947-953):
`-2χ^{⟨1⟩}(x)(𝔙_x(G̊_R,G̊_R,G̊_R) + 𝔑_x(N̊_R^*,G̊_R,N̊_R))` plus the six graphs in which one line is replaced
(written first below), with the continuum lines
(`Gcirc`, `NcircStar`, `Ncirc`, `GchiCirc`, `NchiCirc`, `GchiLine`) and `(N̊^χ)*` above. The
paper's object for `R > 0` and the cutoff `χ` of B:186 (`IsCutoffB`): for `x ≠ 0` the formula, and at
`x = 0` the value `0` of its smooth extension (B:955, "every term contains a derivative of~$\chi$ at
$|x|^2/R^2$, so $\mathfrak A_R$ is smooth and vanishes outside the annulus"; at `x = 0` the
singular lines would otherwise give a meaningless value). The ghost lines contain a term of order `t³`
(`D^{(2)}` applied to the `𝔷²` term of `S̊_R`, B:156), which does not enter the coefficient `[t²]` taken in
`Vgraph`, `Ngraph`: the lines are read modulo `t³` (B:933). -/
def Aint (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  if x = 0 then 0 else
  let G : MatLine N := fun t => Gcirc X t R
  let Gx : MatLine N := fun t => GchiLine χ X t R x
  let Gchi : MatLine N := fun t => GchiCirc χ X t R
  let Nst : VecLine N := fun t => NcircStar X t R
  let Nr : VecLine N := fun t => Ncirc X t R
  let Nchi : VecLine N := fun t => NchiCirc χ X t R
  let Nchist : VecLine N := fun t => NchiStar χ X t R
  Vgraph X x ![Gx, G, G] + Vgraph X x ![G, Gx, G] + Vgraph X x ![G, G, Gx]
    + Ngraph x Nchist G Nr + Ngraph x Nst Gchi Nr + Ngraph x Nst G Nchi
    - 2 * chiBr χ R 1 x * (Vgraph X x ![G, G, G] + Ngraph x Nst G Nr)

end YMFlow
