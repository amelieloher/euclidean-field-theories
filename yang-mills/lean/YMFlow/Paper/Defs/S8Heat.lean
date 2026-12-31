module

public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Forms
public import Mathlib.Data.Fintype.Perm

/-!
# The heat recursion which replaces the graph sums of Section 8 (generic index types)

The formalization replaces the graph sums of
the paper, sections/08-formal.tex:168-176 ("On~$\Z^4$ we \emph{define} $P_j$ and~$G'_{h,l}$ by the same
sum of graph sums") by a recursion on coefficient kernels. This module defines it for arbitrary index
types (DES8A F8g): `Fi` the fine free links (the fine links outside the tree `𝒯`), `Co` the coarse links,
`Γ` the covariance on the fine links, `J` the map from coarse to fine links. The instances on `ℤ⁴` and on
a torus are in `YMFlow.Paper.Defs.S8`.

A kernel of degree `d` (`MKern`) is given by its coordinates in the orthonormal basis `u_α` of the Lie
algebra (M1 `lieBasis`): `F(e_1,…,e_d)[u_{α_1},…,u_{α_d}]` for slots `(e_i, α_i)`, each `e_i` fine or
coarse. It denotes, without a factorial, the polynomial `Σ_{e,α} F(e,α) Π_i ⟨u_{α_i}, X_{e_i}⟩`
(kernels are used without a factorial in this evaluation).

Operations (the covariance is scalar, so `⟨u_α, Γ(x,y) u_γ⟩ = Γ(x,y) δ_{αγ}`):
`tr_Γ`, `join_Γ`, `Sym`, `𝓛F = d(d-1)/2 tr_Γ F`, `𝓑(F,G) = d e Sym join_Γ(F,G)`, the substitution
`S_J : F(A,B) ↦ F(JB,B)`, the recursion (1)
`U_{j,0,d} = Y_{j,d}`,
`U_{j,k+1,d} = (k+1)⁻¹ (𝓛U_{j,k,d+2} - ½ Σ_{i+i'=j; a+a'=k; p+p'=d+2} 𝓑(U_{i,a,p}, U_{i',a',p'}))`
(`i, i', p, p' ≥ 1`), and the outputs `G'_{h,d} = d! Σ_k S_J U_{j,k,d}` (`j = d + 2h - 2 ≥ 1`) and
`P_j(B) = Σ_{d+2h=j+2, d≥1} G'_{h,d}[B^d]/d!`. The `k`-sum runs to `⌊3j/2⌋` (DES8A: the invariant is
`d ≤ j+2`, `d + 2k ≤ 3j`, `d ≡ j mod 2`; the draft's bound `j+2` is wrong from weight 7 on), beyond which
every `U_{j,k,d}` vanishes for seeds with the degree and parity bound `HeatSeedDeg` (part of the
interface of `heatOut`); that vanishing is a statement.

The sums over fine links are `tsum`s. On a torus they are finite. On `ℤ⁴` they converge absolutely
under the finite-norm hypotheses of l.graphs (DES8A F6, F8f); `HeatConv` (and `HeatSeedConv` for the seeds)
names this absolute convergence, and only under it are these the paper's objects. Only the positive
degrees are formed: the kernels of degree `0` are vacuum contractions,
which diverge on `ℤ⁴` and which no kernel of positive degree reads; they are set to `0`. The seeds are
symmetrised, so the recursion is the heat flow of the polynomials for every seed.
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ} {Fi Co : Type}

/-! ## Kernels on mixed slots -/

/-- A slot: a fine (`Sum.inl`) or coarse (`Sum.inr`) link, and the index `α` of a basis element of the
Lie algebra. -/
abbrev MSlot (Fi Co : Type) (N : ℕ) : Type := (Fi ⊕ Co) × LieIdx N

/-- A kernel of degree `d` on mixed slots, by its coordinates. -/
abbrev MKern (Fi Co : Type) (N d : ℕ) : Type := (Fin d → MSlot Fi Co N) → ℝ

/-- A kernel of degree `d` on coarse slots only (the outputs, after `S_J`). -/
abbrev CKern (Co : Type) (N d : ℕ) : Type := (Fin d → Co × LieIdx N) → ℝ

/-- The two first slots of a kernel of degree `d + 2` are the fine slots `(x,α)`, `(y,α)`. -/
def traceArg {d : ℕ} (t : Fi × Fi × LieIdx N) (s : Fin d → MSlot Fi Co N) : Fin (d + 2) → MSlot Fi Co N :=
  Fin.cons (Sum.inl t.1, t.2.2) (Fin.cons (Sum.inl t.2.1, t.2.2) s)

/-- The contraction `tr_Γ F(e) = Σ_{x,y fine} Σ_α Γ(x,y) F(x,y,e)[u_α,u_α,-]`, from degree
`d + 2` to degree `d`. A `tsum`; it is the design's contraction when the sum converges absolutely
(`MKern.TraceSummable`). -/
def MKern.trace (Γ : Fi → Fi → ℝ) {d : ℕ} (F : MKern Fi Co N (d + 2)) : MKern Fi Co N d := fun s =>
  ∑' t : Fi × Fi × LieIdx N, Γ t.1 t.2.1 * F (traceArg t s)

/-- The contraction of `F` is absolutely summable at the output slots `s`. -/
def MKern.TraceSummable (Γ : Fi → Fi → ℝ) {d : ℕ} (F : MKern Fi Co N (d + 2))
    (s : Fin d → MSlot Fi Co N) : Prop :=
  Summable fun t : Fi × Fi × LieIdx N => |Γ t.1 t.2.1 * F (traceArg t s)|

/-- The first `p` of `d = p + p'` output slots. -/
def splitL {p p' d : ℕ} (h : p + p' = d) (s : Fin d → MSlot Fi Co N) : Fin p → MSlot Fi Co N :=
  fun i => s (Fin.cast h (Fin.castAdd p' i))

/-- The last `p'` of `d = p + p'` output slots. -/
def splitR {p p' d : ℕ} (h : p + p' = d) (s : Fin d → MSlot Fi Co N) : Fin p' → MSlot Fi Co N :=
  fun i => s (Fin.cast h (Fin.natAdd p i))

/-- The summand of `join_Γ(F,G)` at the fine slots `(x,α)`, `(y,α)`. -/
def joinTerm (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1))
    (G : MKern Fi Co N (p' + 1)) (s : Fin d → MSlot Fi Co N) (t : Fi × Fi × LieIdx N) : ℝ :=
  Γ t.1 t.2.1 * F (Fin.cons (Sum.inl t.1, t.2.2) (splitL h s)) *
    G (Fin.cons (Sum.inl t.2.1, t.2.2) (splitR h s))

/-- `join_Γ(F,G)`: one specified fine slot in each kernel (the first), contracted with
`Γ`, the product of the evaluations, and the remaining slots of `F` and then of `G` as output (degree
`p + p' = d`). A `tsum`; the design's object when `MKern.JoinSummable` holds. -/
def MKern.join (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1))
    (G : MKern Fi Co N (p' + 1)) : MKern Fi Co N d := fun s =>
  ∑' t : Fi × Fi × LieIdx N, joinTerm Γ h F G s t

/-- The sum of `join_Γ(F,G)` converges absolutely at the output slots `s`. -/
def MKern.JoinSummable (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1))
    (G : MKern Fi Co N (p' + 1)) (s : Fin d → MSlot Fi Co N) : Prop :=
  Summable fun t : Fi × Fi × LieIdx N => |joinTerm Γ h F G s t|

/-- `Sym F`, the average over the permutations of the slots. -/
def MKern.sym {d : ℕ} (F : MKern Fi Co N d) : MKern Fi Co N d := fun s =>
  (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), F (s ∘ σ)

/-- `𝓛F = (d+2)(d+1)/2 · tr_Γ F` for `F` of degree `d + 2` (`𝓛F = d(d-1)/2 tr_Γ F` for
degree `d`; it is `Δ_Γ/2` on polynomials). -/
def MKern.lap (Γ : Fi → Fi → ℝ) {d : ℕ} (F : MKern Fi Co N (d + 2)) : MKern Fi Co N d := fun s =>
  (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) * F.trace Γ s

/-- `𝓑(F,G) = (p+1)(p'+1) · Sym join_Γ(F,G)` for `F` of degree `p + 1` and `G` of degree `p' + 1`
(it is `⟨∇_A F, Γ ∇_A G⟩` on polynomials). -/
def MKern.bilin (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1))
    (G : MKern Fi Co N (p' + 1)) : MKern Fi Co N d := fun s =>
  (((p : ℝ) + 1) * ((p' : ℝ) + 1)) * (MKern.join Γ h F G).sym s

/-! ## The recursion -/

/-- The quadratic term of (1) for `U_{j,k+1,d}`: `Σ 𝓑(U_{i,a,p+1}, U_{j-i,k-a,d-p+1})` over
`1 ≤ i < j`, `0 ≤ a ≤ k`, `0 ≤ p ≤ d`, i.e. over `i + i' = j`, `a + a' = k`, `(p+1) + (p'+1) = d + 2`
with `i, i', p+1, p'+1 ≥ 1`. The kernels `U_{i,·,·}`, `i < j`, are given by `prev`. -/
def heatQuad (Γ : Fi → Fi → ℝ) (j : ℕ) (prev : (i : ℕ) → i < j → ℕ → (d : ℕ) → MKern Fi Co N d)
    (k d : ℕ) : MKern Fi Co N d := fun s =>
  ∑ i : Fin j, ∑ a : Fin (k + 1), ∑ p : Fin (d + 1),
    if hi : 1 ≤ (i : ℕ) then
      MKern.bilin Γ (p := p) (p' := d - p) (by omega)
        (prev i i.isLt a (p + 1)) (prev (j - i) (by omega) (k - a) (d - p + 1)) s
    else 0

/-- The recursion (1) in `k` for a fixed weight `j`, given the kernels of smaller weight:
`U_{j,0,d} = Sym Y_{j,d}` and `U_{j,k+1,d} = (k+1)⁻¹ (𝓛U_{j,k,d+2} - ½ heatQuad)`, in the positive
degrees `d ≥ 1` only; the kernels of degree `0` are set to `0` (they are vacuum
contractions, which diverge on `ℤ⁴`, and no kernel of positive degree reads them: `𝓛` reads the degree
`d + 2` and `𝓑` the degrees `p + 1`, `p' + 1`). The seeds are symmetrised (`MKern.sym`), so every kernel of the
recursion is symmetric and the contraction of the first two slots in `𝓛` and of the first slot in `𝓑` is
the Laplacian and the gradient pairing of the polynomial for every seed. -/
def heatStep (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j : ℕ)
    (prev : (i : ℕ) → i < j → ℕ → (d : ℕ) → MKern Fi Co N d) : ℕ → (d : ℕ) → MKern Fi Co N d
  | 0 => fun d => if d = 0 then 0 else (Y j d).sym
  | k + 1 => fun d s => if d = 0 then 0 else
      ((k : ℝ) + 1)⁻¹ * (MKern.lap Γ (heatStep Γ Y j prev k (d + 2)) s - 2⁻¹ * heatQuad Γ j prev k d s)

/-- **The kernels `U_{j,k,d}` of the heat recursion** (1) for the seeds `Y j d = Y_{j,d}`
(`heatSeed`), by strong recursion on the weight `j`. Only `j ≥ 1` and `d ≥ 1` are used; the kernels of
degree `0` are `0` (`heatStep`). -/
def heatU (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) : ℕ → ℕ → (d : ℕ) → MKern Fi Co N d
  | j => heatStep Γ Y j (fun i _ => heatU Γ Y i)
termination_by j => j

/-- **The degree and parity bound of the seeds** ((e.vertices) 08:91-93; see
below): a seed `Y_{j,d}` of weight `j ≥ 1` vanishes unless `d ≤ j + 2` and `d ≡ j mod 2` (weight `0`
is unused, and the invariant below can fail there). Under it, for the weights `j ≥ 1`, every nonzero
`U_{j,k,d}` has `d ≤ j + 2`, `d + 2k ≤ 3j` and `d ≡ j mod 2` (DES8A F1, a statement), so the time sum
`k ≤ ⌊3j/2⌋` of `heatOut` is the whole sum; without it the truncation loses terms (for example, the
seed `Y_{1,5} = A⁵` with unit covariance has a nonzero linear term at `k = 2 > ⌊3/2⌋`). It is part of the
interface of `heatOut` and `heatP` for arbitrary seeds; the seeds `heatSeed` of the paper satisfy it
(tests/ProbePDEFR3.lean), so the instances `seedZ`, `seedT` of `S8` do. -/
def HeatSeedDeg (Y : ℕ → (d : ℕ) → MKern Fi Co N d) : Prop :=
  ∀ j, 1 ≤ j → ∀ d, (j + 2 < d ∨ (j + 2 - d) % 2 ≠ 0) → Y j d = 0

/-! ## Substitution and outputs -/

variable [DecidableEq Co]

/-- The slot kernel of `S_J`: `S(x,c) = J(x,c)` for a fine slot `x` and `S(c',c) = 1_{c'=c}` for a coarse
slot. -/
def slotS (J : Fi → Co → ℝ) : Fi ⊕ Co → Co → ℝ
  | Sum.inl x, c => J x c
  | Sum.inr c', c => if c' = c then 1 else 0

/-- The summand of `S_J F` at the output slots `s` and the input links `e`. -/
def substTerm (J : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) (s : Fin d → Co × LieIdx N)
    (e : Fin d → Fi ⊕ Co) : ℝ :=
  (∏ i, slotS J (e i) (s i).1) * F (fun i => (e i, (s i).2))

/-- `S_J F`, the kernel of `B ↦ F(JB, B)`: every slot is composed with `S`. A `tsum`; the
design's object when `MKern.SubstSummable` holds. -/
def MKern.substJ (J : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) : CKern Co N d := fun s =>
  ∑' e : Fin d → Fi ⊕ Co, substTerm J F s e

/-- The sum of `S_J F` converges absolutely at `s`. -/
def MKern.SubstSummable (J : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) (s : Fin d → Co × LieIdx N) :
    Prop :=
  Summable fun e : Fin d → Fi ⊕ Co => |substTerm J F s e|

/-- The largest index `k` of the sum over the time index for the weight `j`: `⌊3j/2⌋` (DES8A). -/
def heatKmax (j : ℕ) : ℕ := 3 * j / 2

/-- `G'` of weight `j` and degree `d`: `d! Σ_{k ≤ ⌊3j/2⌋} S_J U_{j,k,d}`. For `d ≥ 1`,
`j ≥ 1`, `d ≤ j + 2`, `d ≡ j mod 2` it is the paper's `G'_{h,d}` with `d + 2h = j + 2` ((e.output)
08:104-109; the remaining cases are `G'_{0,2} = K'` and `G'_{0,1} = 0`, which the paper sets by
convention), for seeds with the degree and parity bound (`HeatSeedDeg`, under which the time sum is
complete) and under `HeatConv` (absolute convergence); statements assert both. -/
def heatOut (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j d : ℕ) :
    CKern Co N d := fun s =>
  (d.factorial : ℝ) * ∑ k ∈ Finset.range (heatKmax j + 1), (heatU Γ Y j k d).substJ J s

/-- The value `F[B^d] = Σ_{c,α} F(c,α) Π_i ⟨u_{α_i}, B_{c_i}⟩` of a coarse kernel at a finitely
supported coarse field (kernels without factorial). -/
def CKern.evalFin {d : ℕ} (F : CKern Co N d) (B : Co →₀ Lie N) : ℝ :=
  ∑ c ∈ Fintype.piFinset (fun _ : Fin d => B.support), ∑ α : Fin d → LieIdx N,
    F (fun i => (c i, α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (B (c i))

/-- `P_j(B) = Σ_{d+2h=j+2, d≥1} G'_{h,d}[B^d]/d!` ((e.output) 08:104-109) for a finitely
supported coarse field: the sum over the degrees `1 ≤ d ≤ j + 2` with `d ≡ j mod 2`. The paper's `P_j` for
`j ≥ 1` (08:97, 08:107), under `HeatSeedDeg` and `HeatConv` (as `heatOut`): at `j = 0`
this is not `P_0 = ½⟨B,K'B⟩`, which the instances `PZ`, `PT` of `S8` set by the convention of 03:68. -/
def heatP (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j : ℕ)
    (B : Co →₀ Lie N) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0),
    (d.factorial : ℝ)⁻¹ * (heatOut Γ J Y j d).evalFin B

/-- **Absolute convergence of the recursion up to the weight `n`** (DES8A F6, F8f): for every weight
`1 ≤ j ≤ n`, time `k ≤ ⌊3j/2⌋` and **positive** degree `d ≥ 1`, every contraction, join and substitution
which enters `U_{j,k,d}` and `G'` converges absolutely (the degree `0` is never read, `heatStep`:
the vacuum contraction of degree `0` diverges on `ℤ⁴`). Under it `heatU`, `heatOut`, `heatP` are
the design's objects (no `tsum` default is used), the latter two for seeds with `HeatSeedDeg`; on a torus
it holds trivially. -/
def HeatConv (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (n : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → ∀ k ≤ heatKmax j, ∀ d, 1 ≤ d →
    (∀ s, (heatU Γ Y j k (d + 2)).TraceSummable Γ s) ∧
    (∀ s, (heatU Γ Y j k d).SubstSummable J s) ∧
    ∀ i, 1 ≤ i → i < j → ∀ a ≤ k, ∀ (p : Fin (d + 1)) s,
      MKern.JoinSummable Γ (p := p) (p' := d - p) (d := d) (by omega)
        (heatU Γ Y i a (p + 1)) (heatU Γ Y (j - i) (k - a) (d - p + 1)) s

/-! ## The seeds `Y_{j,d}` -/

variable [DecidableEq Fi]

/-- The kernel of degree `d` of the Taylor polynomial at `0` of a function `g` of the mixed field:
`(1/d!) D^d g(0)[δ_{e_1}u_{α_1}, …, δ_{e_d}u_{α_d}]`, computed as the mixed partial derivative
`∂_{t_1}⋯∂_{t_d}` at `0` of `t ↦ g(Σ_i t_i δ_{e_i}u_{α_i})` (as M1 `dirDeriv`). It is the paper's
coefficient when `g` is `d` times differentiable at `0` along these directions. -/
def taylorKernel (g : (Fi ⊕ Co → Lie N) → ℝ) (d : ℕ) : MKern Fi Co N d := fun s =>
  (d.factorial : ℝ)⁻¹ *
    iteratedFDeriv ℝ d (fun t : Fin d → ℝ => g (∑ i, t i • Pi.single (s i).1 (lieBasis N (s i).2))) 0
      (fun i => Pi.single i 1)

/-- A kernel on fine slots only, as a mixed kernel which vanishes if a slot is coarse. -/
def fineSlots {d : ℕ} (F : (Fin d → Fi × LieIdx N) → ℝ) : MKern Fi Co N d := fun s =>
  if h : ∀ i, (s i).1.isLeft = true then F (fun i => ((s i).1.getLeft (h i), (s i).2)) else 0

/-- **The seeds `Y_{j,d}`** ((e.vertices) 08:91-93 with `G_{h,l}` in place of `D^lW_h(1)`,
08:170): the homogeneous part of degree `d` of
`Y_j = Y̊_j + Σ_{0≤h≤min(q,j/2)} G_{h,l}[A^l]/l!`, `l = j + 2 - 2h`, where `Y̊_j` is the coefficient of
`s^j` of `s^{-2} Σ_f g_f(sX) - Σ_{x fine} lu(sA_x)`:
* `g f` is the function `X ↦ ρ(exp(B_f) Q_f(exp A)⁻¹)` of the mixed field `X = (A,B)` for the coarse link
  `f`; its part of degree `j + 2` contributes to `Y_{j,j+2}`;
* `lu = -log υ`, `υ` the density of Haar measure in exponential coordinates with `υ(0) = 1`; its part of
  degree `j` contributes to `Y_{j,j}`;
* `G h l` is the coordinate kernel of the input form `G_{h,l}` (`2 ≤ l`, `h ≤ q`) on fine slots.
The sums over `f` and `x` are `tsum`s with, at fixed slots, only finitely many nonzero terms when each
`g f` depends on finitely many components near `f` (part (iii) of Axiom a.average). -/
def heatSeed (q : ℕ) (g : Co → (Fi ⊕ Co → Lie N) → ℝ) (lu : Lie N → ℝ)
    (G : ℕ → (l : ℕ) → (Fin l → Fi × LieIdx N) → ℝ) (j d : ℕ) : MKern Fi Co N d := fun s =>
  (if d = j + 2 then ∑' f : Co, taylorKernel (g f) d s else 0) +
  (if d = j then ∑' x : Fi, taylorKernel (fun X => lu (X (Sum.inl x))) d s else 0) +
  (if 2 ≤ d ∧ d ≤ j + 2 ∧ (j + 2 - d) % 2 = 0 ∧ (j + 2 - d) / 2 ≤ q then
    (d.factorial : ℝ)⁻¹ * fineSlots (Co := Co) (G ((j + 2 - d) / 2) d) s else 0)

/-- The sums over the coarse links `f` and the fine links `x` in the seeds `Y_{j,d}`, `1 ≤ j ≤ n`, `d ≥ 1`,
converge absolutely at every slot; on `ℤ⁴` this follows from the
locality of `Q_f` near the flat field (part (iii) of Axiom a.average) and from the chart `υ` acting link by
link; on a torus the sums are finite. Only under it, and when each `g f` and `lu` are `d` times
differentiable at `0`, is `heatSeed` the paper's `Y_{j,d}`. -/
def HeatSeedConv (g : Co → (Fi ⊕ Co → Lie N) → ℝ) (lu : Lie N → ℝ) (n : ℕ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ n + 2 → ∀ s : Fin d → MSlot Fi Co N,
    Summable (fun f : Co => |taylorKernel (g f) d s|) ∧
      Summable fun x : Fi => |taylorKernel (fun X => lu (X (Sum.inl x))) d s|

end YMFlow
