module

public import YMFlow.Paper.Defs.S8
public import YMFlow.Paper.Defs.S6

/-!
# Objects of Section 11 (first layer)

The paper, sections/11-coefficients.tex. Defined here:
* the uniform magnetic field `U^{(t)}`, `A^{(1)}` (11:13-17), the gauge transformations `g_u` and the
  inversion (11:19-24), the field `Ũ^{(t)} = g_∘U^{(t/b²)}` and `Ã^{(1)}` (11:32-37), `γ_u` (11:39);
* densities (e.densitydecay), the coefficients `[t^n] 𝔣(U^{(t)})`, the quadratic form `K_𝔣` (11:44-53) as a
  full form of degree two (`densityForm`), its full Fourier symbol and the hypothesis of l.fieldmaxwell
  (11:54), and its scalar specialization (`densityKern`), `W° = Σ_X a_X` and its derivatives
  (11:55-56);
* kernels, `t`-kernels, their product modulo `t³` and adjoint, covariant `t`-kernels, their symbols, the
  trace `Tr`, the brackets `{·,·}_1`, `{·,·}_2` of (e.moyal), `Θ_u` (11:102-113, 11:114-144), in coordinates:
  the spaces `E` are coordinate spaces `ι → ℝ` with an antisymmetric matrix for `ad_X`;
* the `t`-kernel of a family of operators on fine fields regarded as functions on the coarse lattice
  (11:166-168), and the second derivatives of a local action at a field (`𝒦̃`, `𝒦`, 11:162-164);
* the critical point `U_*(V)` of l.criticalfield (i) as a predicate (11:180, "exactly one critical point"):
  `IsCriticalZ` (in the region of integration) and the general critical point `IsStationaryZ`.
The holomorphic functional calculus `f(𝒪)` (11:133-137), `𝔧` (11:138-141), `𝒞`, `𝒥`, `F_0`, `F_1`, `𝔡`, `𝔈`
and the maps of l.changevariables are not defined here.
In the paper the coordinates are `x_1, …, x_4` and the directions `e_1, …, e_4`; in Lean `Dir = Fin 4`,
so `x_1 = x 0`, `x_2 = x 1`, `e_2 = unit 1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The uniform magnetic field -/

/-- `U^{(t)}` (11:13-15): `U^{(t)}_{(x,2)} = exp(t x_1 X)` and `U^{(t)}_{(x,i)} = 1` for `i ≠ 2`, for a
fixed `X` with `|X| = 1`. -/
def magField (X : Lie N) (t : ℝ) : Field ℤ (SU N) := fun e =>
  if e.2 = 1 then expSU ((t * (e.1 0 : ℝ)) • X) else 1

/-- `A^{(1)}` (11:16): `A^{(1)}_{(x,2)} = x_1 X`, the other components zero; `U^{(t)} = exp(tA^{(1)})`. -/
def magA1 (X : Lie N) : Field ℤ (Lie N) := fun e => if e.2 = 1 then (e.1 0 : ℝ) • X else 0

/-- `g_u(x) = exp(-t u_1 x_2 X)` (11:19). -/
def magGauge (X : Lie N) (t : ℝ) (u : Pt ℤ) : Gauge ℤ N := fun x => expSU ((-(t * (u 0 : ℝ) * (x 1 : ℝ))) • X)

/-- The inversion `(ιU)_{(x,i)} = U_{(-x-e_i,i)}⁻¹` (11:19). -/
def inversionZ (U : Field ℤ (SU N)) : Field ℤ (SU N) := fun e => (U (-e.1 - unit e.2, e.2))⁻¹

/-- The cell base `b⌊x/b⌋` of a point of `ℤ⁴` (Euclidean division). -/
def cellBaseZ (b : ℕ) (x : Pt ℤ) : Pt ℤ := fun α => (b : ℤ) * (x α / (b : ℤ))

/-- The offset `x - b⌊x/b⌋ ∈ {0,…,b-1}⁴`. -/
def cellOffZ (b : ℕ) (x : Pt ℤ) : Pt ℤ := fun α => x α % (b : ℤ)

/-- The gauge transformation `x ↦ U(π_x)`, the product of `U` along the path of the tree in the cell of
`x` from its base point (M1 `pathProd`, the tree of M1 `inTree`, whose links join points of one cell, as
required at 11:30); it is one on `bℤ⁴`. -/
def cellTreeGaugeZ (b : ℕ) (U : Field ℤ (SU N)) : Gauge ℤ N := fun x =>
  pathProd U (cellBaseZ b x) (cellOffZ b x)

/-- `Ũ^{(t)} = g_∘ U^{(t/b²)}` (11:32-35): the transform by the gauge transformation which is one on `bℤ⁴`
and makes the field one on `𝒯`. -/
def magTilde (b : ℕ) (X : Lie N) (t : ℝ) : Field ℤ (SU N) :=
  gaugeAct (cellTreeGaugeZ b (magField X (t / (b : ℝ) ^ 2))) (magField X (t / (b : ℝ) ^ 2))

/-- `Ã^{(1)}` (11:35): `Ũ^{(t)} = exp(tÃ^{(1)})` link by link, so `Ã^{(1)}_e` is the derivative at `t = 0`
of `log Ũ^{(t)}_e` (M1 `logSU`, the principal logarithm near one). -/
def magTildeA1 (b : ℕ) (X : Lie N) : Field ℤ (Lie N) := fun e =>
  deriv (fun t => logSU (magTilde b X t e)) 0

/-- `γ_u` (11:39): `exp(-t u_1 y_2 X)` on the cell `by + {0,…,b-1}⁴`. -/
def magGammaGauge (b : ℕ) (X : Lie N) (t : ℝ) (u : Pt ℤ) : Gauge ℤ N := fun x =>
  expSU ((-(t * (u 0 : ℝ) * ((x 1 / (b : ℤ) : ℤ) : ℝ))) • X)

/-! ## Densities -/

/-- **A density** (11:44-48): symmetric forms `𝔣_l` of degree `l ≥ 1` with
`Σ_{e_1,…,e_l} exp(c' diam{0,e_1,…,e_l}) |𝔣_l(e_1,…,e_l)| < ∞` for some `c' > 0` (the position of a link
is its initial point; `0` is represented by the link `(0, e_1)`). -/
def IsDensity (f : (l : ℕ) → Form N l) : Prop :=
  ∀ l, 1 ≤ l → (f l).IsSymm ∧ ∃ c' : ℝ, 0 < c' ∧
    Summable fun es : Fin l → Link ℤ =>
      Real.exp (c' * tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (l + 1) → Link ℤ)) * ‖f l es‖

/-- `[t^n] 𝔣(U^{(t)})` (11:49-51): the coefficient `𝔣_n(A^{(1)},…,A^{(1)})/n!` of the formal power series
`Σ_{l≥1} (t^l/l!) 𝔣_l(A^{(1)},…)`; zero for `n = 0`. A `tsum`, absolutely convergent for a density since
`A^{(1)}` grows linearly (11:49). -/
def densityCoeff (X : Lie N) (f : (l : ℕ) → Form N l) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n.factorial : ℝ)⁻¹ * ∑' es : Fin n → Link ℤ, f n es (fun i => magA1 X (es i))

/-- The translate `e - x` of a link. -/
def Link.shiftBy (x : Pt ℤ) (e : Link ℤ) : Link ℤ := (e.1 - x, e.2)

/-- **The quadratic form `K_𝔣` of a density as a full form of degree two** (11:52, "its quadratic form is
$K_{\mathfrak f}(A,A)=\sum_x\mathfrak f_2(\theta_xA,\theta_xA)$"): the bilinear
block `K_𝔣(e,e') = Σ_x 𝔣_2(e - x, e' - x)` of the Lie algebra at every pair of links (the sum over the
translates on multilinear blocks), with all colour components, so that l.fieldmaxwell applies also to
densities which are not invariant under the constant conjugations. A `tsum` of bilinear maps; the pairs
`(e - x, e' - x)` are distinct for distinct `x`, so for a density (`IsDensity`, (e.densitydecay)) it
converges absolutely in norm, and only then is this the paper's `K_𝔣`. Its scalar specialization is
`densityKern`. -/
def densityForm (f : (l : ℕ) → Form N l) : Form N 2 := fun es =>
  ∑' x : Pt ℤ, f 2 (fun i => (es i).shiftBy x)

/-- **The full Fourier symbol** `F̂(k)` of a form of degree two (11:54, 11:66-68, "$\langle X,\hat
K_{\mathfrak f}(k_1e_1)_{22}X\rangle$"; the convention of 06:19 and M1 `Kern.symbolK`, on every colour
component): the complex matrix on the pairs `(i, α)` of a direction and an index of the orthonormal basis
`u_α` of the Lie algebra (M1 `lieBasis`) with the entries `Σ_z F((0,i),(z,i'))[u_α, u_{α'}] e^{ik·z}`. For
`F = densityForm f` it is `K̂_𝔣(k)`, and `⟨X, K̂_𝔣(k)_{22} X⟩` is its block `(2,2)` read in the coordinates of
`X`. A `tsum`; it converges absolutely when the rows are summable (`Form.HasMaxwellFull`). -/
def Form.symbolMat (F : Form N 2) (k : Dir → ℝ) : Matrix (Dir × LieIdx N) (Dir × LieIdx N) ℂ :=
  Matrix.of fun p q => ∑' z : Pt ℤ,
    ((F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2] : ℝ) : ℂ) * ewave k z

/-- `K̂_0(k)` acting in the same way on each colour component (11:54; Core `symbolK0`): the matrix
`K̂_0(k)_{ii'} δ_{αα'}` on the pairs `(i, α)` (the basis `u_α` is orthonormal). -/
def symbolK0Full (N : ℕ) (k : Dir → ℝ) : Matrix (Dir × LieIdx N) (Dir × LieIdx N) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then symbolK0 k p.1 q.1 else 0

/-- **The hypothesis of l.fieldmaxwell on the symbol** (11:54, "Suppose that there are numbers $\pi$
and~$C'$ with $|\hat K_{\mathfrak f}(k)-\pi\hat K_0(k)|\le C'|k|^3$") for a form `F` of degree two, in
the application `F = densityForm f`: the rows `z ↦ F((0,i),(z,i'))[u_α,u_{α'}]` are absolutely summable (so
`symbolMat` is a convergent series, not a `tsum` default), and `|F̂(k) - π K̂_0(k)| ≤ C'|k|³` for every
real `k` (`symbolK0Full`), with the Euclidean `|k|` (M1 `kEuc`) and `|·|` the largest entry, as in M1
`Kern.HasMaxwell` (the paper does not fix the norm; all norms of these finite matrices are equivalent).
The colour blocks need not be multiples of the identity; when `𝔣_2` is invariant under the constant
conjugations (`IsConjInvDensity`) every block of `densityForm f` is `densityKern f` times the inner product,
and then the condition for `densityForm f` is `(densityKern f).HasMaxwell π` (a statement). -/
def Form.HasMaxwellFull (F : Form N 2) (π : ℝ) : Prop :=
  (∀ p q : Dir × LieIdx N, Summable fun z : Pt ℤ =>
    |F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2]|) ∧
  ∃ C : ℝ, ∀ k : Dir → ℝ,
    ‖(fun p q => (F.symbolMat k - (π : ℂ) • symbolK0Full N k) p q :
      Dir × LieIdx N → Dir × LieIdx N → ℂ)‖ ≤ C * kEuc k ^ 3

/-- The quadratic form `K_𝔣(A,A) = Σ_x 𝔣_2(θ_xA, θ_xA)` (11:52) as a scalar kernel (Core `scalarPart`, the
same on each component): `K_𝔣(e,e') = scalarPart (Σ_x 𝔣_2(e - x, e' - x))`, the scalar specialization of the
full form `densityForm`. It is the paper's `K_𝔣` only when `𝔣_2` is
invariant under the constant conjugations (`IsConjInvDensity`, which is `Form.ConjInv (f 2)` of `S6`;
the condition): then every block of `densityForm f` is a multiple of the inner product (an invariant
bilinear form of the simple Lie algebra), and for a density `densityKern f e e'` is that multiple. Without
it the colour average loses `⟨X, K̂_𝔣(k)_{22}X⟩` (11:66-73), and l.fieldmaxwell uses `densityForm` and
`Form.HasMaxwellFull`. Every statement which uses `densityKern` asserts `IsConjInvDensity` (the densities
`𝔡`, `𝔢` and `W°` of the paper are gauge invariant, hence conjugation invariant). -/
def densityKern (f : (l : ℕ) → Form N l) : Kern :=
  scalarPart fun e e' X Y => ∑' x : Pt ℤ, f 2 ![e.shiftBy x, e'.shiftBy x] ![X, Y]

/-- The form `𝔣_2` of a density is invariant under the constant conjugations `Ad V ⊗ Ad V`, `V ∈ SU(N)`
(M1 `adSU`): the condition under which `densityKern` is the paper's `K_𝔣`. It is
`Form.ConjInv (f 2)` of `S6` (tests/ProbePDEFR3.lean). -/
def IsConjInvDensity (f : (l : ℕ) → Form N l) : Prop :=
  ∀ (V : SU N) (es : Fin 2 → Link ℤ) (Xs : Fin 2 → Lie N), f 2 es (fun i => adSU V (Xs i)) = f 2 es Xs

/-- The forms `D^lW°(1)` of `W° = Σ_X a_X` (11:55-56; M1 `derivForm` term by term). A `tsum` over the
finite sets of links, absolutely convergent by part (i) of d.admissible. -/
def Wcirc.form {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (l : ℕ) : Form N l := fun es =>
  ∑' X : Finset (Link ℤ), derivForm (W.a X) X l es

/-- The value `W°(U) = Σ_X a_X(U)` (11:55). -/
def Wcirc {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (U : Field ℤ (SU N)) : ℝ := ∑' X, W.a X U

/-! ## Kernels and `t`-kernels in coordinates -/

/-- A kernel from `E' = ι' → ℝ` to `E = ι → ℝ` on `ℤ⁴` (11:104): matrices `𝒪(y,y')`. -/
abbrev KernelM (ι ι' : Type) : Type := Pt ℤ → Pt ℤ → Matrix ι ι' ℝ

/-- The bound of a kernel (11:104): `|𝒪(y,y')| ≤ C(1+|y|+|y'|)^C exp(-c|y-y'|)`, entrywise. -/
def KernelM.IsKernel {ι ι' : Type} (O : KernelM ι ι') : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ y y' i j, |O y y' i j| ≤
    C * (1 + pdist y 0 + pdist y' 0 : ℝ) ^ C * Real.exp (-(c * pdist y y'))

/-- The composition of kernels, `(𝒪𝒪')(y,y'') = Σ_{y'} 𝒪(y,y')𝒪'(y',y'')`; absolutely convergent for
kernels (11:104). -/
def KernelM.comp {ι ι' ι'' : Type} [Fintype ι'] (O : KernelM ι ι') (O' : KernelM ι' ι'') : KernelM ι ι'' :=
  fun y y'' => ∑' y', O y y' * O' y' y''

/-- A `t`-kernel (11:106): the coefficients `𝒪^{[0]}, 𝒪^{[1]}, 𝒪^{[2]}` of `t^0, t^1, t^2`. -/
abbrev TKernel (ι ι' : Type) : Type := Fin 3 → KernelM ι ι'

/-- The product of `t`-kernels modulo `t³` (11:106). -/
def TKernel.mul {ι ι' ι'' : Type} [Fintype ι'] (O : TKernel ι ι') (O' : TKernel ι' ι'') : TKernel ι ι'' :=
  fun n y y'' => ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then (O a).comp (O' b) y y'' else 0

/-- The adjoint `𝒪*(y,y') = 𝒪(y',y)ᵀ` (11:146-160). -/
def TKernel.adj {ι ι' : Type} (O : TKernel ι ι') : TKernel ι' ι := fun n y y' => (O n y' y).transpose

/-- `ad_X` on maps from `E'` to `E`: `M ↦ ad_E M - M ad_{E'}` (the coefficients of a covariant `t`-kernel
commute with `ad_X`, 11:108). -/
def adOp {ι ι' : Type} [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ)
    (M : Matrix ι ι' ℝ) : Matrix ι ι' ℝ := adE * M - M * adE'

/-- The coefficient of `t^n` of `exp(t w ad_X)(𝒪_{z,0} + t𝒪_{z,1} + t²𝒪_{z,2})` with
`w = (y_1 + z_1/2) z_2` (11:108-110): `Σ_{a+b=n} (w^a/a!) ad_E^a 𝒪_{z,b}`, the exponential acting on the
target `E` by **left multiplication** (a composition of linear maps; the commutator `adOp`
annihilates the intertwining coefficients, so it must not be iterated here). Since `𝒪_{z,b}` intertwines
`ad_{E'}` and `ad_E`, left multiplication by `ad_E` is right multiplication by `ad_{E'}`. -/
def covCoeff {ι ι' : Type} [Fintype ι] (adE : Matrix ι ι ℝ)
    (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ) (y z : Pt ℤ) (n : Fin 3) : Matrix ι ι' ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then
    ((((y 0 : ℝ) + (z 0 : ℝ) / 2) * (z 1 : ℝ)) ^ (a : ℕ) / (a : ℕ).factorial) •
      (fun M : Matrix ι ι' ℝ => adE * M)^[a] (Oz z b)
  else 0

/-- **A covariant `t`-kernel with the coefficients `𝒪_{z,n}`** (11:108-110): the `𝒪_{z,n}` commute with
`ad_X` (they intertwine `ad_{E'}` and `ad_E`: `adOp = 0`), decay exponentially in `z`, and `𝒪(y,y+z)` is the
Taylor polynomial of degree two of `exp(t(y_1+z_1/2)z_2 ad_X)(𝒪_{z,0}+t𝒪_{z,1}+t²𝒪_{z,2})` (`covCoeff`). -/
def TKernel.IsCovariantWith {ι ι' : Type} [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ)
    (adE' : Matrix ι' ι' ℝ) (O : TKernel ι ι') (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ) : Prop :=
  (∀ z n, adOp adE adE' (Oz z n) = 0) ∧
  (∃ c C : ℝ, 0 < c ∧ ∀ z n i j, |Oz z n i j| ≤ C * Real.exp (-(c * pdist z 0))) ∧
  ∀ y z n, O n y (y + z) = covCoeff adE Oz y z n

/-- The symbol `𝒪̂_n(k) = Σ_z 𝒪_{z,n} e^{ik·z}` (11:111; M1 `ewave`). -/
def tSymbol {ι ι' : Type} (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ) (n : Fin 3) (k : Dir → ℝ) : Matrix ι ι' ℂ :=
  fun i j => ∑' z, ((Oz z n i j : ℝ) : ℂ) * ewave k z

/-- `Tr 𝒪 = tr 𝒪(y,y)`, coefficient of `t^n` (l.covariant (ii), 11:128), at `y = 0` (it does not depend on
`y`, a statement). -/
def TKernel.Tr {ι : Type} [Fintype ι] (O : TKernel ι ι) (n : Fin 3) : ℝ := (O n 0 0).trace

/-- The partial derivative `∂_j f(k)` of a matrix-valued function of the momentum, entrywise. -/
def momDeriv {ι ι' : Type} (f : (Dir → ℝ) → Matrix ι ι' ℂ) (j : Dir) (k : Dir → ℝ) : Matrix ι ι' ℂ :=
  fun a b => deriv (fun s : ℝ => f (k + s • Pi.single j 1) a b) 0

/-- `ad_X` on complex matrices from `E''` to `E`, as a commutator (`ad_E M - M ad_{E''}`); it vanishes on the
symbols of covariant `t`-kernels. The brackets (e.moyal) use `adLeftC` instead. -/
def adOpC {ι ι'' : Type} [Fintype ι] [Fintype ι''] (adE : Matrix ι ι ℝ) (adE'' : Matrix ι'' ι'' ℝ)
    (M : Matrix ι ι'' ℂ) : Matrix ι ι'' ℂ := adE.map (↑) * M - M * adE''.map (↑)

/-- `ad_X` in the brackets (e.moyal): left multiplication of a complex matrix from `E''` to `E` by `ad_E`
(11:149-153: the exponents `exp(t(z_1z'_2 - z_2z'_1) ad_X/2)` act on the products `𝒪_z𝒪'_{z'}` from the
left). -/
def adLeftC {ι ι'' : Type} [Fintype ι] (adE : Matrix ι ι ℝ) (M : Matrix ι ι'' ℂ) : Matrix ι ι'' ℂ :=
  adE.map (↑) * M

/-- `{f,g}_1 = -½ ad_X(∂_1f ∂_2g - ∂_2f ∂_1g)` (e.moyal) (11:125), `ad_X` acting by left multiplication
(`adLeftC`). -/
def moyal1 {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ)
    (f : (Dir → ℝ) → Matrix ι ι' ℂ) (g : (Dir → ℝ) → Matrix ι' ι'' ℂ)
    (k : Dir → ℝ) : Matrix ι ι'' ℂ :=
  (-(1 / 2 : ℂ)) • adLeftC adE
    (momDeriv f 0 k * momDeriv g 1 k - momDeriv f 1 k * momDeriv g 0 k)

/-- `{f,g}_2 = ⅛ ad_X²(∂_1²f ∂_2²g + ∂_2²f ∂_1²g - 2 ∂_1∂_2f ∂_1∂_2g)` (e.moyal) (11:126), `ad_X²` acting by
left multiplication (`adLeftC` twice). -/
def moyal2 {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ)
    (f : (Dir → ℝ) → Matrix ι ι' ℂ) (g : (Dir → ℝ) → Matrix ι' ι'' ℂ)
    (k : Dir → ℝ) : Matrix ι ι'' ℂ :=
  (1 / 8 : ℂ) • adLeftC adE (adLeftC adE
    (momDeriv (momDeriv f 0) 0 k * momDeriv (momDeriv g 1) 1 k +
      momDeriv (momDeriv f 1) 1 k * momDeriv (momDeriv g 0) 0 k -
      2 • (momDeriv (momDeriv f 0) 1 k * momDeriv (momDeriv g 0) 1 k)))

/-! ## Operators on fine fields as `t`-kernels on the coarse lattice -/

/-- The coordinates of a fine field on one cell (11:166): an offset `r ∈ {0,…,b-1}⁴`, a direction and the
index of a basis element of the Lie algebra. -/
abbrev CellIdx (b N : ℕ) : Type := (Dir → Fin b) × Dir × LieIdx N

/-- The fine link `(by + r, i)` of the cell coordinate `(r, i, α)` at the coarse point `y`. -/
def CellIdx.link {b : ℕ} (y : Pt ℤ) (a : CellIdx b N) : Link ℤ :=
  (fun α => (b : ℤ) * y α + (a.1 α : ℤ), a.2.1)

/-- The `t`-kernel on the coarse lattice of a family `F t` of bilinear kernels on fine fields (11:166-168):
the coefficient of `t^n` of `F t (by + r, i) (by' + r', i') [u_α, u_{α'}]` (`taylorCoeff`). It is the
paper's `t`-kernel when the entries are twice differentiable in `t` with the bounds of 11:113. -/
def tKernelOf (b : ℕ) (F : ℝ → Link ℤ → Link ℤ → Lie N → Lie N → ℝ) : TKernel (CellIdx b N) (CellIdx b N) :=
  fun n y y' a a' => taylorCoeff n fun t => F t (a.link y) (a'.link y') (lieBasis N a.2.2) (lieBasis N a'.2.2)

/-- The second derivative of a local action `W = Σ_x Σ_X a_X ∘ θ_x` at a field `U` of `ℤ⁴`, in the
coordinates `exp(A)U` (11:162-164, `𝒦̃` at `Ũ^{(t)}`, `𝒦` at `U^{(t)}`):
`Σ_{(x,X)} ∂_{(e,X)}∂_{(e',Y)} a_X(θ_x(exp(A)U))` at `A = 0`, the sum over all translates (03:8-12, as the
Core's `LocalTerms.hessian` and M1 `coverForm`), with M1
`dirDeriv` (derivatives along `A ↦ A + Σ_i t_i(X_i at e_i)`, so the form is symmetric; M1's
`coverMixedDeriv` uses products of exponentials and differs by a bracket term when `e = e'`). Absolutely
convergent by part (i) of d.admissible; only then is this `tsum` the paper's form. -/
def actionHess {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (U : Field ℤ (SU N)) (e e' : Link ℤ)
    (X Y : Lie N) : ℝ :=
  ∑' p : Pt ℤ × Finset (Link ℤ),
    dirDeriv (fun A => W.a p.2 (translate p.1 (expMul A U))) 0 ![e, e'] ![X, Y]

/-! ## The critical field -/

/-- `Φ(U,V) - Φ(U₀,V)` for fields `U` finitely different from `U₀` on `ℤ⁴` (11:158): the difference of the
local action `W_{∞,0}` (`LocalTerms.diff`) and the sum over the coarse links of the differences of
`ρ(V_e Q_e(·)⁻¹)` (only finitely many are nonzero). -/
def PhiDiffZ (K : Construction N ε) (W0 : LocalAction N c Cj) (V : Field ℤ (SU N))
    (U₀ U : Field ℤ (SU N)) : ℝ :=
  W0.diff U₀ U + ∑' f : Link ℤ, (rho (V f * (K.q f.2 (translate (coarseZ K.b f.1) U))⁻¹) -
    rho (V f * (K.q f.2 (translate (coarseZ K.b f.1) U₀))⁻¹))

/-- The region of integration of (e.laplace) on `ℤ⁴` (11:180 and 11:234, "On~$\Z^4$ the construction is the
same, with bounded fields"; `InLaplaceRegionT` of `S11Crit` on a torus): the fine fields
which are one on `𝒯` (M1 `inTree`) and have `|U_e| ≤ c'` (Core `absSU`) on the other links. -/
def InLaplaceRegionZ (K : Construction N ε) (c' : ℝ) (U : Field ℤ (SU N)) : Prop :=
  (∀ e, inTree K.b e → U e = 1) ∧ ∀ e, ¬ inTree K.b e → absSU (U e) ≤ c'

/-- `U` is a **critical point** of `Φ(·,V)` on `ℤ⁴` among the fine fields which are one on `𝒯` (the free links,
11:160), in any region: `U` is one on `𝒯`, and for every free link `e` and every `X` the function
`s ↦ Φ(exp(s X 1_e) U, V) - Φ(U,V)` is differentiable at `s = 0` with derivative `0` (`HasDerivAt`, so that
non-differentiability does not count). This is the notion of l.criticalfield (iii)
(11:186, "the field `Ũ^{(t)}` is a critical point of `Φ(·,U^{(t)})`"), at fields which need not be small. -/
def IsStationaryZ (K : Construction N ε) (W0 : LocalAction N c Cj) (V U : Field ℤ (SU N)) : Prop :=
  (∀ e, inTree K.b e → U e = 1) ∧
  ∀ e, ¬ inTree K.b e → ∀ X : Lie N,
    HasDerivAt (fun s : ℝ => PhiDiffZ K W0 V U (expMul (s • atLink e X) U)) 0 0

/-- **`U = U_*(V)` on `ℤ⁴`** (l.criticalfield (i), 11:180, 11:206, 11:234): `U` is a critical point of `Φ(·,V)`
(`IsStationaryZ`) in the region of integration `|U_e| ≤ c'` (`InLaplaceRegionZ`). For a
small radius `c'` and `|V_e|` small the lemma says there is exactly one such `U`, so the predicate
determines `U_*(V)`; existence and uniqueness are the lemma. -/
def IsCriticalZ (K : Construction N ε) (W0 : LocalAction N c Cj) (c' : ℝ) (V U : Field ℤ (SU N)) : Prop :=
  InLaplaceRegionZ K c' U ∧ IsStationaryZ K W0 V U

end YMFlow
