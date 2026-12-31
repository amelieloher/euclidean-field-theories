module

public import YMFlow.Paper.Defs.S11Calc

/-!
# The operators of Section 11 at the uniform magnetic field

The paper, sections/11-coefficients.tex:158-321. Fine fields and functions are regarded as functions on
the coarse lattice whose value at `y` is their restriction to the cell `by + {0,…,b-1}⁴` (11:166); in
coordinates (the orthonormal basis `lieBasis` of the Lie algebra) the operators below are `t`-kernels
(`TKernel`) between the coordinate spaces of one cell:
* fine fields `CellIdx b N`, free fine fields `FreeIdx` (the links outside `𝒯`, 11:160), fine
  functions `FunIdx`, internal functions `IntIdx` (vanishing on `bℤ⁴`, 11:308), coarse fields
  `CellIdx 1 N`, coarse functions `FunIdx 1 N`.
Defined here: `I`, `I*` (11:160), `𝒦̃`, `𝒦`, `Q'`, `∇̃` (11:162-164), `∇^{(t)}` (11:111), the extension
`φ ↦ φ̄` and the restriction `ψ ↦ ψ(b·)` (11:168), `𝒞` and `𝒥` (11:170), `χ_B`, `𝒜`, `ℬ` (11:308-312), the
regulated energy `𝔈(𝒦♯,∇♯;η)` and `𝔈₂(η)` (11:292-297). The `t`-kernels of operators at fields given for
all `t` are their Taylor polynomials of degree two at `t = 0` (`tKernelGen`, `tKernelOf`); they are
the paper's operators for `|t| ≤ t₀`, where the paper defines them (l.image).
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Coordinates on one cell -/

/-- The coordinates of a fine function on one cell (11:166): an offset `r ∈ {0,…,b-1}⁴` and the index of a
basis element of the Lie algebra. For `b = 1` these are the coordinates of a coarse function. -/
abbrev FunIdx (b N : ℕ) : Type := (Dir → Fin b) × LieIdx N

/-- The fine point `by + r` of the coordinate `(r, α)` at the coarse point `y`. -/
def FunIdx.pt {b : ℕ} (y : Pt ℤ) (a : FunIdx b N) : Pt ℤ := fun α => (b : ℤ) * y α + (a.1 α : ℤ)

/-- The coordinates of a free fine field on one cell (11:160, the links outside `𝒯`): the coordinates
`(r, i, α)` whose link `(r, i)` is not in `𝒯` (M1 `inTree`, periodic under `bℤ⁴`). -/
abbrev FreeIdx (b N : ℕ) : Type := {a : CellIdx b N // ¬ inTree b (a.link 0)}

/-- The coordinates of an internal function on one cell (11:308, "We call a fine function internal if it
vanishes on `bℤ⁴`"): the offsets `r ≠ 0`. -/
abbrev IntIdx (b N : ℕ) : Type := {a : FunIdx b N // ∃ i, (a.1 i : ℕ) ≠ 0}

/-! ## Constant maps -/

/-- **`I`** (11:160): the injection of the fields on the free links into all fine fields, extending them by
zero (constant in `t`). -/
def injI (b N : ℕ) : TKernel (CellIdx b N) (FreeIdx b N) := fun n y y' a a' =>
  if n = 0 ∧ y = y' ∧ a = a'.1 then 1 else 0

/-- **`I*`** (11:160): the restriction of fine fields to the free links, the adjoint of `I`. -/
def injIstar (b N : ℕ) : TKernel (FreeIdx b N) (CellIdx b N) := (injI b N).adj

/-- The injection of the internal functions into the fine functions. -/
def injInt (b N : ℕ) : TKernel (FunIdx b N) (IntIdx b N) := fun n y y' a a' =>
  if n = 0 ∧ y = y' ∧ a = a'.1 then 1 else 0

/-- The extension `φ ↦ φ̄`, `φ̄(by+z) = φ(y)` for `z ∈ {0,…,b-1}⁴` (11:168), from coarse to fine functions. -/
def barExt (b N : ℕ) : TKernel (FunIdx b N) (FunIdx 1 N) := fun n y y' a a' =>
  if n = 0 ∧ y = y' ∧ a.2 = a'.2 then 1 else 0

/-- The restriction `ψ ↦ ψ(b·)` (11:168), from fine to coarse functions. -/
def restrB (b N : ℕ) : TKernel (FunIdx 1 N) (FunIdx b N) := fun n y y' a a' =>
  if n = 0 ∧ y = y' ∧ (∀ i, (a'.1 i : ℕ) = 0) ∧ a.2 = a'.2 then 1 else 0

/-- **`B ↦ χ_B`** (11:308): the internal function `χ_B(by+z) = b⁻¹ Σ_i z_i B_{(y,i)}`, from coarse fields to
internal functions. -/
def chiMap (b N : ℕ) : TKernel (IntIdx b N) (CellIdx 1 N) := fun n y y' a a' =>
  if n = 0 ∧ y = y' ∧ a.1.2 = a'.2.2 then ((a.1.1 a'.2.1 : ℕ) : ℝ) / b else 0

/-! ## Operators at the fields `Ũ^{(t)}` and `U^{(t)}` -/

/-- The covariant gradient at a field `U` of `ℤ⁴`, `(∇_Uφ)_{(x,i)} = Ad(U_{(x,i)})φ(x+e_i) - φ(x)` (11:111,
M1 `adSU`). -/
def covGradZ (U : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) : Field ℤ (Lie N) := fun e =>
  adSU (U e) (φ e.tgt) - φ e.1

/-- The gradient at the fields `U t` of `ℤ⁴` as a `t`-kernel from functions to fields on cells of side `b`:
the Taylor polynomial in `t` of the matrix elements `⟨u_α, (∇_{U t}(u_{α'} at by'+r'))_{(by+r,i)}⟩`. -/
def gradT (b : ℕ) (U : ℝ → Field ℤ (SU N)) : TKernel (CellIdx b N) (FunIdx b N) :=
  tKernelGen fun t y a y' a' =>
    inner ℝ (lieBasis N a.2.2) (covGradZ (U t) (Pi.single (a'.pt y') (lieBasis N a'.2)) (a.link y))

/-- **`∇̃`** (11:162): the gradient at `Ũ^{(t)}` (`magTilde`), on fine functions. -/
def gradTilde (b : ℕ) (X : Lie N) : TKernel (CellIdx b N) (FunIdx b N) := gradT b (magTilde b X)

/-- **`∇^{(t)}`** (11:111): the gradient at `U^{(t)}` (`magField`), on coarse functions. -/
def gradCoarse (X : Lie N) : TKernel (CellIdx 1 N) (FunIdx 1 N) := gradT 1 (magField X)

/-- **`𝒦̃`** (11:162): the second derivative of `W_{∞,0}` at `Ũ^{(t)}` in the coordinates `exp(A)Ũ^{(t)}`
(`actionHess`, `tKernelOf`). -/
def Ktilde (b : ℕ) (W0 : LocalAction N c Cj) (X : Lie N) : TKernel (CellIdx b N) (CellIdx b N) :=
  tKernelOf b fun t => actionHess W0.toLocalTerms (magTilde b X t)

/-- **`𝒦`** (11:162): the second derivative of `W_{∞,0}` at `U^{(t)}` in the coordinates `exp(B)U^{(t)}`, on
coarse fields. -/
def Kcoarse (W0 : LocalAction N c Cj) (X : Lie N) : TKernel (CellIdx 1 N) (CellIdx 1 N) :=
  tKernelOf 1 fun t => actionHess W0.toLocalTerms (magField X t)

/-- The derivative at `s = 0` of `log(Q_f(exp(s(Y at e))U) V_f⁻¹)` for a coarse link `f = (y,i)` (with
`Q_f(U) = q_i(θ_{by}U)`, as in `PhiDiffZ`), a fine link `e` and `Y` in the Lie algebra (M1 `logSU`).
For `V_f = Q_f(U)` this is the derivative `Q'` of `Q` at `U` applied to `Y` at `e`, component `f`:
`Q(exp(A)U) = exp(Q'A + O(|A|²))V` (11:162). -/
def qDerivAt (K : Construction N ε) (U V : Field ℤ (SU N)) (f e : Link ℤ) (Y : Lie N) : Lie N :=
  deriv (fun s : ℝ => logSU (K.q f.2 (translate (coarseZ K.b f.1) (expMul (s • atLink e Y) U)) * (V f)⁻¹)) 0

/-- **`Q'`** (11:162): the derivative of `Q` at `Ũ^{(t)}`, `Q(exp(A)Ũ^{(t)}) = exp(Q'A + O(|A|²))U^{(t)}`, as a
`t`-kernel from fine to coarse fields. The paper's for `|t| ≤ t₀`, where `Q(Ũ^{(t)}) = U^{(t)}`
(l.image (i), e.treetrans). -/
def qPrime (K : Construction N ε) (X : Lie N) : TKernel (CellIdx 1 N) (CellIdx K.b N) :=
  tKernelGen fun t y a y' a' =>
    inner ℝ (lieBasis N a.2.2)
      (qDerivAt K (magTilde K.b X t) (magField X t) (a.link y) (a'.link y') (lieBasis N a'.2.2))

/-- **`𝒞`** (11:170): the covariant inverse of `I*(𝒦̃ + Q'*Q')I` (l.covariant (iii), `TKernel.inv`); at
`t = 0` the operator is the inverse of the covariance `Γ` of l.fluctuation for `K = K_∞`. The paper's object
when `W0` is admissible and the symbol at `t = 0` is invertible (11:170-173, a gap); for `W0 = 0` the free
Hessian is singular and the value is a convention. So also `𝒥` and `𝒜`. -/
def Cop (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) : TKernel (FreeIdx K.b N) (FreeIdx K.b N) :=
  TKernel.inv ((injIstar K.b N).mul
    ((Ktilde K.b W0 X + (qPrime K X).adj.mul (qPrime K X)).mul (injI K.b N)))

/-- **`𝒥 = I𝒞I*Q'*`** (11:170), from coarse to fine fields; at `t = 0` the link `J = Γ T̄*` of the Gaussian
step. -/
def Jop (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) : TKernel (CellIdx K.b N) (CellIdx 1 N) :=
  (injI K.b N).mul ((Cop K W0 X).mul ((injIstar K.b N).mul (qPrime K X).adj))

/-! ## The change of variables (l.changevariables) -/

/-- The fine component `A = Ia + b⁻¹𝒥B + ∇̃(χ + b⁻¹χ_B)` of `𝒜(a,χ,B)` (11:310), on triples of a free field,
an internal function and a coarse field. -/
def changeAfine (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) :
    TKernel (CellIdx K.b N) (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) :=
  TKernel.fromCols (injI K.b N) (TKernel.fromCols ((gradTilde K.b X).mul (injInt K.b N))
    ((K.b : ℝ)⁻¹ • (Jop K W0 X + (gradTilde K.b X).mul ((injInt K.b N).mul (chiMap K.b N)))))

/-- **`𝒜(a,χ,B) = (A, b⁻¹B - Q'A)`** (11:310), from triples `(a,χ,B)` of a free field, an internal function
and a coarse field to pairs of a fine and a coarse field. -/
def changeA (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) :=
  TKernel.fromRows (changeAfine K W0 X)
    ((K.b : ℝ)⁻¹ • TKernel.fromCols 0 (TKernel.fromCols 0 TKernel.one) -
      (qPrime K X).mul (changeAfine K W0 X))

/-- **`ℬ(χ,φ) = χ + b⁻²(φ̄ + χ_{∇^{(t)}φ})`** (11:311), from pairs of an internal and a coarse function to
fine functions. -/
def changeB (b : ℕ) (X : Lie N) : TKernel (FunIdx b N) (IntIdx b N ⊕ FunIdx 1 N) :=
  TKernel.fromCols (injInt b N)
    (((b : ℝ) ^ 2)⁻¹ • (barExt b N + (injInt b N).mul ((chiMap b N).mul (gradCoarse X))))

/-! ## The regulated energy -/

/-- **`[tⁿ]𝔈(𝒦♯,∇♯;η)`**, `𝔈 = ½ Tr log(𝒦♯ + ∇♯∇♯* + η²) - Tr log(∇♯*∇♯ + η²)` (11:292-296), for a
self-adjoint covariant `t`-kernel `𝒦♯` on fields and a covariant `t`-kernel `∇♯` from functions to fields
with `𝒦♯∇♯ = 0` and positive semidefinite symbols of `𝒦♯ + ∇♯∇♯*` and `∇♯*∇♯` at `t = 0`, and `η > 0`. -/
def regEnergy {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Ks : TKernel ι ι)
    (Ds : TKernel ι κ) (η : ℝ) (n : Fin 3) : ℝ :=
  (1 / 2) * (Ks + Ds.mul Ds.adj + (η ^ 2) • TKernel.one).trLog n -
    (Ds.adj.mul Ds + (η ^ 2) • TKernel.one).trLog n

/-- **`𝔈₂(η) = 2[t²]𝔈(𝒦,∇^{(t)};η)`** (11:297). -/
def regEnergy2 (W0 : LocalAction N c Cj) (X : Lie N) (η : ℝ) : ℝ :=
  2 * regEnergy (Kcoarse W0 X) (gradCoarse X) η 2

end YMFlow
