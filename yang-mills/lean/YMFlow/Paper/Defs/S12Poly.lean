module

public import YMFlow.Paper.Defs.S8Heat
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Polynomials on mixed slots and the formal average `⟨f⟩_j` on `ℤ⁴` (Sections 9 and 12)

The paper, sections/12-local.tex:116-118: "For a polynomial~$f$ in a fine field on~$\Z^4$ let
$\langle f\rangle^{(m')}_j$, $j\ge0$, be the polynomials in a coarse field on~$\Z^4$ which are defined
by~\eqref{e.formalrec} with these objects." The recursion (e.formalrec) (09:238-241),
`⟨f⟩_0 = E[f(JB+Z,B)]`, `⟨f⟩_j = -Σ_{i=1}^j ⟨𝓜_{Y_i} f⟩_{j-i}`, uses `f_{[e]}` (09:115-117) and
`𝓜_G f = Σ_{e,e'} Γ(e,e') f_{[e]} ∂_{e'}G` (09:135), here for polynomials on `ℤ⁴` given by coefficient
kernels on mixed slots (`MKern` of `S8Heat`; DES8A F4: the `ℤ⁴` functional is not designed in DES8). For
polynomials these operations are explicit:
* `E[g(X + σZ)] = (T_{σ²} g)(X)`, `T_t = Σ_k t^k 𝓛^k / k!`, `𝓛 = ½Δ_Γ` (`MKern.lap`);
* `g^ϑ(A,B) = E[g(ϑA+(1-ϑ)JB+(1-ϑ²)^{1/2}Z, B)]` is `T_{1-ϑ²}g` after the substitution
  `A ↦ ϑA + (1-ϑ)JB` in the fine slots (`slotTheta`);
* the derivative `∂_{(x,α)}` in a fine slot of a symmetric kernel `F` of degree `d+1` is
  `(d+1) F((x,α), ·)`.
A polynomial is a family of kernels, one for each degree (`MFam`), of finite degree (`MFam.DegLE`, asserted
by the statements). Sums over degrees and over the powers of `𝓛` are `tsum`s with finitely many nonzero
terms for polynomials; the sums over links converge absolutely and the integrands in `ϑ` are continuous
when (12:119-121) the polynomial `f` has finite norm `‖·‖°_ν` (anchored at the origin),
the vertex polynomials `Y_j` have kernels of finite norm `‖·‖_ν` with one slot fixed (they are extensive:
sums of translates, 08:90), and `Γ`, `J` decay exponentially; these are the hypotheses of every statement
which uses them, and that the sums then converge is a statement (the remark before l.polynomials). The
value at a field of polynomial growth needs the exponential weight `ν > 0` (12:22).
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ} {Fi Co : Type}

/-- A polynomial on mixed slots: its kernel of each degree (no factorial in the evaluation). The paper's
polynomials have finite degree (12:4, "of degree at most~$d$"): statements assert `MFam.DegLE`; the kernels
need not be symmetric, since every operation below symmetrises before it contracts. -/
abbrev MFam (Fi Co : Type) (N : ℕ) : Type := (d : ℕ) → MKern Fi Co N d

/-- The polynomial has degree at most `n`: its kernels of degree larger than `n` vanish. -/
def MFam.DegLE (P : MFam Fi Co N) (n : ℕ) : Prop := ∀ d, n < d → P d = 0

/-- The symmetrised kernels `Sym P_d` (they define the same polynomial). -/
def MFam.symF (P : MFam Fi Co N) : MFam Fi Co N := fun d => (P d).sym

/-- `𝓛` on polynomials: degree `d + 2` to degree `d`, `𝓛P = ½Δ_Γ P`, the contraction of two slots of the
symmetrised kernel (for a kernel which is not symmetric, the contraction of the first two slots would miss
the other pairs of slots). -/
def MFam.lapF (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N) : MFam Fi Co N := fun d => MKern.lap Γ (P (d + 2)).sym

/-- The heat semigroup `T_t P = Σ_k (t^k/k!) 𝓛^k P` (`E[P(X + t^{1/2}Z)] = (T_tP)(X)`), on the symmetrised
kernels. For a polynomial of finite degree (`MFam.DegLE`) only finitely many `k` contribute in each degree;
the sums over the fine links in `𝓛` converge absolutely for kernels of finite norm and an exponentially
decaying `Γ`. -/
def MFam.heat (Γ : Fi → Fi → ℝ) (t : ℝ) (P : MFam Fi Co N) : MFam Fi Co N := fun d s =>
  ∑' k : ℕ, t ^ k / k.factorial * ((MFam.lapF Γ)^[k] P.symF) d s

variable [DecidableEq Fi] [DecidableEq Co]

/-- The slot kernel of the substitution `A ↦ ϑA + (1-ϑ)JB` in the fine slots (coarse slots unchanged):
the first argument is the old slot, the second the new one. -/
def slotTheta (J : Fi → Co → ℝ) (ϑ : ℝ) : Fi ⊕ Co → Fi ⊕ Co → ℝ
  | Sum.inl x, Sum.inl x' => if x = x' then ϑ else 0
  | Sum.inl x, Sum.inr c => (1 - ϑ) * J x c
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr c', Sum.inr c => if c' = c then 1 else 0

/-- The kernel of a polynomial after a linear substitution of the variables given by a slot kernel `σ`:
`G(s) = Σ_e Π_i σ(e_i, s_i) F(e)`. -/
def MKern.substSlots (σ : Fi ⊕ Co → Fi ⊕ Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) : MKern Fi Co N d :=
  fun s => ∑' e : Fin d → Fi ⊕ Co, (∏ i, σ (e i) (s i).1) * F (fun i => (e i, (s i).2))

/-- The derivative `∂_{(x,α)}` of a polynomial in the fine slot `x` along `u_α`:
`(d+1) (Sym F_{d+1})((x,α), ·)` in degree `d`. -/
def MFam.dfine (P : MFam Fi Co N) (x : Fi) (α : LieIdx N) : MFam Fi Co N := fun d s =>
  ((d : ℝ) + 1) * (P (d + 1)).sym (Fin.cons (Sum.inl x, α) s)

/-- The component along `u_α` of `f_{[x]} = ∫_0^1 (∂_x f)^ϑ dϑ` (09:115-117) for a polynomial `f`:
`∫_0^1 S_ϑ T_{1-ϑ²} ∂_{(x,α)} f dϑ`, coefficientwise. -/
def MFam.bracket (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (f : MFam Fi Co N) (x : Fi) (α : LieIdx N) :
    MFam Fi Co N := fun d s =>
  ∫ ϑ in (0 : ℝ)..1, MKern.substSlots (slotTheta J ϑ) (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine f x α) d) s

/-- `𝓜_G f = Σ_{x,y,α} Γ(x,y) f_{[x,α]} ∂_{(y,α)} G` (09:135) for polynomials, the product symmetrised:
in degree `d`, the sum over the splittings `d = a + (d - a)`. -/
def MFam.MG (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (G f : MFam Fi Co N) : MFam Fi Co N := fun d =>
  MKern.sym fun s => ∑ a : Fin (d + 1), ∑' t : Fi × Fi × LieIdx N,
    Γ t.1 t.2.1 * MFam.bracket Γ J f t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
      MFam.dfine G t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)

/-- `E[f(JB+Z,B)] = S_J T_1 f`, a polynomial in the coarse field. -/
def MFam.gaussAvg (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (f : MFam Fi Co N) : (d : ℕ) → CKern Co N d :=
  fun d => (MFam.heat Γ 1 f d).substJ J

/-- **The formal average `⟨f⟩_j` by the recursion (e.formalrec)** (09:238-241; 12:116-118):
`⟨f⟩_0 = E[f(JB+Z,B)]`, `⟨f⟩_{j+1} = -Σ_{i=0}^{j} ⟨𝓜_{Y_{i+1}} f⟩_{j-i}`, for the vertex polynomials
`Y i` (the seeds `Y_{i,d}` of `S8Heat`, one family for each `i ≥ 1`). -/
def formalAvgZ (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) :
    ℕ → MFam Fi Co N → (d : ℕ) → CKern Co N d
  | 0, f => MFam.gaussAvg Γ J f
  | j + 1, f => fun d s => -∑ i : Fin (j + 1), formalAvgZ Γ J Y (j - i) (MFam.MG Γ J (Y (i + 1)) f) d s
termination_by j _ => j

end YMFlow
