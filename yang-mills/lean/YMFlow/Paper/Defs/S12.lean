module

public import YMFlow.Paper.Defs.S12Poly
public import YMFlow.Paper.Defs.S9

/-!
# Further objects of Section 12

The paper, sections/12-local.tex.

* `𝒲^s(A)` (12:47-52) and its Taylor coefficients `𝒲_k(A)` (12:52), with the tree gauge of `ℤ⁴`
  (M1 `loopHol`, `W0` for `𝒲_0`); `(P∘𝒲)_k` (12:56);
* polynomials on `ℤ⁴` by coefficient kernels (`ZPoly`), their value, their norm `‖·‖°_ν` (M1 `Poly.wnorm`
  on the associated forms);
* `⟨f⟩^{(m')}_j` (12:116-118) with the objects of level `m'` (M1 `Gseq`, `Jseq`; the seeds `Y_j` of the
  actions `W_{m',h}`, `h ≤ n`, `S8`), by `formalAvgZ`;
* `𝒮_{m'}[s,ϱ]` (e.stepmap) (12:133-135), `z_i` (e.zflow) (12:222-227), `s̃_i`, `ϱ̃_i` (12:235-238),
  `𝒮_{i,j}` and `P_{i,j}` (e.localrec) (12:244-250).

The removable singularities at `s = 0` (`s^{-1} log`, `s^{-2} z_i(s²)`, `z_{i+1}/z_i`) are filled by their
limits, so that the Taylor coefficients at `s = 0` are those of the analytic functions of the paper.
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The maps `𝒲^s` and `𝒲_k` -/

/-- The Taylor coefficient `f^{(n)}(0)/n!` of a function of one real variable with values in a normed
space (the vector version of `taylorCoeff`). -/
def taylorCoeffV {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (f : ℝ → E) : E :=
  (n.factorial : ℝ)⁻¹ • iteratedDeriv n f 0

/-- `𝒲^s(A)_e = s⁻¹ log(g_V V)_e`, `V = exp(sA)`, `(g_VV)_e` the holonomy of the loop of `e` (12:47-52;
M1 `loopHol`, `logSU`), for real `s`; at `s = 0` its limit `𝒲_0(A) = A - ∇φ_A` (12:54; M1 `W0`). It is the
paper's field for `A` of finite support and `|s| Σ_{e' in the loop of e} |A_{e'}| ≤ c(N)` (12:51); the
paper also allows complex `s`, whose Taylor coefficients at `0` are those of this function. M1 `Wlog` is
the version with a cut-off which is used away from `s = 0`. -/
def Wfill (s : ℝ) (A : Field ℤ (Lie N)) : Field ℤ (Lie N) := fun e =>
  if s = 0 then W0 A e else s⁻¹ • logSU (loopHol (expField (s • A)) 0 e.1 e.2)

/-- `𝒲_k(A)_e`, the coefficient of `s^k` of `𝒲^s(A)_e` (12:52): the coefficient of `s^{k+1}` of
`s ↦ log(g_V V)_e` (which vanishes at `s = 0`), for `A` of finite support. -/
def Wk (k : ℕ) (A : Field ℤ (Lie N)) : Field ℤ (Lie N) := fun e =>
  taylorCoeffV (k + 1) fun s => logSU (loopHol (expField (s • A)) 0 e.1 e.2)

/-! ## Polynomials on `ℤ⁴` by coefficient kernels -/

/-- A polynomial in a field on `ℤ⁴` by its coefficient kernels `P_d(e_1,…,e_d)[u_{α_1},…,u_{α_d}]`,
one for each degree, without factorial (the coordinates of the forms `P^{(d)}` of M1 `Poly`). The paper's
polynomials (12:4) have finite degree and symmetric forms: statements assert `ZPoly.DegLE` and
`ZPoly.IsSymm`. -/
abbrev ZPoly (N : ℕ) : Type := (d : ℕ) → CKern (Link ℤ) N d

/-- The polynomial has degree at most `n` (12:4). -/
def ZPoly.DegLE (P : ZPoly N) (n : ℕ) : Prop := ∀ d, n < d → P d = 0

/-- The kernels of the polynomial are symmetric (12:4, "a symmetric form of degree~$l$"). -/
def ZPoly.IsSymm (P : ZPoly N) : Prop := ∀ d (s : Fin d → Link ℤ × LieIdx N) (σ : Equiv.Perm (Fin d)),
  P d (s ∘ σ) = P d s

/-- The kernels of an M1 polynomial (`Form.coordZ` of `S8`). -/
def Poly.toZ {d : ℕ} (P : Poly N d) : ZPoly N := fun l => (P.coef l).coordZ

/-- The value `P(A) = Σ_d Σ_{e,α} P_d(e,α) Π_i ⟨u_{α_i}, A_{e_i}⟩` (M1 `Poly.eval`). `tsum`s: finitely
many degrees (`ZPoly.DegLE`), and sums over links which converge absolutely for bounded `A` when
`‖P‖°_0 < ∞`, and for `A` of polynomial growth (12:22, `‖A_e‖ ≤ C(1 + |e|)^C`; S10 `HasPolyGrowth`) when
`‖P‖°_ν < ∞` for some `ν > 0` (`ZPoly.HasFiniteNorm`, 12:23). Only there is this the
paper's `P(A)`; statements assert these conditions. -/
def ZPoly.eval (P : ZPoly N) (A : Field ℤ (Lie N)) : ℝ :=
  ∑' d : ℕ, ∑' s : Fin d → Link ℤ × LieIdx N, P d s * ∏ i, inner ℝ (lieBasis N (s i).2) (A (s i).1)

/-- `‖P‖°_ν = Σ_d Σ_{e_1,…,e_d} exp(ν max_i |e_i|) |P^{(d)}(e_1,…,e_d)|` (12:4-6; M1 `Poly.wnorm`) for the
forms with the coordinates of `P` (`CKern.toForm` of `S8`), in `[0, ∞]`. -/
def ZPoly.wnorm (ν : ℝ) (P : ZPoly N) : ENNReal :=
  ∑' d : ℕ, ∑' es : Fin d → Link ℤ,
    ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖CKern.toForm (P d) es‖₊ : ENNReal)

/-- **A finite weighted norm with a positive rate** (12:23, "Let $\|P\|^\circ_\nu<\infty$ for some $\nu>0$.
Then $P(A)$ converges absolutely if $A$ grows at most polynomially"):
`‖P‖°_ν < ∞` for some `ν > 0`. The domain of `ZPoly.eval` at the fields of polynomial growth, with
`ZPoly.DegLE`. -/
def ZPoly.HasFiniteNorm (P : ZPoly N) : Prop := ∃ ν : ℝ, 0 < ν ∧ ZPoly.wnorm ν P ≠ ⊤

/-- The kernel of degree `d` of the Taylor polynomial at `0` of a function of the fields of `ℤ⁴`:
`(1/d!) D^d g(0)[δ_{e_1}u_{α_1}, …, δ_{e_d}u_{α_d}]` (as `taylorKernel` of `S8Heat`). -/
def taylorKernelZ (g : Field ℤ (Lie N) → ℝ) (d : ℕ) : CKern (Link ℤ) N d := fun s =>
  (d.factorial : ℝ)⁻¹ *
    iteratedFDeriv ℝ d (fun t : Fin d → ℝ => g (∑ i, t i • Pi.single (s i).1 (lieBasis N (s i).2))) 0
      (fun i => Pi.single i 1)

/-- `(P∘𝒲)_k(A)`, the `k`-th Taylor coefficient at `s = 0` of `s ↦ P(𝒲^s(A))` (12:56), for `A` of finite
support and `‖P‖°_ν < ∞` (then the function is analytic near zero, 12:56). -/
def compW (P : ZPoly N) (k : ℕ) (A : Field ℤ (Lie N)) : ℝ :=
  taylorCoeff k fun s => P.eval (Wfill s A)

/-- The kernels of the polynomial `(P∘𝒲)_k` (l.treepoly (i): it is a polynomial of degree at most
`d + k`): the Taylor kernels at `0` of `A ↦ (P∘𝒲)_k(A)`. -/
def compWPoly (P : ZPoly N) (k : ℕ) : ZPoly N := fun d => taylorKernelZ (compW P k) d

/-! ## The formal averages of level `m'` and the step map -/

/-- A polynomial in a field of `ℤ⁴` as a polynomial in the fine field (the free links, `S8` `FineZ`;
fine fields vanish on `𝒯`). -/
def ZPoly.toFine (b : ℕ) (P : ZPoly N) : MFam (FineZ b) (Link ℤ) N := fun d =>
  fineSlots fun s => P d fun i => ((s i).1.1, (s i).2)

/-- The data of level `m'` (12:111-113): the construction `K` (its `Q_e`), the chart `H` of Haar measure,
the order `n` and the actions `W m' h = W_{m',h}`, `0 ≤ h ≤ n`, of p.perturbative with `n` in place of
`q`. The objects: `Γ_{m'}`, `J_{m'}` (M1 `Gseq`, `Jseq`) and the vertices `Y_j` (`seedZ` with the forms
`D^lW_{m',h}(1)`). -/
def avgLevel (K : Construction N ε) (H : HaarChart N) (n : ℕ) (W : ℕ → Fin (n + 1) → LocalAction N c Cj)
    (m' : ℕ) (f : ZPoly N) (j : ℕ) : ZPoly N :=
  formalAvgZ (gammaZ K (Kseq K.params m')) (jZ K (Kseq K.params m'))
    (fun i => seedZ K H n (actionForms (W m')) i) j (f.toFine K.b)

/-- **`𝒮_{m'}[s,ϱ]P`** (e.stepmap) (12:133-135): `Σ_{k+j≤n} s^{k+j} ⟨(P∘𝒲)_k⟩^{(m')}_j(ϱB)`; the
substitution `B ↦ ϱB` multiplies the kernel of degree `d` by `ϱ^d`. -/
def stepMap (K : Construction N ε) (H : HaarChart N) (n : ℕ) (W : ℕ → Fin (n + 1) → LocalAction N c Cj)
    (m' : ℕ) (s ϱ : ℝ) (P : ZPoly N) : ZPoly N := fun d x =>
  ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - k),
    s ^ (k + j) * ϱ ^ d * avgLevel K H n W m' (compWPoly P k) j d x

/-! ## The coefficients over many steps -/

/-- `z_i` (e.zflow) (12:222-227) at real `z`: `z_0(z) = z`, `z_{i+1} = z_i / (1 + Σ_{h=1}^n a_{m+i,h} z_i^h)`. It
is the restriction to real `z` of `zflowC`, the paper's analytic function for `|z| ≤ c/(1+i)` (l.betaexp (i)),
where the denominators do not vanish. -/
def zflow (a : ℕ → ℕ → ℝ) (m n : ℕ) : ℕ → ℝ → ℝ
  | 0, z => z
  | i + 1, z => zflow a m n i z / (1 + ∑ h ∈ Finset.Icc 1 n, a (m + i) h * zflow a m n i z ^ h)

/-- `z_i` (e.zflow) (12:222-227) at complex `z` ("For a complex number~$z$"): the recursion of
`zflow` in `ℂ`. l.betaexp (i) states that it is defined and analytic for `|z| ≤ c/(1+i)`; `zflow` is its
restriction to real `z` (a statement). -/
def zflowC (a : ℕ → ℕ → ℝ) (m n : ℕ) : ℕ → ℂ → ℂ
  | 0, z => z
  | i + 1, z => zflowC a m n i z / (1 + ∑ h ∈ Finset.Icc 1 n, (a (m + i) h : ℂ) * zflowC a m n i z ^ h)

/-- `s̃_i(s) = s (s^{-2} z_i(s²))^{1/2}` (12:236), with the root which is one at `s = 0`; `s̃_i(0) = 0`.
For small `s ≠ 0` the radicand is close to one (l.betaexp (i)). The paper takes complex `s` with
`|s|² ≤ c/(1+i)` and the branch which is one at `0`; near `s = 0` the real function is the restriction of this
analytic function, so its Taylor coefficients at `0` (the only use, 12:244) are the paper's. The complex
function enters only proofs (Cauchy's estimate), which form it from `zflowC` (the real germ is kept). -/
def sTilde (a : ℕ → ℕ → ℝ) (m n i : ℕ) (s : ℝ) : ℝ :=
  if s = 0 then 0 else s * Real.sqrt (zflow a m n i (s ^ 2) / s ^ 2)

/-- `ϱ̃_i(s) = (z_{i+1}(s²)/z_i(s²))^{1/2}` (12:236), with the root which is one at `s = 0`; `ϱ̃_i(0) = 1`. -/
def rhoTilde (a : ℕ → ℕ → ℝ) (m n i : ℕ) (s : ℝ) : ℝ :=
  if s = 0 then 1 else Real.sqrt (zflow a m n (i + 1) (s ^ 2) / zflow a m n i (s ^ 2))

/-- **`𝒮_{i,j}P`** (12:244): the coefficient of `s^j` of `𝒮_{m+i}[s̃_i(s), ϱ̃_i(s)]P`, coefficientwise. -/
def stepCoeff (K : Construction N ε) (H : HaarChart N) (n : ℕ) (W : ℕ → Fin (n + 1) → LocalAction N c Cj)
    (a : ℕ → ℕ → ℝ) (m i j : ℕ) (P : ZPoly N) : ZPoly N := fun d x =>
  taylorCoeff j fun s => stepMap K H n W (m + i) (sTilde a m n i s) (rhoTilde a m n i s) P d x

/-- **`P_{i,j}`** (e.localrec) (12:245-249): `P_{0,j}(A) = D^jF(1)[A,…,A]/j!` (the Taylor kernel of degree
`j` of `A ↦ F(exp A)`, homogeneous) and `P_{i+1,j} = Σ_{j'=0}^j 𝒮_{i,j-j'} P_{i,j'}`, for the observable
`F` of Section 12, for `0 ≤ j ≤ n` (12:245). It is the paper's polynomial when `F` is smooth near the flat
field and depends on finitely many links (Section 12), so that the derivatives at the
flat field exist; statements assert this. -/
def Ploc (K : Construction N ε) (H : HaarChart N) (n : ℕ) (W : ℕ → Fin (n + 1) → LocalAction N c Cj)
    (a : ℕ → ℕ → ℝ) (m : ℕ) (F : Field ℤ (SU N) → ℝ) : ℕ → ℕ → ZPoly N
  | 0, j => fun d => if d = j then taylorKernelZ (fun A => F (expField A)) d else 0
  | i + 1, j => fun d x => ∑ j' ∈ Finset.range (j + 1),
      stepCoeff K H n W a m i (j - j') (Ploc K H n W a m F i j') d x

end YMFlow
