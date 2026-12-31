module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Common

/-!
# Further objects of Section 6: `K_∞`, `Ĝ_∞`, `J_∞`, `Γ_∞`, `Z_∞`, plaquette forms

The paper, sections/06-linear.tex.

* `K_∞` (l.km (iv), 06:220, "The limit $K_\infty$ satisfies (i) and~(ii), with the limit~$\hat G_\infty$
  of the symbols~$\hat G_m$, and $(K_\infty)'=K_\infty$"): the paper characterizes it as a limit, so it is
  a predicate `IsKinf` (pointwise convergence of the coefficients of M1 `Kseq`; limits are unique, so the
  predicate determines the kernel). Its existence is part of l.km (iii)-(iv) and is a statement.
  The same for `Ĝ_∞` (`IsGhatInf`).
* `J_∞`, `Γ_∞`, `Z_∞`, `J_{∞,j}` (06:291, "Let $J_\infty$, $\Gamma_\infty$ and $Z_\infty$ be the objects of
  Lemma~\ref{l.fluctuation} for $K_\infty$, and $J_{\infty,j}=J_\infty^j$"): M1 `Kern.jmap`, `Kern.gamma`
  applied to a kernel `Kinf`, the power `Kern.npow`, and the Gaussian field with covariance `Γ_∞` on
  each component (M1 `IsCentredGaussianField`, `scalarCov`).
* The forms in plaquette fields of l.curls (06:370-381): `PForm`, their norm, translation and
  conjugation invariance, the value at the curls of finitely supported fields, and the factorisation
  predicate `F(A_1,…,A_l) = 𝓕(curl A_1,…,curl A_l)`; the symbol `F̂` of a translation-invariant form
  (06:358-363), which enters the hypothesis of l.curls for `l = 2`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow

variable {N : ℕ}

/-! ## The limit `K_∞` and the objects of the Gaussian step for it -/

/-- `Kinf` is **the limit `K_∞` of the forms `K_m`** (l.km (iv), 06:220; the forms `K_m` are M1 `Kseq`,
`K_0 = curl*curl`, `K_{m+1} = (K_m)'`, 06:205): every coefficient `K_m(e,e')` converges to
`Kinf(e,e')`. By l.km (iii), `‖K_{m+n} - K_m‖_ν ≤ C b^{-m}`, so the limit exists in the norm
(e.formnorm), which implies this convergence; the existence is a statement. -/
def IsKinf (p : BlockParams) (Kinf : Kern) : Prop :=
  ∀ e e' : Link ℤ, Tendsto (fun m => Kseq p m e e') atTop (𝓝 (Kinf e e'))

/-- `G` is **the limit `Ĝ_∞` of the symbols `Ĝ_m`** (l.km (iv), 06:220; `Ĝ_m` is M1 `Ghat`, the symbol of
the operator `G_m` of (e.gausscov), 06:205-206), at the real momenta `k` where every `Ĝ_m(k)` is the
paper's value (M1 `InDm`: no division by zero in M1 `Ghat`). By l.km (i), `|Ĝ_{m+n} - Ĝ_m| ≤ C b^{-2m}`;
the existence is a statement. -/
def IsGhatInf (p : BlockParams) (G : (Dir → ℝ) → Matrix Dir Dir ℂ) : Prop :=
  ∀ k : Dir → ℝ, (∀ m, InDm p.b m (realK k)) →
    Tendsto (fun m => Ghat p.b p.r m (realK k)) atTop (𝓝 (G k))

/-- The power `J^j` of a kernel for the composition of M1 (`Kern.comp`), with `J^0 = 1` (M1 `Kern.idK`)
and `J^{j+1} = J^j J`, the same convention as M1 `Jmulti` (`J_{m,j+1} = J_{m,j} J_{m+j}`). Each
composition is a `tsum`; it converges absolutely for kernels with exponentially decaying coefficients
(l.fluctuation (i)), which is the case at every use. -/
def Kern.npow (J : Kern) : ℕ → Kern
  | 0 => Kern.idK
  | j + 1 => (Kern.npow J j).comp J

/-- `J_∞ = J[K_∞]`, the minimiser map of l.fluctuation for `K_∞` (06:291), M1 `Kern.jmap`. It is the
paper's `J_∞` when `IsKinf p Kinf`. -/
def Jinf (p : BlockParams) (Kinf : Kern) : Kern := Kinf.jmap p

/-- `Γ_∞ = Γ[K_∞]`, the covariance of l.fluctuation for `K_∞` (06:291), extended by zero to the tree
(M1 `Kern.gamma`). It is the paper's `Γ_∞` when `IsKinf p Kinf`. -/
def Gammainf (p : BlockParams) (Kinf : Kern) : Kern := Kinf.gamma p

/-- `J_{∞,j} = J_∞^j` (06:291). -/
def Jinfj (p : BlockParams) (Kinf : Kern) (j : ℕ) : Kern := Kern.npow (Jinf p Kinf) j

/-- `Z` is **the field `Z_∞`** (06:291): a centred Gaussian field on `ℤ⁴` with values in the Lie algebra
whose components in the basis `lieBasis` are independent with covariance `Γ_∞` (l.fluctuation: "the
same on each component"; M1 `IsCentredGaussianField`, `scalarCov`). -/
def IsZinf {Ω₀ : Type} [MeasurableSpace Ω₀] (P : MeasureTheory.Measure Ω₀) (p : BlockParams)
    (Kinf : Kern) (Z : Ω₀ → Field ℤ (Lie N)) : Prop :=
  IsCentredGaussianField P Z (scalarCov (Gammainf p Kinf))

/-! ## The symbol of a translation-invariant form -/

/-- The symbol `F̂(k_1,…,k_l)` of a translation-invariant form of degree `l + 1` (06:358-363):
`F̂(k_1,…,k_{l+1})(v_1,…,v_{l+1}) = Σ F(e_1,…,e_{l+1}) v_{1,i_1}⋯v_{l+1,i_{l+1}} e^{i(k_2·x_2+⋯)}`, the sum
over the links `e_s = (x_s,i_s)` with `x_1 = 0`; the momentum `k_1 = -(k_2+⋯)` does not enter. The
values of the form are multilinear maps of elements `X_s` of the Lie algebra, which are further
arguments here. A `tsum`: it converges absolutely when `‖F‖_ν < ∞` (06:363), and only then is this the
paper's symbol. -/
def Form.symbol {l : ℕ} (F : Form N (l + 1)) (ks : Fin l → Dir → ℝ) (v : Fin (l + 1) → Dir → ℂ)
    (Xs : Fin (l + 1) → Lie N) : ℂ :=
  ∑' t : (Fin (l + 1) → Dir) × (Fin l → Pt ℤ),
    ((F (Fin.cons ((0 : Pt ℤ), t.1 0) fun s => (t.2 s, t.1 s.succ)) Xs : ℝ) : ℂ) *
      (∏ s, v s (t.1 s)) * ∏ s, ewave (ks s) (t.2 s)

/-! ## Forms in plaquette fields (l.curls) -/

/-- A form of degree `l` in plaquette fields with values in the Lie algebra (06:375, "a translation
invariant form~$\mathcal F$ of degree~$l$ in plaquette fields"): for plaquettes `p_1,…,p_l` of `ℤ⁴` a
multilinear function of `l` elements of the Lie algebra, as M1 `Form` for links. -/
abbrev PForm (N l : ℕ) : Type :=
  (Fin l → Plaq ℤ) → ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ

/-- The lower corner of a plaquette, as the link in its first direction (for distances). -/
def Plaq.cornerLink (p : Plaq ℤ) : Link ℤ := (p.1, p.2.1.1)

/-- The norm (e.formnorm) of a form in plaquette fields (06:376, `‖𝓕‖_{ν'}`): as M1 `Form.wnorm`, with
the distance of two plaquettes the distance of their lower corners,
`sup_p max_i Σ_{p_1,…,p_l : p_i = p} exp(ν diam{p_1,…,p_l}) |𝓕(p_1,…,p_l)|`, in `ℝ≥0∞`. -/
def PForm.wnorm {l : ℕ} (ν : ℝ) (𝓕 : PForm N l) : ENNReal :=
  ⨆ p : Plaq ℤ, ⨆ i : Fin l, ∑' ps : {ps : Fin l → Plaq ℤ // ps i = p},
    ENNReal.ofReal (Real.exp (ν * tupleDiam (fun s => (ps.1 s).cornerLink))) * (‖𝓕 ps.1‖₊ : ENNReal)

/-- The translate of a plaquette by a vector. -/
def Plaq.shift (x : Pt ℤ) (p : Plaq ℤ) : Plaq ℤ := (p.1 + x, p.2)

/-- A form in plaquette fields is translation invariant (06:375). -/
def PForm.TransInv {l : ℕ} (𝓕 : PForm N l) : Prop :=
  ∀ (x : Pt ℤ) (ps : Fin l → Plaq ℤ), 𝓕 (fun s => (ps s).shift x) = 𝓕 ps

/-- A form in plaquette fields is invariant under conjugation by constants (06:377): its values do not
change if every argument is conjugated by the same `V ∈ SU(N)` (M1 `adSU`). -/
def PForm.ConjInv {l : ℕ} (𝓕 : PForm N l) : Prop :=
  ∀ (V : SU N) (ps : Fin l → Plaq ℤ) (Xs : Fin l → Lie N), 𝓕 ps (fun s => adSU V (Xs s)) = 𝓕 ps Xs

/-- A form on link fields is invariant under conjugation by constants (06:377, 06:427). -/
def Form.ConjInv {l : ℕ} (F : Form N l) : Prop :=
  ∀ (V : SU N) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N), F es (fun s => adSU V (Xs s)) = F es Xs

/-- `𝓕(curl A_1,…,curl A_l)` for finitely supported fields `A_s` (06:375): the finite sum over the
plaquettes around the supports (Core `plaqAround`, outside which `curl A_s` vanishes) of
`𝓕(p_1,…,p_l)[(curl A_1)(p_1),…,(curl A_l)(p_l)]`. -/
def PForm.evalCurl {l : ℕ} (𝓕 : PForm N l) (A : Fin l → (Link ℤ →₀ Lie N)) : ℝ :=
  ∑ ps ∈ Fintype.piFinset (fun s => plaqAround (A s).support), 𝓕 ps (fun s => curl (⇑(A s)) (ps s))

/-- **The factorisation of l.curls** (06:375-376): `F(A_1,…,A_l) = 𝓕(curl A_1,…,curl A_l)` for all
finitely supported fields `A_s` (M1 `Form.evalFin` on the left). -/
def PForm.Factorises {l : ℕ} (F : Form N l) (𝓕 : PForm N l) : Prop :=
  ∀ A : Fin l → (Link ℤ →₀ Lie N), F.evalFin A = 𝓕.evalCurl A

end YMFlow
