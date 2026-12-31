module

public import YMFlow.M2.Statements.Common
public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Paper.Defs.AppBInt

/-!
# M3 statements: shared definitions, the root and its composition

M3 is Appendix B and Proposition p.twoloop (the paper, B-twoloop.tex, cited `B:n`; 11:465-480).
Conventions (as M2):
* shape `Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε)` or `Stmt (N : ℕ)`; the flow is quantified as
  `∀ q, 2 ≤ q → ∀ Fd : PertFlow K q` (`W_{∞,h} = Fd.Winf h`, `a_{∞,2} = Fd.ainf 2`); constants (B:6: "depend only
  on `N` and on the cutoff") come after `Fd`, the cutoff and the given objects without fixed bounds (families,
  joint data, vertices), and before `X`, `H` and the objects they bound where these are not of that kind
  (CONSTANTS rule 3; M3C finding 7);
* `X` with `‖X‖ = 1` is quantified in every statement (11:13); the fine lattice uses `X/b²` (`fineX`);
* the cutoff is AppBLat's smooth `IsCutoff` (AppB `IsCutoffB` is unsatisfiable);
* the Haar chart `H` is quantified (M1 `HaarChart`).
The root is `IsTwoLoopNumber (51/121)` (M2 Common), composed from M2's p.perturbative and M3's p.twoloop by
`root_of_twoLoop`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace YMFlow.M3

variable {N : ℕ} {ε : ℝ}

/-! ## The energy and the kernels of s.slope -/

/-- **The two-loop energy `R ↦ ℰ_R`** (e.energy, B:322-325) for the families `G`, `S` of l.kernels. -/
def energyFn {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁)
    (H : HaarChart N) (X : Lie N) (χ : ℝ → ℝ) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (R : ℝ) : ℝ :=
  twoLoopEnergy W0.toLocalTerms W1.toLocalTerms H X χ R (G R) (S R)

/-- `𝒩_R = 𝒮_R𝒟*` (B:190). -/
def nOf (X : Lie N) (S : TKer N (Pt ℤ) (Pt ℤ)) : TKer N (Pt ℤ) (Link ℤ) := S.mul (Dker0 X).adj

/-- **`𝒢̇`** (e.rdot, B:184, B:766): the kernel whose value in transport frames is the polynomial `Gdot`. -/
def GdotKer (X : Lie N) : TKer N (Link ℤ) (Link ℤ) :=
  TKer.ofFrame X linkSites linkSites fun t e e' => Gdot X t e.2 e'.2 (midpt e - midpt e')

/-- **`𝒩̇ = 𝒮̇𝒟*`** (B:766), `𝒮̇` the kernel whose value in transport frames is `Sdot`. -/
def NdotKer (X : Lie N) : TKer N (Pt ℤ) (Link ℤ) :=
  (TKer.ofFrame X ptSites ptSites fun t x x' => Sdot X t (ptR x - ptR x')).mul (Dker0 X).adj

/-- The right side of (e.polygen) (B:783): `(4π²)⁻¹(𝔷Ω + 𝔷²(½x^⊥(x^⊥)ᵀ + (|x|²I + 2xxᵀ)/24))`, entry `(i,j)`. -/
def polygenRHS (X : Lie N) (t : ℝ) (i j : Dir) (x : Dir → ℝ) : LieEnd N :=
  (1 / (4 * Real.pi ^ 2)) • (OmegaM i j • zfrak X t +
    ((1 / 2 : ℝ) * perpV x i * perpV x j + ((if i = j then esq x else 0) + 2 * x i * x j) / 24) •
      (zfrak X t * zfrak X t))

/-- The extension by zero at the displacement `0` of a function of the displacement (B:404-405, B:860-861: the
continuum lines are the paper's objects for `x ≠ 0`; the value of their formulas at `x = 0` is a default of `⁻¹` and
`log`, M3C finding 6). The kernels built from them take the value `0` at coincident positions. -/
def extZero {κ : Type} (F : (Dir → ℝ) → κ) [Zero κ] (x : Dir → ℝ) : κ := if x = 0 then 0 else F x

/-- **`𝕊G̊_R𝕊*`** (B:404-405, l.generator) on the joint links: the entry between `e` and `e'` in transport frames is
`|e||e'|G̊_{R,ii'}(m_e - m_{e'})`, and `0` if the midpoints coincide (`extZero`; M3C finding 6). -/
def sGsKer (b : ℕ) (X : Lie N) (R : ℝ) : TKer N JLink JLink :=
  TKer.ofFrame X (jointLinkSites b) (jointLinkSites b) fun t e e' =>
    (jlen b e * jlen b e') •
      extZero (Gcirc X t R (jdir e) (jdir e')) ((jointLinkSites b).pos e - (jointLinkSites b).pos e')

/-- `F` **decays faster than every power** in transport frames (B:336, B:350). -/
def _root_.YMFlow.TKer.RapidDecay {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S')
    (F : TKer N S S') : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ (j : Fin 3) (s : S) (s' : S') (α β : LieIdx N),
    |taylorCoeff j (fun t => F.frame X dS dS' t s s' α β)| ≤ C * (1 + enorm4 (dS.pos s - dS'.pos s')) ^ (-(k : ℝ))

/-- The symmetries of a pair (B:277) for a kernel from fields to gauge parameters, with polynomial growth. -/
def _root_.YMFlow.TKer.PairSymm {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S')
    (F : TKer N S S') : Prop :=
  F.CommMagnetic X dS dS' ∧ F.CommColourX X ∧ F.CommInversion dS dS' ∧ F.PolyGrowth dS dS'

/-! ## Generic Ward kernels on a space of fields (l.ward) -/

section Ward

variable {F Gp C CG : Type}

/-- `(𝔯_fφ)_i = ⟨f,𝒟_iφ⟩` (B:345), full sum, coefficient of `tⁿ`. -/
def wardRg (S : LoopGauge F Gp C CG) (f : Fin 3 → F → ℝ) (i : F) (φ : Gp) (n : Fin 3) : ℝ :=
  ∑' k : F, coefProd ![fun m => f m k, S.dV 1 ![i] k φ] n

/-- `𝔟(ℳ)_i = Σ_j(𝒟_jℳ)_{ij}` (B:350), coefficient of `tⁿ`. -/
def wardBg (S : LoopGauge F Gp C CG) (M : Fin 3 → Gp → F → ℝ) (i : F) (n : Fin 3) : ℝ :=
  ∑' p : F × Gp, coefProd ![S.dV 1 ![p.1] i p.2, fun m => M m p.2 p.1] n

/-- **The Ward identities** (e.ward) (B:347-348) for `(𝒢,𝒩)` on the space `S`, entry by entry at the orders
`n ≤ 2`: `𝒟*𝔭 = 0` and `Σ𝒟 = 𝒦𝒴 - 𝔯_𝔭`. -/
def WardIds (S : LoopSpace F Gp C CG) (G : Fin 3 → F → F → ℝ) (Nk : Fin 3 → Gp → F → ℝ) : Prop :=
  (∀ (φ : Gp) (n : Fin 3), ∑' i : F, coefProd ![S.dV 0 ![] i φ, fun m => S.tadpole G Nk i m] n = 0) ∧
  ∀ (i : F) (φ : Gp) (n : Fin 3),
    ∑' j : F, coefProd ![fun m => S.cutSigma G Nk i j m, S.dV 0 ![] j φ] n =
      ∑' j : F, coefProd ![S.phiV 2 ![i, j], fun m => S.cutY G Nk j φ m] n -
        wardRg S.toLoopGauge (fun m k => S.tadpole G Nk k m) i φ n

/-- **The sums of l.ward converge absolutely** (B:288-291, B:330-333, B:345-348; M3A finding 4) at the orders
`n ≤ 2`: the two traces of the tadpole at every label, the four sums of `Σ_{ij}`, the two of `𝒴` (each summand of `𝒴`
separately, the first over the pairs `(p,q)`; M3C finding 3), and the sums of (e.ward) and of `𝔯_𝔭`. -/
def WardAbsConv (S : LoopSpace F Gp C CG) (G : Fin 3 → F → F → ℝ) (Nk : Fin 3 → Gp → F → ℝ) : Prop :=
  ∀ n : Fin 3,
    (∀ i : F, Summable (fun p : F × F => |coefProd ![fun m => G m p.1 p.2, S.phiV 3 ![i, p.2, p.1]] n|) ∧
      Summable (fun p : Gp × F => |coefProd ![fun m => Nk m p.1 p.2, S.dV 1 ![i] p.2 p.1] n|)) ∧
    (∀ i j : F, Summable (fun p : F × F => |coefProd ![S.phiV 4 ![i, j, p.1, p.2], fun m => G m p.1 p.2] n|) ∧
      Summable (fun p : Fin 4 → F => |coefProd ![fun m => G m (p 0) (p 1), S.phiV 3 ![i, p 1, p 2],
        fun m => G m (p 2) (p 3), S.phiV 3 ![j, p 3, p 0]] n|) ∧
      Summable (fun p : Gp × F => |coefProd ![fun m => Nk m p.1 p.2, S.dV 2 ![i, j] p.2 p.1] n|) ∧
      Summable (fun p : Gp × F × Gp × F => |coefProd ![fun m => Nk m p.1 p.2.1, S.dV 1 ![i] p.2.1 p.2.2.1,
        fun m => Nk m p.2.2.1 p.2.2.2, S.dV 1 ![j] p.2.2.2 p.1] n|)) ∧
    (∀ (k : F) (φ : Gp),
      Summable (fun pq : (F × F) × (Gp × F) => |coefProd ![S.dV 1 ![pq.1.1] k pq.2.1, fun m => Nk m pq.2.1 pq.2.2,
        S.dV 1 ![pq.1.2] pq.2.2 φ, fun m => G m pq.1.1 pq.1.2] n|) ∧
      Summable (fun p : F × F => |coefProd ![S.dV 2 ![p.1, p.2] k φ, fun m => G m p.1 p.2] n|)) ∧
    (∀ φ : Gp, Summable fun i : F => |coefProd ![S.dV 0 ![] i φ, fun m => S.tadpole G Nk i m] n|) ∧
    ∀ (i : F) (φ : Gp),
      Summable (fun j : F => |coefProd ![fun m => S.cutSigma G Nk i j m, S.dV 0 ![] j φ] n|) ∧
      Summable (fun j : F => |coefProd ![S.phiV 2 ![i, j], fun m => S.cutY G Nk j φ m] n|) ∧
      Summable (fun k : F => |coefProd ![fun m => S.tadpole G Nk k m, S.dV 1 ![i] k φ] n|)

/-- **The two traces of the variation (e.var) converge absolutely** (B:336-340; M3C finding 3) for the variations
`δ𝒢`, `δ𝒩`, at the orders `n ≤ 2`: `½Tr(Σδ𝒢)` and `Tr(δ𝒩𝒴)` per cell (`LoopSpace.functionalVar`). -/
def FunctionalVarAbsConv (S : LoopSpace F Gp C CG) (G : Fin 3 → F → F → ℝ) (Nk : Fin 3 → Gp → F → ℝ)
    (dG : Fin 3 → F → F → ℝ) (dN : Fin 3 → Gp → F → ℝ) : Prop :=
  ∀ n : Fin 3,
    Summable (fun p : C × F => |coefProd ![fun m => S.cutSigma G Nk (S.cell p.1) p.2 m,
      fun m => dG m p.2 (S.cell p.1)] n|) ∧
    Summable (fun p : CG × F => |coefProd ![fun m => dN m (S.gcell p.1) p.2,
      fun m => S.cutY G Nk p.2 (S.gcell p.1) m] n|)

end Ward

/-- **l.ward on a space of fields** (B:343-351) with the sites `Fs`, `Gs`, `𝒦 = Kk`, `𝒟 = D` and the pair predicate
`IsPr`: for every pair the sums converge absolutely and the Ward identities hold; for every `ℳ` with the symmetries
of a pair and polynomial growth the products of the gauge variation converge absolutely (`𝒟ℳ`, `ℳ*𝒟*`, `ℳ𝒦`), as do
the sums of `𝔟(ℳ)`, of `𝒦𝔟(ℳ)` and the traces of the tadpole of the varied pair, and the gauge variation changes the
tadpole by `𝒦𝔟(ℳ)`; if `ℳ` decays faster than every power, the two traces of (e.var) with `δ𝒢 = -𝒟ℳ - ℳ*𝒟*`,
`δ𝒩 = ℳ𝒦` converge absolutely and (e.var) is `⟨𝔭,𝔟(ℳ)⟩` per cell (M3C finding 3: B:336, B:350, B:376-384). -/
def WardOn {Fs Gs C CG : Type} (X : Lie N) (dF : SiteData Fs) (dG : SiteData Gs)
    (S : LoopSpace (Fs × LieIdx N) (Gs × LieIdx N) C CG) (Kk : TKer N Fs Fs) (D : TKer N Fs Gs)
    (IsPr : TKer N Fs Fs → TKer N Gs Fs → Prop) : Prop :=
  ∀ (G : TKer N Fs Fs) (Nk : TKer N Gs Fs), IsPr G Nk →
    WardAbsConv S G.lab Nk.lab ∧ WardIds S G.lab Nk.lab ∧
    ∀ M : TKer N Gs Fs, M.PairSymm X dG dF →
      D.MulSummable M ∧ M.adj.MulSummable D.adj ∧ M.MulSummable Kk ∧
      (∀ (i : Fs × LieIdx N) (n : Fin 3),
        Summable (fun p : (Fs × LieIdx N) × (Gs × LieIdx N) =>
          |coefProd ![S.dV 1 ![p.1] i p.2, fun m => M.lab m p.2 p.1] n|) ∧
        Summable (fun j : Fs × LieIdx N => |coefProd ![fun m => Kk.lab m i j, wardBg S.toLoopGauge M.lab j] n|) ∧
        Summable (fun p : (Fs × LieIdx N) × (Fs × LieIdx N) =>
          |coefProd ![fun m => (G - D.mul M - M.adj.mul D.adj).lab m p.1 p.2, S.phiV 3 ![i, p.2, p.1]] n|) ∧
        Summable (fun p : (Gs × LieIdx N) × (Fs × LieIdx N) =>
          |coefProd ![fun m => (Nk + M.mul Kk).lab m p.1 p.2, S.dV 1 ![i] p.2 p.1] n|) ∧
        S.tadpole (G - D.mul M - M.adj.mul D.adj).lab (Nk + M.mul Kk).lab i n =
          S.tadpole G.lab Nk.lab i n +
            ∑' j : Fs × LieIdx N, coefProd ![fun m => Kk.lab m i j, wardBg S.toLoopGauge M.lab j] n) ∧
      (M.RapidDecay X dG dF →
        FunctionalVarAbsConv S G.lab Nk.lab (-(D.mul M) - M.adj.mul D.adj).lab (M.mul Kk).lab ∧ ∀ n : Fin 3,
        S.functionalVar G.lab Nk.lab (-(D.mul M) - M.adj.mul D.adj).lab (M.mul Kk).lab n =
          ∑' c : C, coefProd ![fun m => S.tadpole G.lab Nk.lab (S.cell c) m,
            wardBg S.toLoopGauge M.lab (S.cell c)] n)

/-- **The stationary gauge identity** (B:357 at `A = 0`, B:911) for a local action `W` at `U^{(t)}` in transport
coordinates, at the order `n`: `Φ'''[𝒟φ] = -𝒟'_φ(0)*𝒦 - 𝒦𝒟'_φ(0)` for the gauge parameter `φ = u_β` at the point
`x`, `φ₀ = (x,β)`, where `𝒟'_φ(0)` is the derivative of `A ↦ 𝒟(A)φ` at `0` (AppBLat `Dker` of order one) and `𝒦` the
second derivative of `W`; entry `(i,j)`: `Σ_k Φ'''_{ijk}(𝒟φ)_k = -Σ_k 𝒟'_φ(k,i)𝒦(k,j) - Σ_k 𝒦(i,k)𝒟'_φ(k,j)`. It
holds for a gauge invariant action which is stationary at the field (M3C finding 5). The sums are finite (`𝒟` and
its derivatives have finite range). -/
def StationaryGauge {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (X : Lie N) (n : Fin 3) : Prop :=
  ∀ (φ₀ : GLab N) (i j : FLab N),
    ∑' k : FLab N, coefProd ![phiVert W X ![i, j, k], (Dker0 X).entFG k φ₀] n =
      -(∑' k : FLab N, coefProd ![(Dker X ![i]).entFG k φ₀, (Kker W X).entFF k j] n) -
        ∑' k : FLab N, coefProd ![(Kker W X).entFF i k, (Dker X ![j]).entFG k φ₀] n

/-- **The sums with one line varied converge absolutely** (B:825-828, `∂ℱ^ψ[δ𝒢,δ𝒩]`): the three cubic and the
three ghost summands with one line replaced by its variation, at the orders `n ≤ 2`. -/
def _root_.YMFlow.LoopPhi.PsiVarAbsConv {F Gp C CG : Type} (S : LoopPhi F Gp C CG) (ψ : (Dir → ℝ) → ℝ)
    (G : Fin 3 → F → F → ℝ) (Nk : Fin 3 → Gp → F → ℝ) (dG : Fin 3 → F → F → ℝ) (dN : Fin 3 → Gp → F → ℝ) :
    Prop :=
  ∀ n : Fin 3, Summable (fun p => |S.cubicSummand ψ dG G G n p|) ∧
    Summable (fun p => |S.cubicSummand ψ G dG G n p|) ∧ Summable (fun p => |S.cubicSummand ψ G G dG n p|) ∧
    Summable (fun p => |S.toLoopGauge.ghostSummand ψ dN Nk G n p|) ∧
    Summable (fun p => |S.toLoopGauge.ghostSummand ψ Nk dN G n p|) ∧
    Summable (fun p => |S.toLoopGauge.ghostSummand ψ Nk Nk dG n p|)

/-! ## Symbols at `t = 0` (l.slow) -/

/-- The symbol at `t = 0` of a kernel at the first site `s`, with the phases of the positions (B:451-455): the
sum over the second sites `s'` of `w(s') e^{-ik·(pos s - pos s')} F^{[0]}(s,s')`, complex matrices. -/
def symbolAt {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (w : S' → ℝ)
    (k : Dir → ℝ) (s : S) : Matrix (LieIdx N) (LieIdx N) ℂ :=
  ∑' s' : S', (Complex.exp (-(Complex.I * ((∑ j, k j * (dS.pos s j - dS'.pos s' j) : ℝ) : ℂ))) * (w s' : ℂ)) •
    (F 0 s s').map fun r => (r : ℂ)

/-- The sums of `symbolAt` converge absolutely: `Σ_{s'} |w(s')||F^{[0]}(s,s')_{αβ}| < ∞` (the phases have modulus
one; M3C finding 5). -/
def SymbolSummable {S S' : Type} (F : TKer N S S') (w : S' → ℝ) : Prop :=
  ∀ (s : S) (α β : LieIdx N), Summable fun s' : S' => |w s'| * |F 0 s s' α β|

/-- **The symbol of the coefficient of `t^j` in transport frames** (B:104-108): at the first site `s`, the sum over
the second sites `s'` of `w(s')e^{-ik·(x-y)}[t^j](Υ(y,x)F(x,y))_{αβ}`, `x`, `y` the positions. -/
def frameSymbol {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (w : S' → ℝ)
    (j : Fin 3) (k : Dir → ℝ) (s : S) (α β : LieIdx N) : ℂ :=
  ∑' s' : S', Complex.exp (-(Complex.I * ((∑ i, k i * (dS.pos s i - dS'.pos s' i) : ℝ) : ℂ))) * (w s' : ℂ) *
    (taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) : ℂ)

/-- `A = B + O(|k|²)` for small `k`, entrywise, uniformly in the parameter `s`. -/
def EqModK2 {S : Type} (A B : (Dir → ℝ) → S → Matrix (LieIdx N) (LieIdx N) ℂ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ k : Dir → ℝ, enorm4 k ≤ c → ∀ s α β, ‖(A k s - B k s) α β‖ ≤ C * esq k

/-! ## Graphs with two vertices (l.twovertices) -/

/-- The cell point of a joint link (B:513): the coarse point in whose cell it lies. -/
def jCellPt (b : ℕ) : JLink → Pt ℤ := Sum.elim (fun e => fun k => e.1 k / (b : ℤ)) Prod.fst

/-- The cell point of a joint site (B:513): that of a link, and for a fine point `x` the coarse point `⌊x/b⌋`. -/
def sCellPt (b : ℕ) : JSite → Pt ℤ := Sum.elim (jCellPt b) fun x => fun k => x k / (b : ℤ)

/-- The largest distance of a label of a configuration from the cell point of its first label (B:516). -/
def cfgDist (b : ℕ) {k : ℕ} (c : Fin (k + 1) → JSlot N) : ℝ :=
  ⨆ r : Fin (k + 1), enorm4 ((jointSiteSites b).pos (c r).1 - ptR (sCellPt b (c 0).1))

/-- The translate of a configuration by the coarse vector `u`. -/
def shiftCfg (b : ℕ) {k : ℕ} (u : Pt ℤ) (c : Fin k → JSlot N) : Fin k → JSlot N :=
  fun r => ((jointSiteSites b).shift u (c r).1, (c r).2)

/-- **A vertex in transport frames** (B:535-536, "we compose each vertex slotwise with the transports from its cell
point to its labels"; M3B finding 3): at the configuration `cfg` (sites `s_r`, colour indices `α_r`), the value at `t`
of `Σ_β Π_r Υ(x₀,m_r)_{α_rβ_r} V(s,β)`, `x₀` the cell point and `m_r` the position of `s_r`. -/
def vertexFrame (b : ℕ) (X : Lie N) {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ)
    (cfg : Fin (k + 3) → JSlot N) (t : ℝ) : ℝ :=
  ∑ β : Fin (k + 3) → LieIdx N,
    (∏ r, Upsilon X t (ptR (sCellPt b (cfg 0).1)) ((jointSiteSites b).pos (cfg r).1) (cfg r).2 (β r)) *
      ∑ j : Fin 3, t ^ (j : ℕ) * V (fun r => ((cfg r).1, β r)) j

/-- **A vertex** (B:513-516), a family in `R ≥ 2` (M3C finding 7: the vertices may depend on `R`): a coefficient (power
series in `t`) of the configurations of `k + 3` slots (field and gauge labels, M3A finding 2), the first three the
slots at which lines end, such that in transport frames (`vertexFrame`) (a) its coefficients are invariant under the
coarse translations (the invariance under the magnetic translations, B:104, B:536: "depends only on the types of its
labels and on their positions relative to the cell point"), (b) they are invariant under `ad_X` acting on all slots
(the conjugation by `exp(sX)`, B:540), and (c) they decay exponentially in the distances of the labels from the cell
point, uniformly in `R` (M3A finding 2, M3B finding 3). -/
def IsVertex (b : ℕ) (X : Lie N) {k : ℕ} (V : ℝ → (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) : Prop :=
  (∀ R : ℝ, 2 ≤ R → ∀ (u : Pt ℤ) (cfg : Fin (k + 3) → JSlot N) (j : Fin 3),
    taylorCoeff j (vertexFrame b X (V R) (shiftCfg b u cfg)) = taylorCoeff j (vertexFrame b X (V R) cfg)) ∧
  (∀ R : ℝ, 2 ≤ R → ∀ (cfg : Fin (k + 3) → JSlot N) (j : Fin 3),
    ∑ r, ∑ γ, adMat X γ (cfg r).2 *
      taylorCoeff j (vertexFrame b X (V R) (Function.update cfg r ((cfg r).1, γ))) = 0) ∧
  ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 2 ≤ R → ∀ (cfg : Fin (k + 3) → JSlot N) (j : Fin 3),
    |taylorCoeff j (vertexFrame b X (V R) cfg)| ≤ C * Real.exp (-(c * cfgDist b cfg))

/-- The summand of the sum over the configurations of two vertices (B:518-521), coefficient of `tⁿ`: zero unless
the cell point of the first vertex is `0`; the product of the weight, the two vertices and the three lines `L a`
from the slot `a` of the first to the slot `a` of the second. -/
def twoVertexSummand (b : ℕ) {k₁ k₂ : ℕ} (V₁ : (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ)
    (V₂ : (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ) (L : Fin 3 → TKer N JSite JSite)
    (w : (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ) (n : Fin 3)
    (p : (Fin (k₁ + 3) → JSlot N) × (Fin (k₂ + 3) → JSlot N)) : ℝ :=
  if sCellPt b (p.1 0).1 = 0 then
    w p.1 p.2 * coefProd ![V₁ p.1, V₂ p.2, fun m => (L 0).lab m (p.1 0) (p.2 0),
      fun m => (L 1).lab m (p.1 1) (p.2 1), fun m => (L 2).lab m (p.1 2) (p.2 2)] n
  else 0

/-- **The sum over the configurations of two vertices** (B:518-521), coefficient of `tⁿ`. -/
def twoVertexSum (b : ℕ) {k₁ k₂ : ℕ} (V₁ : (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ)
    (V₂ : (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ) (L : Fin 3 → TKer N JSite JSite)
    (w : (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ) (n : Fin 3) : ℝ :=
  ∑' p, twoVertexSummand b V₁ V₂ L w n p

/-! ## The root -/

/-- **The root of M3** (`YMFlow.M3.Root.Stmt`, shape `N ε K`): `51/121` is the two-loop number of the construction,
the hypothesis `h51` of M2's `coreMain_of_M2` (11:467-474, 03:98-101). -/
def Root.Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := K.IsTwoLoopNumber (51 / 121)

/-- **The composition of the root** from M2's p.perturbative (`PerturbativeForm`) and the value of `a_{∞,2}` given
by p.twoloop for every flow of order `q ≥ 2`. -/
theorem root_of_twoLoop (K : Construction N ε) (hP : M2.PerturbativeForm K)
    (hT : ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q,
      Fd.ainf 2 = -(51 / 121 * kappa N ^ 2 * Real.log K.b)) :
    Root.Stmt N ε K := by
  obtain ⟨θ, hθ⟩ := M2.twoLoop_of_perturbative K hP
  obtain ⟨Fd⟩ := hP.1 2 (by norm_num)
  have h1 := hθ.ainf_eq Fd le_rfl
  have h2 := hT 2 le_rfl Fd
  have hk := K.kappaSqLog_pos
  have e : θ * (kappa N ^ 2 * Real.log K.b) = 51 / 121 * (kappa N ^ 2 * Real.log K.b) := by
    linarith
  have hθ' : θ = 51 / 121 := mul_right_cancel₀ hk.ne' e
  subst hθ'
  exact hθ

end YMFlow.M3
