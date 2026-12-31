module

public import YMFlow.M3.Statements.Common

/-!
# M3 statements, part of `Joint`: x.retained

The new node x.retained: the claim of the paper that at the end `ϑ = 1` of the joint construction the retained
vertices are those of one lattice. Line numbers are those of the paper's `B-twoloop.tex`, as in the other M3
statements (in `paper/` they are two lines earlier for B:72-434 and four lines earlier from B:437 on).
* B:437 (in the text of x.joint): "Modulo `t³`, a derivative of order `l` at `U^{(t)}` depends only on the derivatives
  at the flat field of the orders at most `l+2`, through the insertion of `tA^{(1)}` … So, by (e.reproduction), the
  derivatives at `U^{(t)}` of `F_0` of the orders at most four and of `F_1` of the orders at most two are, modulo `t³`,
  those of `W_{∞,0}` and of `W_{∞,1} + a_{∞,1}W_{∞,0}`."
* B:576-601 (Step 2 of the proof of l.ends): the retained vertices `Φ'''_{rrr}`, `Φ̄''''` (B:578) and the derivatives
  `𝒲_r + ½Tr(𝒢_gΦ'''_{ggr})`, `𝒲̄''` (B:581, B:601) of the one-loop energy are the derivatives at zero of the classical
  energy `Φ̄` and of the one-loop energy `𝒲̄` of the retained field (B:587); `𝒲` contains the first diagonal block of
  the ghosts, `-log det(𝒟∘*𝒟_f(A))` up to a constant (B:574).
* B:603: "At `ϑ=1` they are `F_0` and `F_1 - log 𝔥_c` … By the reproduction stated before (e.plus), the derivatives are
  those of `W_{∞,0}` and of `W_{∞,1} + a_{∞,1}W_{∞,0} - log 𝔥_c`."

Of these identities x.joint (7) states only the order two (`Ξ_c*𝒦Ξ_c = 𝒦_c`, B:449); x.reproduction states the limits
of the derivatives of the torus coefficients `F_h` at the flat field only. The proof of l.ends uses the identities
below at `ϑ = 1` (B:603-605, "at both ends the retained theory is that of one lattice"). `Joint.lean` is not
changed.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3

variable {N : ℕ} {ε : ℝ}

namespace Retained

section Objects

variable {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (J : JointData N)

/-! ## The entries (coefficients of `t⁰, t¹, t²`) -/

/-- A fine field label as a joint label: a slot of the gapped field (B:572, "the joint field is `Ξ_cB + (A∘,0)`"). -/
def fl (g : FLab N) : JLab N := (Sum.inl g.1, g.2)

/-- `Ξ_c(i,e)` (B:439): the entry of `Ξ_cB = (ĨB, B)` (AppBFun `XiC`, `Ĩ` of the joint data) at the joint label
`i` and the coarse label `e`. A retained slot `r` evaluated at the coarse label `e` is the column `Ξ_c(·,e)`. -/
def xi (i : JLab N) (e : FLab N) : Fin 3 → ℝ := fun m => (XiC (J.Itil K X)).lab m i e

/-- `𝒢_g(g,g') = 𝒢∘(g,g')` (B:572, "`𝒢_g = 𝒢∘`"; B:585, `Φ''_{gg}(0) = 𝒢_g⁻¹`) at two fine labels. -/
def gG (g g' : FLab N) : Fin 3 → ℝ := fun m => J.Go.lab m g g'

/-- `𝒟∘⁺(φ,k)` (B:417) at a gauge label `φ` and a fine label `k`: the first diagonal block `𝒟∘⁺𝒟_f(A)` of B:572 is the
identity at `A = 0`, so the derivatives of `-log det(𝒟∘⁺𝒟_f(A))` are the traces below with `𝒩 = 𝒟∘⁺`. Its rows at
the coarse points vanish (`IsGappedLapInv`), so these traces run over the internal functions. -/
def gN (φ : GLab N) (k : FLab N) : Fin 3 → ℝ := fun m => (DcircPlus K X J.So).lab m φ k

/-- `𝒟_{i₁⋯i_l}(k,φ)` (B:273, AppBLat `jointDker`) at a fine label `k`: the derivative of order `l` of the fine
component `𝒟_f(A)` of `𝒟(A,B)`. -/
def dF {l : ℕ} (is : Fin l → JLab N) (k : FLab N) (φ : GLab N) : Fin 3 → ℝ :=
  fun m => (jointDker K.b X is).lab m (fl k) φ

/-! ## (E3), (E4): the retained vertices of the classical energy -/

/-- The summand of `Φ'''_{rrr}` at the coarse labels `a` (B:576, B:595): `Φ'''(i₀,i₁,i₂)Ξ_c(i₀,a₀)Ξ_c(i₁,a₁)Ξ_c(i₂,a₂)`,
coefficient of `tⁿ`. -/
def cubicTerm (a : Fin 3 → FLab N) (i : Fin 3 → JLab N) (n : Fin 3) : ℝ :=
  coefProd ![xi K X J (i 0) (a 0), xi K X J (i 1) (a 1), xi K X J (i 2) (a 2), jointPhiVert K W0 X i] n

/-- The summand of `Φ''''_{rrrr}` at the coarse labels `a` (B:578). -/
def quarticTerm (a : Fin 4 → FLab N) (i : Fin 4 → JLab N) (n : Fin 3) : ℝ :=
  coefProd ![xi K X J (i 0) (a 0), xi K X J (i 1) (a 1), xi K X J (i 2) (a 2), xi K X J (i 3) (a 3),
    jointPhiVert K W0 X i] n

/-- The summand of `⟨Φ'''_{g r₀ r₁}, 𝒢_gΦ'''_{g r₂ r₃}⟩` at the coarse labels `a` (B:578, "the pairings are over the
gapped slots"): at `x = (g, g', i)`, `Φ'''(g,i₀,i₁)Ξ_c(i₀,a₀)Ξ_c(i₁,a₁) 𝒢∘(g,g') Φ'''(g',i₂,i₃)Ξ_c(i₂,a₂)Ξ_c(i₃,a₃)`. -/
def pairTerm (a : Fin 4 → FLab N) (x : FLab N × FLab N × (Fin 4 → JLab N)) (n : Fin 3) : ℝ :=
  let g := x.1
  let g' := x.2.1
  let i := x.2.2
  coefProd ![jointPhiVert K W0 X ![fl g, i 0, i 1], xi K X J (i 0) (a 0), xi K X J (i 1) (a 1), gG J g g',
    jointPhiVert K W0 X ![fl g', i 2, i 3], xi K X J (i 2) (a 2), xi K X J (i 3) (a 3)] n

/-- The three ways of grouping the four retained slots into two pairs (B:583): `{0,1}{2,3}`, `{0,2}{1,3}`, `{0,3}{1,2}`,
each as the order of the slots in `pairTerm`. -/
def groupings : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 1, 2]]

/-! ## (W1), (W2): the derivatives of the one-loop energy -/

/-- The summand of `𝒲_r` (B:601) at the coarse label `e`: `∂_i𝒲 Ξ_c(i,e)`, `𝒲 = W_{∞,1} - log 𝔥` of the joint space
(AppBLat `jointWVert`: `W_{∞,1}` of the fine field and the Haar densities of both fields). -/
def oneW (e : FLab N) (i : JLab N) (n : Fin 3) : ℝ :=
  coefProd ![xi K X J i e, jointWVert K W1 H X ![i]] n

/-- The summand of the derivative of the ghost block of `𝒲` (B:574) in the slot `r`: at `x = (i, φ, k)`,
`Ξ_c(i,e) 𝒟∘⁺(φ,k) 𝒟_i(k,φ)`; the derivative is minus the sum (`-Tr(𝒟∘⁺𝒟_i)`, the ghost term of (e.tadpole)). -/
def oneGhost (e : FLab N) (x : JLab N × GLab N × FLab N) (n : Fin 3) : ℝ :=
  let i := x.1
  let φ := x.2.1
  let k := x.2.2
  coefProd ![xi K X J i e, gN K X J φ k, dF K X ![i] k φ] n

/-- The summand of `Tr(𝒢_gΦ'''_{ggr})` (B:601) at the coarse label `e`: at `x = (i, g, g')`,
`Ξ_c(i,e) 𝒢∘(g,g') Φ'''(i,g',g)` (the order of the slots of (e.tadpole)). -/
def oneLoop (e : FLab N) (x : JLab N × FLab N × FLab N) (n : Fin 3) : ℝ :=
  let i := x.1
  let g := x.2.1
  let g' := x.2.2
  coefProd ![xi K X J i e, gG J g g', jointPhiVert K W0 X ![i, fl g', fl g]] n

/-- The summand of `𝒲_{rr}` (B:581) at the coarse labels `a`, without the ghost block. -/
def twoW (a : Fin 2 → FLab N) (i : Fin 2 → JLab N) (n : Fin 3) : ℝ :=
  coefProd ![xi K X J (i 0) (a 0), xi K X J (i 1) (a 1), jointWVert K W1 H X i] n

/-- The summand of `Tr(𝒟∘⁺𝒟_{rr})` (the second derivative of the ghost block, first part; it enters with the sign
`-`): at `x = (i, φ, k)`, `Ξ_c(i₀,a₀)Ξ_c(i₁,a₁) 𝒟∘⁺(φ,k) 𝒟_{i₀i₁}(k,φ)`. -/
def twoGhost (a : Fin 2 → FLab N) (x : (Fin 2 → JLab N) × GLab N × FLab N) (n : Fin 3) : ℝ :=
  let i := x.1
  let φ := x.2.1
  let k := x.2.2
  coefProd ![xi K X J (i 0) (a 0), xi K X J (i 1) (a 1), gN K X J φ k, dF K X i k φ] n

/-- The summand of `Tr(𝒟∘⁺𝒟_{r}𝒟∘⁺𝒟_{r})` (the second derivative of the ghost block, second part; sign `+`): at
`x = (i, φ, k, φ', k')`, `Ξ_c(i₀,a₀)Ξ_c(i₁,a₁) 𝒟∘⁺(φ,k)𝒟_{i₀}(k,φ')𝒟∘⁺(φ',k')𝒟_{i₁}(k',φ)`. -/
def twoGhostSq (a : Fin 2 → FLab N) (x : (Fin 2 → JLab N) × GLab N × FLab N × GLab N × FLab N) (n : Fin 3) : ℝ :=
  let i := x.1
  let φ := x.2.1
  let k := x.2.2.1
  let φ' := x.2.2.2.1
  let k' := x.2.2.2.2
  coefProd ![xi K X J (i 0) (a 0), xi K X J (i 1) (a 1), gN K X J φ k, dF K X ![i 0] k φ', gN K X J φ' k',
    dF K X ![i 1] k' φ] n

/-- The summand of `Tr(𝒢_gΦ''''_{ggrr})` (B:581): at `x = (i, g, g')`, `Ξ_c(i₀,a₀)Ξ_c(i₁,a₁) Φ''''(i₀,i₁,g,g') 𝒢∘(g,g')`. -/
def twoQuartic (a : Fin 2 → FLab N) (x : (Fin 2 → JLab N) × FLab N × FLab N) (n : Fin 3) : ℝ :=
  let i := x.1
  let g := x.2.1
  let g' := x.2.2
  coefProd ![xi K X J (i 0) (a 0), xi K X J (i 1) (a 1), jointPhiVert K W0 X ![i 0, i 1, fl g, fl g'], gG J g g'] n

/-- The summand of `Tr(𝒢_gΦ'''_{ggr}𝒢_gΦ'''_{ggr})` (B:581): at `x = (i, g)`,
`Ξ_c(i₀,a₀)Ξ_c(i₁,a₁) 𝒢∘(g₀,g₁)Φ'''(i₀,g₁,g₂)𝒢∘(g₂,g₃)Φ'''(i₁,g₃,g₀)`. -/
def twoLoop (a : Fin 2 → FLab N) (x : (Fin 2 → JLab N) × (Fin 4 → FLab N)) (n : Fin 3) : ℝ :=
  let i := x.1
  let g := x.2
  coefProd ![xi K X J (i 0) (a 0), xi K X J (i 1) (a 1), gG J (g 0) (g 1), jointPhiVert K W0 X ![i 0, fl (g 1), fl (g 2)],
    gG J (g 2) (g 3), jointPhiVert K W0 X ![i 1, fl (g 3), fl (g 0)]] n

/-- The summand of `⟨∂_g𝒲, 𝒢_gΦ'''_{grr}⟩` (part of `⟨𝔭^g, 𝒢_gΦ'''_{grr}⟩`, B:576, B:581): at `x = (g, g', i)`,
`∂_g𝒲 𝒢∘(g,g') Φ'''(g',i₀,i₁)Ξ_c(i₀,a₀)Ξ_c(i₁,a₁)`, `𝒲` without the ghost block. -/
def tadW (a : Fin 2 → FLab N) (x : FLab N × FLab N × (Fin 2 → JLab N)) (n : Fin 3) : ℝ :=
  let g := x.1
  let g' := x.2.1
  let i := x.2.2
  coefProd ![jointWVert K W1 H X ![fl g], gG J g g', jointPhiVert K W0 X ![fl g', i 0, i 1], xi K X J (i 0) (a 0),
    xi K X J (i 1) (a 1)] n

/-- The summand of `⟨Tr(𝒟∘⁺𝒟_g), 𝒢_gΦ'''_{grr}⟩` (the ghost block in `∂_g𝒲`, which is `-Tr(𝒟∘⁺𝒟_g)`): at
`x = (g, g', i, φ, k)`, `𝒟∘⁺(φ,k)𝒟_g(k,φ) 𝒢∘(g,g') Φ'''(g',i₀,i₁)Ξ_c(i₀,a₀)Ξ_c(i₁,a₁)`. -/
def tadGhost (a : Fin 2 → FLab N) (x : FLab N × FLab N × (Fin 2 → JLab N) × GLab N × FLab N) (n : Fin 3) : ℝ :=
  let g := x.1
  let g' := x.2.1
  let i := x.2.2.1
  let φ := x.2.2.2.1
  let k := x.2.2.2.2
  coefProd ![gN K X J φ k, dF K X ![fl g] k φ, gG J g g', jointPhiVert K W0 X ![fl g', i 0, i 1], xi K X J (i 0) (a 0),
    xi K X J (i 1) (a 1)] n

/-- The summand of `⟨Tr(𝒢_gΦ'''_{ggg}), 𝒢_gΦ'''_{grr}⟩` (B:576, B:581): at `x = (g, g', i, h, h')`,
`𝒢∘(h,h')Φ'''(g,h',h) 𝒢∘(g,g') Φ'''(g',i₀,i₁)Ξ_c(i₀,a₀)Ξ_c(i₁,a₁)`. -/
def tadLoop (a : Fin 2 → FLab N) (x : FLab N × FLab N × (Fin 2 → JLab N) × FLab N × FLab N) (n : Fin 3) : ℝ :=
  let g := x.1
  let g' := x.2.1
  let i := x.2.2.1
  let h := x.2.2.2.1
  let h' := x.2.2.2.2
  coefProd ![gG J h h', jointPhiVert K W0 X ![fl g, fl h', fl h], gG J g g', jointPhiVert K W0 X ![fl g', i 0, i 1],
    xi K X J (i 0) (a 0), xi K X J (i 1) (a 1)] n

/-! ## The four clauses -/

/-- **(E3)** (B:595 with B:603, B:437): at all coarse labels `a` and orders `n ≤ 2`, the sum over the joint labels of
`cubicTerm` converges absolutely, and `Φ'''_{rrr}`, the third derivative of `Φ̄` at zero, is the third derivative of
`W_{∞,0}` at `U^{(t)}` on the coarse lattice (AppBLat `phiVert`). -/
def Cubic : Prop :=
  ∀ (a : Fin 3 → FLab N) (n : Fin 3),
    Summable (fun i => |cubicTerm K W0 X J a i n|) ∧
      ∑' i, cubicTerm K W0 X J a i n = phiVert W0.toLocalTerms X a n

/-- **(E4)** (B:578, B:595 with B:603, B:437): the sums of `quarticTerm` and of the three `pairTerm`s converge
absolutely, and `Φ̄'''' = Φ''''_{rrrr} - Σ⟨Φ'''_{grr}, 𝒢_gΦ'''_{grr}⟩` is the fourth derivative of `W_{∞,0}` at `U^{(t)}`. -/
def Quartic : Prop :=
  ∀ (a : Fin 4 → FLab N) (n : Fin 3),
    Summable (fun i => |quarticTerm K W0 X J a i n|) ∧
      (∀ k : Fin 3, Summable (fun x => |pairTerm K W0 X J (a ∘ groupings k) x n|)) ∧
      ∑' i, quarticTerm K W0 X J a i n - ∑ k : Fin 3, ∑' x, pairTerm K W0 X J (a ∘ groupings k) x n =
        phiVert W0.toLocalTerms X a n

/-- **(W1)** (B:601 with B:574, B:603, B:437): at every coarse label `e` the sums converge absolutely, and the first
derivative `𝒲_r + ½Tr(𝒢_gΦ'''_{ggr})` of `𝒲̄` at zero (`𝒲` with the ghost block `-log det(𝒟∘⁺𝒟_f(A))`) is the first
derivative of `W_{∞,1} - log 𝔥_c` at `U^{(t)}` on the coarse lattice (`calWVert`). The paper says
`W_{∞,1} + a_{∞,1}W_{∞,0} - log 𝔥_c`; the first derivative of `W_{∞,0}` at `U^{(t)}` vanishes (l.image (ii), an input of
this node), so the retained tadpole is the one-lattice tadpole of `W_{∞,1}` (l.ward (i); B:605). -/
def EnergyOne : Prop :=
  ∀ (e : FLab N) (n : Fin 3),
    Summable (fun i => |oneW K W1 H X J e i n|) ∧ Summable (fun x => |oneGhost K X J e x n|) ∧
      Summable (fun x => |oneLoop K W0 X J e x n|) ∧
      ∑' i, oneW K W1 H X J e i n - ∑' x, oneGhost K X J e x n + (1 / 2) * ∑' x, oneLoop K W0 X J e x n =
        calWVert W1.toLocalTerms H X ![e] n

/-- **(W2)** (B:581, B:601 with B:574, B:603, B:437; `a₁` is `a_{∞,1}`): at all coarse labels `a` the sums converge
absolutely, and
`𝒲̄'' = 𝒲_{rr} + ½Tr(𝒢_gΦ''''_{ggrr}) - ½Tr(𝒢_gΦ'''_{ggr}𝒢_gΦ'''_{ggr}) - ⟨𝔭^g, 𝒢_gΦ'''_{grr}⟩`, with
`𝔭^g = ∂_g𝒲 + ½Tr(𝒢_gΦ'''_{ggg})` and `𝒲` with the ghost block (whose derivatives are `-Tr(𝒟∘⁺𝒟_i)` and
`-Tr(𝒟∘⁺𝒟_{ij}) + Tr(𝒟∘⁺𝒟_i𝒟∘⁺𝒟_j)`), is the second derivative of `W_{∞,1} + a_{∞,1}W_{∞,0} - log 𝔥_c` at `U^{(t)}`. -/
def EnergyTwo (a₁ : ℝ) : Prop :=
  ∀ (a : Fin 2 → FLab N) (n : Fin 3),
    Summable (fun i => |twoW K W1 H X J a i n|) ∧ Summable (fun x => |twoGhost K X J a x n|) ∧
      Summable (fun x => |twoGhostSq K X J a x n|) ∧ Summable (fun x => |twoQuartic K W0 X J a x n|) ∧
      Summable (fun x => |twoLoop K W0 X J a x n|) ∧ Summable (fun x => |tadW K W0 W1 H X J a x n|) ∧
      Summable (fun x => |tadGhost K W0 X J a x n|) ∧ Summable (fun x => |tadLoop K W0 X J a x n|) ∧
      ∑' i, twoW K W1 H X J a i n - ∑' x, twoGhost K X J a x n + ∑' x, twoGhostSq K X J a x n +
          (1 / 2) * ∑' x, twoQuartic K W0 X J a x n - (1 / 2) * ∑' x, twoLoop K W0 X J a x n -
          (∑' x, tadW K W0 W1 H X J a x n - ∑' x, tadGhost K W0 X J a x n +
            (1 / 2) * ∑' x, tadLoop K W0 X J a x n) =
        calWVert W1.toLocalTerms H X a n + a₁ * phiVert W0.toLocalTerms X a n

end Objects

/-- **x.retained** (new node; the claim of B:437 with B:576-603 at `ϑ = 1`): for a flow of order `q ≥ 2`
(`W_{∞,h} = Fd.Winf h`, `a_{∞,1} = Fd.ainf 1`), a unit `X`, joint data whose gapped part is valid (`ValidGap`: the
inverse `(𝒟∘*𝒟∘)⁻¹`, `𝒢∘` and an interpolation `𝓘`, the data of `Ĩ`, `Ξ_c` and of the gapped field) and a Haar chart,
the retained vertices of the joint space at `ϑ = 1`, modulo `t³`, are those of the coarse lattice, and every sum
converges absolutely. The retained field is `Ξ_cB` (B:572); its slots are the columns `Ξ_c(·,e)`; the gapped slots are
the fine labels, paired by `𝒢_g = 𝒢∘`. No constant; the quantifiers in the order of x.joint and l.ends.

Clause map (Lean → paper):
* `∀ q, 2 ≤ q → ∀ Fd` — the flow and its limits (B:6; as x.joint, x.reproduction);
* `∀ X, ‖X‖ = 1` — the unit of `U^{(t)}` (B:89); `∀ J, J.ValidGap` — `𝒮∘`, `𝒢∘`, `𝓘` of s.joint (B:406-432), the
  defining predicates of x.joint, which states their existence; `∀ H` — the Haar chart of `𝔥` (B:27);
* `Cubic` (E3) — B:595 "the third derivative of `Φ̄` at zero is `Φ'''_{rrr}`" with B:603 "at `ϑ=1` they are `F_0` …
  the derivatives are those of `W_{∞,0}`" and B:437 (orders at most four of `F_0`); the absolute convergence of the
  sum (B:304, every sum of the functional converges absolutely);
* `Quartic` (E4) — B:578 (`Φ̄''''`, "the sum is over the three ways of grouping the four retained slots into two
  pairs, and the pairings are over the gapped slots", B:583; `groupings`), B:595 ("the fourth is `Φ̄''''`"), B:603,
  B:437;
* `EnergyOne` (W1) — B:601 "The first derivative of `𝒲̄` at zero is `𝒲_r + ½Tr(𝒢_gΦ'''_{ggr})`", with `𝒲` containing
  the first ghost block (B:574, "In this proof we add it to `𝒲`"), and B:603 "`F_1 - log 𝔥_c` … the derivatives are
  those of … `W_{∞,1} + a_{∞,1}W_{∞,0} - log 𝔥_c`", B:437 (orders at most two of `F_1`), with (d);
* `EnergyTwo` (W2) — B:581 (`𝒲̄''`), B:576 (`𝔭^g`), B:601, B:603, B:437.
Differences: (a) the paper's derivatives are functions of `t` modulo `t³` (B:437); here their coefficients of
`t⁰,t¹,t²`, with `coefProd` for the products. (b) Each derivative is written as the sum of its absolutely convergent families of
summands, over all their labels at once (`Summable` of the absolute values), so that every arrangement of the sums
converges to the same value; the paper writes the traces and pairings as iterated sums. (c) The ghost block
`-log det(𝒟∘*𝒟_f(A))` (B:574) is written through its derivatives at `A = 0` (`oneGhost`, `twoGhost`, `twoGhostSq`,
`tadGhost`): `𝒟∘⁺𝒟_f(0)` is the identity on the internal functions, so they are traces with `𝒟∘⁺` (B:574, "derivatives
of `-Tr log(𝒩𝒟(A))`"; the ghost terms of (e.tadpole) and (e.cut)). (d) `-log 𝔥_c` is in `jointWVert` (the Haar
density of the coarse field) and in `calWVert` on the right side; `a_{∞,1}W_{∞,0}` is `a₁ • phiVert` at order two; at
order one its term `a_{∞,1}∂W_{∞,0}(U^{(t)})` is zero by l.image (ii) and is omitted, so that (W1) has the form in which
l.ends uses it (the retained tadpole is that of l.ward (i), which l.ends has and which is stated for `W_{∞,1}` only).
(e) The order two of `Φ̄` is x.joint (7) and is not repeated. The end `ϑ = 0` (B:603, first sentences) is proved
inside l.ends and is not part of this node.
Inputs (graph edges): x.joint, x.reproduction; M2 l.criticalfield, l.fixedfield, l.image, x.laplaceradius; M1 F2_5.
User: l.ends (B:603-605). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 → ∀ J : JointData N,
    J.ValidGap K (Fd.Winf 0) X → ∀ H : HaarChart N,
      Cubic K (Fd.Winf 0) X J ∧ Quartic K (Fd.Winf 0) X J ∧
        EnergyOne K (Fd.Winf 0) (Fd.Winf 1) H X J ∧
        EnergyTwo K (Fd.Winf 0) (Fd.Winf 1) H X J (Fd.ainf 1)

end Retained

end YMFlow.M3
