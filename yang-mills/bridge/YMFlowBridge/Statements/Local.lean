/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7); nothing is copied from it.
-/
import YMFlowBridge.Defs.Cover
import YM.RG.Block

/-!
# T4. Local box lemmas

All statements are in OpenAI's carriers, for an arbitrary gauge record `G`, kernel choices `C` with
`P.Branches C G` where needed, a patch `P` (block factor `b = P.L`, `r = P.J` smoothings) and an axis `i`. The box
`B_i = boxSites P i`, its links `boxLinks P i` and plaquettes `boxFaces P i`, the cover formula `coverPred`, the
route gauge `routeGauge` and the transformed field `routeFixed` are those of `Bridge/Defs/Cover.lean`.

A fuller form of T4.4 also lists "The same bound holds on every torus whose side is a multiple of b, for the
composite with the read map." `YMFlow.Construction` bounds the derivatives of `q_i` on fields of `ℤ⁴` only
(`q_bound`), so that sentence is not a target here.
-/

noncomputable section

namespace Bridge

open YM YM.Lattice YM.RG YM.Wilson

/-- **T4.0. Read identity** (restates the private `reads_at` of
YM/Next/FLUCTUATIONS/Prediction.lean:77): on a torus, the connector and the prediction of OpenAI's step at
the coarse link `(y, i)` are the cover formula applied to the field read at the embedded fine point `b y`, with
the frame tags at `y` and `y + e_i` and the link tag at `(y, i)`. -/
def T4_0.Stmt : Prop :=
  ∀ {G : Gauge} {c f : Lattice.Side} (S : StepData c f) (U : Config G f) (k : S.Choices) (y : Site c)
    (i : Axis),
    S.connector U k.1 (y, i) =
        coverConnector S.kernel S.patch i (expandAt (S.ratio.embed y) U) (k.1 y) (k.1 (y + step i)) ∧
      S.prediction U k (y, i) =
        coverPred S.kernel S.patch i (expandAt (S.ratio.embed y) U) (k.1 y) (k.1 (y + step i)) (k.2 (y, i))

/-- **T4.1. Covariance and locality**: for a gauge transformation `g` of the cover,
`q_i(g·U; l, r', z) = g(0) q_i(U; l, r', z) g(b e_i)⁻¹`, the frame masses at both ends and the predictor mass are
unchanged, and `q_i` and its three masses depend only on the links of `B_i`. -/
def T4_1.Stmt : Prop :=
  ∀ {G : Gauge} (C : KernelChoices) (P : Patch), P.Branches C G → ∀ i : Axis,
    (∀ (g : Cover → G.El) (U : CoverConfig G) (l r : P.FrameTag) (z : P.Points),
      coverPred C P i (gauge g U) l r z = g 0 * coverPred C P i U l r z * (g (bondShift P i))⁻¹ ∧
      P.frameMass C (gauge g U) l = P.frameMass C U l ∧
      P.frameMass C (translate (bondShift P i) (gauge g U)) r =
        P.frameMass C (translate (bondShift P i) U) r ∧
      P.predictorMass C (coverConnector C P i (gauge g U) l r) z =
        P.predictorMass C (coverConnector C P i U l r) z) ∧
    ∀ (l r : P.FrameTag) (z : P.Points),
      LocalOn (↑(boxSites P i) : Set Cover) (fun U : CoverConfig G => coverPred C P i U l r z) ∧
      LocalOn (↑(boxSites P i) : Set Cover) (fun U : CoverConfig G => P.frameMass C U l) ∧
      LocalOn (↑(boxSites P i) : Set Cover)
        (fun U : CoverConfig G => P.frameMass C (translate (bondShift P i) U) r) ∧
      LocalOn (↑(boxSites P i) : Set Cover)
        (fun U : CoverConfig G => P.predictorMass C (coverConnector C P i U l r) z)

/-- **T4.2. Plaquettes to links**: there is `C_B` such that if every plaquette of `B_i` has chord
at most `δ`, then every link of `B_i` of the field transformed by the route gauge `g_U` has chord at most `C_B δ`. -/
def T4_2.Stmt : Prop :=
  ∀ (G : Gauge) (P : Patch) (i : Axis), ∃ CB : ℝ, ∀ (δ : ℝ), 0 ≤ δ → ∀ U : CoverConfig G,
    (∀ p ∈ boxFaces P i, G.chord (faceValue U p) ≤ δ) →
      ∀ e ∈ boxLinks P i, G.chord (routeFixed U e) ≤ CB * δ

/-- **T4.3. Analytic germ**: there is `s > 0` such that, on the open set of cover fields whose
links in `B_i` have chord `< s`, all `q_i(U; l, r', z)` are equal, and their matrix is infinitely differentiable
in the left-increment chart on the links of `B_i`. (The Core needs only `C^∞`.) -/
def T4_3.Stmt : Prop :=
  ∀ {G : Gauge} (C : KernelChoices) (P : Patch), P.Branches C G → ∀ i : Axis, ∃ s : ℝ, 0 < s ∧
    (∀ U : CoverConfig G, LinkSmall P i s U → ∀ (l r : P.FrameTag) (z : P.Points),
      coverPred C P i U l r z = coverPred₀ C P i U) ∧
    ∀ U : CoverConfig G, LinkSmall P i s U →
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coverChart (coverPredMat C P i) (boxLinks P i) U) 0

/-- **T4.4a. Tag independence on the small-plaquette locus**: there is `δ > 0`
such that, where every plaquette of `B_i` has chord `< δ`, every `q_i(U; l, r', z)` equals the value at the
default tags. (Proof: choose `C_B δ < s` from T4.2, T4.3 and use T4.1 with `g_U(0) = 1`, so that
`q_i(U) = q⁰(g_U·U) g_U(b e_i)`.) -/
def T4_4a.Stmt : Prop :=
  ∀ {G : Gauge} (C : KernelChoices) (P : Patch), P.Branches C G → ∃ δ : ℝ, 0 < δ ∧ ∀ i : Axis,
    TagIndep (G := G) C P i δ

/-- **T4.4b. Smoothness on the small-plaquette locus** ("which is real analytic"): there is `δ > 0`
such that the matrix of `q_i` at the default tags is `C^∞` in the left-increment chart on the links of `B_i` at
every cover field whose plaquettes in `B_i` have chord `< δ`. (Proof: `Q⁰_i(U) = q⁰(g_U·U) g_U(b e_i)` from T4.4a;
`g_U` and the links of `g_U·U` are products of finitely many links, and T4.3.) -/
def T4_4b.Stmt : Prop :=
  ∀ {G : Gauge} (C : KernelChoices) (P : Patch), P.Branches C G → ∃ δ : ℝ, 0 < δ ∧ ∀ i : Axis,
    NativeSmoothOn (G := G) C P i δ

/-- **T4.4c. Bounds on the compact locus** ("For each j there is C′_j such that the j-th
derivative ... has norm at most C′_j whenever |U(p)| ≤ δ₀ on B_i"): if the matrix of `q_i` is `C^∞` on the open
locus of chord `< δ`, then for every `δ₀ < δ` the derivatives of every order at `0` of the chart are bounded,
uniformly on the closed locus of chord `≤ δ₀`. (Proof: the closed locus is compact in the finite box; the derivatives
at `0` of the native chart depend continuously on the centre, because the chart centred at a nearby field is the
chart at the first one composed with a smooth change of variables, the translated local logarithm of OpenAI's chart
(`plog`, YM/Gauge/Chart.lean:150-164). T10.0 is not used: it concerns real functions of Core fields, while this
statement concerns the matrix of OpenAI's prediction on cover configurations.) -/
def T4_4c.Stmt : Prop :=
  ∀ {G : Gauge} (C : KernelChoices) (P : Patch) (i : Axis) (δ : ℝ), NativeSmoothOn (G := G) C P i δ →
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < δ → ∃ Cq : ℕ → ℝ, ∀ U : CoverConfig G,
      (∀ p ∈ boxFaces P i, G.chord (faceValue U p) ≤ δ₀) → ∀ k : ℕ,
        ‖iteratedFDeriv ℝ k (coverChart (coverPredMat C P i) (boxLinks P i) U) 0‖ ≤ Cq k

end Bridge
