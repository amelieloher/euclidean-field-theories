/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7). `coverPred` restates the private definition
`predictionAt` of YM/Next/FLUCTUATIONS/Prediction.lean:62-64 (with `bondShift`, `alongBond` of lines 30-31).
-/
import YM.RG.Patch
import YM.Lattice.Support
import YM.RG.Masks

/-!
# The cover formula of the block average on one box (targets T4.0-T4.4c)

"For a patch P with P.L = b and P.J = r, the box B is box(P.radius), the box of
radius (r+3)b. For an axis i, B_i is the smallest coordinate rectangle that contains B and b e_i + B. A cover
box field assigns elements of G to the positive links with both endpoints in B_i. For such a field U and tags
l, r′ (frame tags at the two endpoints) and z (predictor tag), q_i(U; l, r′, z) is the value of the native
prediction formula at the coarse link (0, i)."

Here a cover field is a full OpenAI cover configuration `CoverConfig G = Links ℤ G.El`; the statements say
which links are read (`T4_1.Stmt`), so a box field is any cover field up to its values outside `B_i`.

Definitions:
* `coverPred C P i U l r z` — `q_i(U; l, r′, z)`: the predictor `P.predict C` of the connector built from the
  frame at `0` with tag `l`, the straight product of length `b` along axis `i`, and the frame at `b e_i` with
  tag `r` (the frame of the translated field `translate (b e_i) U`).
* `coverConnector`, and the three tag masses `frameMass C U l`, `frameMass C (translate (b e_i) U) r`,
  `predictorMass C (coverConnector …) z`.
* `boxSites P i` (= `B_i`), `boxLinks P i` (positive links with both end points in `B_i`), `boxFaces P i`
  (plaquettes with all four corners in `B_i`).
* `routeGauge U x` — `g_U(x)`, the product of `U` along the coordinate-ordered route (order `0,1,2,3`) from `0`
  to `x`; the transformed field `routeFixed U = gauge g_U U` has the links `g_U(x) U_(x,j) g_U(x+e_j)⁻¹`.
* `PlaqSmall P i δ U` (every plaquette of `B_i` has chord `< δ`), `LinkSmall P i s U` (every link of `B_i` has
  chord `< s`), `coverChart` (the left-increment chart on the links of `B_i`), `TagIndep`, `NativeSmoothOn`.

**Characterisation.** `coverPred` is, by T4.0 (`T4_0.Stmt`), the value of OpenAI's
`StepData.prediction` at a coarse link, read at the embedded fine site.
-/

noncomputable section

namespace Bridge

open YM YM.Lattice YM.RG YM.Wilson

variable {G : Gauge}

/-- The cover vector `b e_i` (`bondShift` of Prediction.lean:31, via `centerRoot`). -/
def bondShift (P : Patch) (i : Axis) : Cover := P.L.val • step i

/-- The straight walk of length `b` along axis `i` (`alongBond` of Prediction.lean:30). -/
def alongBond (P : Patch) (i : Axis) : Walk := List.replicate P.L.val (posDir i)

/-- The connector of the coarse link `(0, i)` on the cover, for frame tags `l` at `0` and `r` at `b e_i`. -/
def coverConnector (C : KernelChoices) (P : Patch) (i : Axis) (U : CoverConfig G) (l r : P.FrameTag) :
    P.Connector G :=
  fun x => P.frame C U l x * travel U x.val (alongBond P i) *
    (P.frame C (translate (bondShift P i) U) r x)⁻¹

/-- `q_i(U; l, r′, z)`: the native prediction at the coarse link `(0, i)` read on the cover
(the private `predictionAt` of YM/Next/FLUCTUATIONS/Prediction.lean:62). -/
def coverPred (C : KernelChoices) (P : Patch) (i : Axis) (U : CoverConfig G) (l r : P.FrameTag)
    (z : P.Points) : G.El :=
  P.predict C (coverConnector C P i U l r) z

/-- The default tags: the centre with the identity order, and the centre point. -/
def defaultTag (P : Patch) : P.FrameTag := (P.center, 1)

/-- The value of `q_i` at the default tags; on the small-plaquette locus every tag gives this value
(`TagIndep`). -/
def coverPred₀ (C : KernelChoices) (P : Patch) (i : Axis) (U : CoverConfig G) : G.El :=
  coverPred C P i U (defaultTag P) (defaultTag P) P.center

/-- The box `B_i`: the smallest coordinate rectangle containing `box (P.radius)` and `b e_i + box (P.radius)`
. -/
def boxSites (P : Patch) (i : Axis) : Finset Cover :=
  Finset.Icc (fun _ => -(P.radius : ℤ)) (fun j => (P.radius : ℤ) + if j = i then (P.L.val : ℤ) else 0)

/-- The positive links with both end points in `B_i`. -/
def boxLinks (P : Patch) (i : Axis) : Finset (Edge Cover) := by
  classical
  exact ((boxSites P i) ×ˢ (Finset.univ : Finset Axis)).filter fun e => e.1 + step e.2 ∈ boxSites P i

/-- The plaquettes (OpenAI's `Face ℤ`) with all four corners in `B_i`. -/
def boxFaces (P : Patch) (i : Axis) : Finset (Face ℤ) := by
  classical
  exact ((boxSites P i) ×ˢ (Finset.univ : Finset PlaqAxes)).filter
    fun p => ∀ y ∈ visits p.1 (square p.2.val.1 p.2.val.2), y ∈ boxSites P i

/-- `g_U(x)`: the product of `U` along the route from `0` to `x` which changes the coordinates in the order
`0, 1, 2, 3` ("g_U(x) is the product along the coordinate-ordered route from 0 to x"). -/
def routeGauge (U : CoverConfig G) (x : Cover) : G.El := travel U 0 (route 0 x 1)

/-- The field transformed by `g_U`: the link `(x, j)` becomes `g_U(x) U_(x,j) g_U(x+e_j)⁻¹`, the holonomy of the
closed path `0 → x → x+e_j → 0` (A-correspondence.tex:57, "The transformed field has the link variables
$g(x)U_{(x,j)}g(x+e_j)^{-1}$"). (Corrected on 17 December: the first version used `g_U⁻¹`, whose links are not
holonomies of closed paths.) -/
def routeFixed (U : CoverConfig G) : CoverConfig G := gauge (routeGauge U) U

/-- Every plaquette of `B_i` has chord `< δ`. -/
def PlaqSmall (P : Patch) (i : Axis) (δ : ℝ) (U : CoverConfig G) : Prop :=
  ∀ p ∈ boxFaces P i, G.chord (faceValue U p) < δ

/-- Every link of `B_i` has chord `< s`. -/
def LinkSmall (P : Patch) (i : Axis) (s : ℝ) (U : CoverConfig G) : Prop :=
  ∀ e ∈ boxLinks P i, G.chord (U e) < s

/-- The left-increment chart on a finite set `S` of cover links: `v ↦ F(exp(v) U)`, with `exp(v)` acting on
the links of `S` only (OpenAI's `increment` on the cover, restricted to `S`). -/
def coverChart {X : Type} (F : CoverConfig G → X) (S : Finset (Edge Cover)) (U : CoverConfig G) :
    (S → G.Color) → X :=
  fun v => F fun e => if h : e ∈ S then G.lieExp (v ⟨e, h⟩) * U e else U e

/-- The matrix entries of `q_i` at the default tags, as a function of a cover field. -/
def coverPredMat (C : KernelChoices) (P : Patch) (i : Axis) (U : CoverConfig G) :
    Fin G.repDim → Fin G.repDim → ℂ :=
  fun s t => G.mat (coverPred₀ C P i U) s t

/-- On the plaquette locus `{every plaquette of B_i has chord < δ}` all tags give the same value
("every q_i(U; l, r′, z) equals Q⁰_i(U)"). -/
def TagIndep (C : KernelChoices) (P : Patch) (i : Axis) (δ : ℝ) : Prop :=
  ∀ U : CoverConfig G, PlaqSmall P i δ U → ∀ l r : P.FrameTag, ∀ z : P.Points,
    coverPred C P i U l r z = coverPred₀ C P i U

/-- On the plaquette locus the matrix of `q_i` is infinitely differentiable in the left-increment chart on
the links of `B_i`, at every point ("which is real analytic"; the Core needs `C^∞`). -/
def NativeSmoothOn (C : KernelChoices) (P : Patch) (i : Axis) (δ : ℝ) : Prop :=
  ∀ U : CoverConfig G, PlaqSmall P i δ U →
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coverChart (coverPredMat C P i) (boxLinks P i) U) 0

end Bridge
