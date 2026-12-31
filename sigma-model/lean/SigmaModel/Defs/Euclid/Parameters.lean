module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Parameter derivatives and response tree weights
b.clk-stationary-coupling, P2:L2610–2641, L2652, L2679–2694.
Each derivative occurrence has its own label (Fin m); repeated actual coordinates
are allowed. Derivative envelopes include all mixed coordinate and parameter jets.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ContDiff ENNReal NNReal

namespace SigmaModel

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ℕ}

/-- Mixed coordinate partials, with a derivative occurrence for each list entry. -/
def euclidMixed (W : (κ → ℝ) → EuclidCoords ι d → ℝ) :
    List (κ ⊕ EuclidCoord ι d) → (κ → ℝ) → EuclidCoords ι d → ℝ
  | [], θ, z => W θ z
  | Sum.inl k :: J, θ, z => Bg.coordDeriv k (fun t => euclidMixed W J t z) θ
  | Sum.inr c :: J, θ, z => Bg.coordDeriv c (euclidMixed W J θ) z

def euclidJet (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (D : List κ) (C : List (EuclidCoord ι d)) :=
  euclidMixed W (D.map Sum.inl ++ C.map Sum.inr)

def euclidParamPartial (F : (κ → ℝ) → ℝ) : List κ → (κ → ℝ) → ℝ
  | [] => F
  | k :: J => Bg.coordDeriv k (euclidParamPartial F J)

/-- Local polynomial domination of a smooth parameter-dependent test. -/
def EuclidParamTest (U : Set (κ → ℝ)) (F : (κ → ℝ) → EuclidCoords ι d → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ Set.univ) ∧
  ∀ θ ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball θ r ⊆ U ∧
    ∀ J, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ t ∈ Metric.ball θ r, ∀ z, |euclidMixed F J t z| ≤ C * (1 + ‖z‖) ^ k

/-- The Hessian upper bound is locally uniform, and may grow with wall smoothing
or volume. The lower bound must be the same on the open parameter chart. -/
def EuclidFamily (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (γ : ℝ) : Prop :=
  EuclidParamTest U W ∧ (∀ θ ∈ U, EuclidPotential (W θ) γ) ∧
  ∀ θ ∈ U, ∃ r K : ℝ, 0 < r ∧ Metric.ball θ r ⊆ U ∧
    ∀ t ∈ Metric.ball θ r, ∀ z c e, |euclidHess (W t) z c e| ≤ K

/-- A scalar component envelope. All permutations of coordinate labels are allowed;
the explicit sums over components cost at most d² per tree edge. -/
def EuclidJetBound (b : ℝ) (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (θ : κ → ℝ)
    (m : ℕ) (p : ℝ≥0) (A : List κ → List ι → ℝ) : Prop :=
  (∀ D C, 0 ≤ A D C) ∧
  (∀ D D' C C', List.Perm D D' → List.Perm C C' → A D C = A D' C') ∧
  ∀ (D : List κ) (C : List (EuclidCoord ι d)), 1 ≤ D.length + C.length →
    D.length + C.length ≤ m →
    MemLp (euclidJet W D C θ) (p : ℝ≥0∞) (euclidLaw b (W θ)) ∧
    euclidLp (euclidLaw b (W θ)) p (euclidJet W D C θ) ≤ A D (C.map Prod.fst)

/-- Each non-root vertex names its unique edge to its parent. -/
abbrev EuclidTreeEdge (v : ℕ) := {k : Fin v // 0 < k.val}

/-- Rooted response trees, with the root carrying the last occurrence. An unlabeled
non-root vertex must have at least two children. This is exactly the exclusion
of the linearized term in P2:L2627–2633. Parents precede their children. -/
def EuclidTreeValid {v m : ℕ} (parent : Fin v → Fin v) (loc : Fin m → Fin v) : Prop :=
  (∀ k, k.val = 0 → parent k = k) ∧
  (∀ e : EuclidTreeEdge v, (parent e.1).val < e.1.val) ∧
  (∀ i, i.val = m - 1 → (loc i).val = 0) ∧
  (∀ k, 0 < k.val → (∀ i, loc i ≠ k) →
    2 ≤ (univ.filter (fun e : EuclidTreeEdge v => parent e.1 = k)).card)

/-- Orders and incident lists at a vertex. Order does not matter for smooth jets. -/
def euclidTreeExternal {v m : ℕ} (loc : Fin m → Fin v) (label : Fin m → κ)
    (k : Fin v) : List κ :=
  ((univ.filter (fun i => loc i = k)).toList).map label

def euclidTreeInternal {v : ℕ} (parent : Fin v → Fin v)
    (left right : EuclidTreeEdge v → ι) (k : Fin v) : List ι :=
  ((univ.filter (fun e : EuclidTreeEdge v => e.1 = k)).toList.map right) ++
    ((univ.filter (fun e : EuclidTreeEdge v => parent e.1 = k)).toList.map left)

/-- The number of external labels and incident edges, P2:L2637–2639. -/
def euclidTreeDegree {v m : ℕ} (parent : Fin v → Fin v) (loc : Fin m → Fin v)
    (k : Fin v) : ℕ :=
  (univ.filter (fun i => loc i = k)).card +
    (univ.filter (fun e : EuclidTreeEdge v => parent e.1 = k)).card +
    if k.val = 0 then 0 else 1

/-- The weight of one whole rooted tree, with independent sites at both ends of
every edge. Integrating a propagator costs K, and Hölder is at the vertices. -/
def euclidTreeWeight {v m : ℕ} (d : ℕ) (parent : Fin v → Fin v) (loc : Fin m → Fin v)
    (label : Fin m → κ) (K : ι → ι → ℝ) (A : List κ → List ι → ℝ) : ℝ :=
  ∑ left : EuclidTreeEdge v → ι, ∑ right : EuclidTreeEdge v → ι,
    (∏ e, (d : ℝ) ^ 2 * K (left e) (right e)) *
      ∏ k, A (euclidTreeExternal loc label k) (euclidTreeInternal parent left right k)

/-- The edged part of the response expansion. A topological labeling of vertices
counts every partition tree; overcounting only increases this nonnegative sum.
A tree on m nonempty external labels has at most 2m vertices. -/
def euclidTreeMajorant {m : ℕ} (d : ℕ) (label : Fin m → κ)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ) : ℝ := by
  classical
  exact ∑ v ∈ Icc 2 (2 * m), ∑ parent : Fin v → Fin v, ∑ loc : Fin m → Fin v,
    if EuclidTreeValid parent loc then euclidTreeWeight d parent loc label K A else 0

/-- Diameter of the spatial arguments, including the empty and singleton lists. -/
def euclidDiameter {S : Type} [PseudoMetricSpace S] (xs : List S) : ℝ :=
  xs.foldl (fun r x => xs.foldl (fun t y => max t (dist x y)) r) 0

end

end SigmaModel
