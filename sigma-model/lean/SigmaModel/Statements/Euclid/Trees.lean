module

public import SigmaModel.Defs.Euclid.Parameters

/-!
# Response tree counting and summation
b.clk-stationary-coupling, P2:L2637–2641, L2652, L2679–2694.
The graph weights are supplied separately from the Hessian bounds. The fine-to-coarse
comparison is allowed an additive offset, as in the compact grid metric.
-/

@[expose] public section

open Finset

namespace SigmaModel

noncomputable section

/-- A leaf is a vertex with just one incident edge (root leaves are allowed). -/
def EuclidTreeLeaf {v : ℕ} (parent : Fin v → Fin v) (k : Fin v) : Prop :=
  (univ.filter (fun e : EuclidTreeEdge v => parent e.1 = k)).card +
    (if k.val = 0 then 0 else 1) = 1

/-- The degree identity, the number of vertices, and the low-order leaf used
in the triangular absorption. A singleton tree is handled separately by the mean. -/
def EuclidTreeCounting.Stmt : Prop :=
  ∀ (v m : ℕ) (parent : Fin v → Fin v) (loc : Fin m → Fin v),
    2 ≤ v → 1 ≤ m → EuclidTreeValid parent loc →
    v ≤ 2*m ∧
    (∀ k, 2 ≤ euclidTreeDegree parent loc k ∧ euclidTreeDegree parent loc k ≤ m) ∧
    (∑ k, (((euclidTreeDegree parent loc k : ℕ) : ℤ) - 2)) = (m : ℤ) - 2 ∧
    (∃ x y, x ≠ y ∧ EuclidTreeLeaf parent x ∧ EuclidTreeLeaf parent y) ∧
    (m ≤ 4 → ∃ k, EuclidTreeLeaf parent k ∧
      1 ≤ (univ.filter (fun i => loc i = k)).card ∧
      (univ.filter (fun i => loc i = k)).card ≤ 2) ∧
    ∀ k, euclidTreeDegree parent loc k = m →
      ∃ l, l ≠ k ∧ EuclidTreeLeaf parent l ∧
        (univ.filter (fun i => loc i = l)).card = 1

/-- A single topology preserves the product of the incoming bounds, one for each vertex and asked
only at the numbers of labels and edges that occur there, so that a small leaf keeps its factor
(P2:L2647–2652). Reserve part of every decay for the external diameter, and sum the
remaining spatial labels from an external root. Constants are explicit and
there is no factor depending on the number of sites. -/
def EuclidTreeSummation.Stmt : Prop :=
  ∀ {ι κ S : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    [Fintype κ] [DecidableEq κ] [PseudoMetricSpace S]
    (d v m : ℕ) (γ a M η offset scale Q : ℝ)
    (fine : ι → S) (site : κ → S),
    2 ≤ m → 2 ≤ v → 0 < γ → 0 < a → 0 ≤ M → 0 < η →
    0 ≤ offset → 0 < scale → 1 ≤ Q →
    (∀ x y, dist (fine x) (fine y) ≤ offset + scale * dist x y) →
    let r := min η (euclidRate γ a M / scale)
    let ρ := r / (4 * m)
    (∀ x : S, ∑ y : ι, Real.exp (-ρ * dist x (fine y)) ≤ Q) →
    ∀ (parent : Fin v → Fin v) (loc : Fin m → Fin v) (label : Fin m → κ),
      EuclidTreeValid parent loc →
      ∀ (A : List κ → List ι → ℝ) (D : Fin v → ℝ),
        (∀ k, 0 ≤ D k) → (∀ J C, 0 ≤ A J C) →
        (∀ k J C, J.length = (univ.filter (fun i => loc i = k)).card →
          J.length + C.length = euclidTreeDegree parent loc k →
          A J C ≤ D k * Real.exp (-η * euclidDiameter (J.map site ++ C.map fine))) →
        euclidTreeWeight d parent loc label (euclidKernel γ a M) A ≤
          ((d : ℝ)^2 * (2/γ) * Real.exp (r * offset) * Q^2)^(v-1) *
            (∏ k, D k) *
            Real.exp (-ρ * euclidDiameter ((List.ofFn label).map site))

/-- Version with one nonspatial label (the interpolation derivative). Its vertex
is localized away from the changed set by a nonnegative 1-Lipschitz distance
function q. In a tree with edges that vertex always has another spatial argument.
The extra decay is transmitted to any fixed nonmarked label. -/
def EuclidMarkedTreeSummation.Stmt : Prop :=
  ∀ {ι κ S : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    [Fintype κ] [DecidableEq κ] [PseudoMetricSpace S]
    (d v m : ℕ) (γ a M η offset scale Q : ℝ)
    (fine : ι → S) (site : κ → S) (mark : κ) (q : S → ℝ),
    2 ≤ m → 2 ≤ v → 0 < γ → 0 < a → 0 ≤ M → 0 < η →
    0 ≤ offset → 0 < scale → 1 ≤ Q →
    (∀ x y, dist (fine x) (fine y) ≤ offset + scale * dist x y) →
    (∀ x, 0 ≤ q x) → (∀ x y, |q x - q y| ≤ dist x y) →
    let r := min η (euclidRate γ a M / scale)
    let ρ := r / (4*m)
    (∀ x : S, ∑ y : ι, Real.exp (-ρ * dist x (fine y)) ≤ Q) →
    ∀ (parent : Fin v → Fin v) (loc : Fin m → Fin v) (label : Fin m → κ),
      EuclidTreeValid parent loc →
      ∀ (iMark i0 : Fin m), (∀ i, label i = mark ↔ i = iMark) → i0 ≠ iMark →
      ∀ (A : List κ → List ι → ℝ) (D : Fin v → ℝ),
        (∀ k, 0 ≤ D k) → (∀ J C, 0 ≤ A J C) →
        (∀ k J C, J.length = (univ.filter (fun i => loc i = k)).card →
          (mark ∈ J ↔ loc iMark = k) →
          J.length + C.length = euclidTreeDegree parent loc k →
          let xs := (J.filter (fun k => k ≠ mark)).map site ++ C.map fine
          let extra := if mark ∈ J then xs.foldl (fun u x => max u (q x)) 0 else 0
          A J C ≤ D k * Real.exp (-η * (euclidDiameter xs + extra))) →
        euclidTreeWeight d parent loc label (euclidKernel γ a M) A ≤
          ((d : ℝ)^2 * (2/γ) * Real.exp (r * offset) * Q^2)^(v-1) *
            (∏ k, D k) *
            Real.exp (-ρ * (euclidDiameter
              (((List.ofFn label).filter (fun k => k ≠ mark)).map site) + q (site (label i0))))

end

end SigmaModel
