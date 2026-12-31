module

public import SigmaModel.Defs.Euclid.Parameters

/-!
# Positive recursion for finite-time response moments
b.clk-stationary-coupling, P2:L2627–2641. The fuel is the number of remaining
external occurrences. It decreases on every nonempty subgroup in the recursion.
The constants count scalar components at both ends of each propagator edge.
-/

@[expose] public section

open Finset

namespace SigmaModel

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A scalar response majorant, with one component sum at the incoming edge
and one at each outgoing edge. The exceptional linear term has been removed. -/
def euclidResponseMajorant {m : ℕ} (d : ℕ) (label : Fin m → κ)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ) :
    ℕ → Finset (Fin m) → ι → ℝ
  | 0, _, _ => 0
  | r+1, J, x => by
      classical
      exact ∑ D ∈ J.powerset, ∑ π : Finpartition (J \ D),
        if D = ∅ ∧ π.parts = {J} then 0 else
          ∑ y : ι, ∑ site : π.parts → ι,
            (d : ℝ) * K x y *
              A (D.toList.map label) (y :: π.parts.attach.toList.map site) *
              ∏ B : π.parts, (d : ℝ) * euclidResponseMajorant d label K A r B.1 (site B)

/-- The root chain rule, omitting the edgeless bare derivative. Here the root
carries the last occurrence. Each subtree has at most m remaining labels. -/
def euclidRootMajorant {m : ℕ} (d : ℕ) (label : Fin (m+1) → κ)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ) : ℝ := by
  classical
  let J : Finset (Fin (m+1)) := univ.erase (Fin.last m)
  exact ∑ D ∈ J.powerset, ∑ π : Finpartition (J \ D),
    if π.parts.Nonempty then
      ∑ site : π.parts → ι,
        A (label (Fin.last m) :: D.toList.map label) (π.parts.attach.toList.map site) *
          ∏ B : π.parts, (d : ℝ) * euclidResponseMajorant d label K A m B.1 (site B)
    else 0

end

end SigmaModel
