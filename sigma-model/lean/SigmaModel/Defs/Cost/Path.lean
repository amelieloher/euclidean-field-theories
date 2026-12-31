module

public import SigmaModel.Defs.Lift.Square
public import SigmaModel.Defs.Loc.History
public import SigmaModel.Defs.FormCalc.RotLabels

/-!
# x.s1213.path (L5041, L5055–L5089)

The retained and discarded rotations along the coarse-to-fine path, read at a microscopic
descendant. Reading at that descendant implements the copies in L5041. The recursion stops at
level zero. The projections are `FormCalc.horizontalPart` and `FormCalc.verticalPart`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The next selected level, with the decrease made positive on the full domain. -/
noncomputable def costNextLevel (B : ℕ → ℝ) (k : ℕ) : ℕ :=
  k - max 1 ⌈B k ^ (2 / 3 : ℝ)⌉₊

/-- The selected levels in order of descent, including the initial level and zero. -/
noncomputable def costLevels (B : ℕ → ℝ) (k : ℕ) : List ℕ :=
  if _hk : k = 0 then [0] else k :: costLevels B (costNextLevel B k)
termination_by k
decreasing_by
  have hstep : 0 < max 1 ⌈B k ^ (2 / 3 : ℝ)⌉₊ :=
    Nat.zero_lt_of_lt (lt_max_of_lt_left Nat.zero_lt_one)
  exact Nat.sub_lt (Nat.pos_of_ne_zero _hk) hstep

/-- Read the spin of the ancestor of a microscopic site. Valid levels are at most `J`. -/
def costAncestorSpin {n J : ℕ} {X : TorusChain} (g : ℕ → StepGrid)
    (q : X.LocHistory J n) (k : ℕ) (x : X.Grp 0) : Sph n :=
  q ⟨min k J, Nat.lt_succ_of_le (min_le_right k J)⟩
    (cast (congrArg X.Grp (Nat.zero_add _)) (X.liftAncestor g 0 (min k J) x))

/-- One entry of the rotation path, recording the selected level and its two projections.
The argument `s` supplies the spin at the relevant ancestor of a fixed site. -/
noncomputable def costPath {n : ℕ} (s : ℕ → Sph n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    List ℕ → List (ℕ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)
  | [] => []
  | k :: ks =>
    let retained := FormCalc.horizontalPart (s k) A
    (k, retained, FormCalc.verticalPart (s k) A) :: costPath s retained ks

/-- The copied rotation of L5041, at one microscopic site of `Y`. -/
noncomputable def costPathFinal {n : ℕ} (s : ℕ → Sph n) (B : ℕ → ℝ) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (((costPath s A (costLevels B k)).getLast?).map (fun v => v.2.1)).getD 0

/-- The area-normalized moment `|F|_(q)` of L4923, written as a sum over microscopic descendants.
The caller supplies the whole box `Q` and its supported array; the count of each cell is its area.
The array may vanish on some or all of the cells. -/
noncomputable def costSpatialMoment {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ) (Q : Finset ι) (F : ι → Ω → ℝ) : ℝ≥0∞ :=
  ((Q.card : ℝ≥0∞)⁻¹ *
    ∑ x ∈ Q, ∫⁻ q, ENNReal.ofReal (|F x q| ^ p) ∂μ) ^ p⁻¹

end SigmaModel
