module

public import SigmaModel.Defs.Cost.Path
public import SigmaModel.Defs.Cost.Cells
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scale and crossing estimates for l.cost.labels, e.cost.fixed and l.cost.path

L4915 is the summation after the lifted differences have been copied to level zero.
L4967–L4984 counts crossing sites viewed from either endpoint.
L5072–L5089 sums along `costLevels`. These bounds are deterministic.
-/

@[expose] public section

namespace SigmaModel

/-- Coefficient loss for the pure-copy estimates after telescoping the actual
lift products of L4138–L4147 (L4915). Each increment is at a strictly finer level.
The diagonal value is kept separately when the product has length zero. -/
def CostLabelLiftSeries.Stmt : Prop :=
  ∀ (ρ a c : ℝ), 0 < ρ → ρ < 1 → 0 ≤ a → 0 ≤ c →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (B : ℕ → ℝ), 1 ≤ B k →
      (∀ l ≤ k, B k ≤ B l ∧ B l ≤ B k + c * ((k - l : ℕ) : ℝ)) →
      1 + (∑ l ∈ Finset.range k, ρ ^ (k - l - 1) * (B l / B k) ^ a) ≤ C

/-- Crossings at a fixed displacement in a cell of side s. The two inequalities
are in the coordinates of the two ends of the displacement (L4972–L4976). -/
def CostFixedCrossings.Stmt : Prop :=
  ∀ (R s : ℕ) [NeZero R], 3 ≤ R → 0 < s → s ∣ R →
    ∀ (o y u : Site R R),
      let E := costCellOf o s y
      (E.filter fun x => x + u ∉ E).card ≤ 4 * s * siteMaxDist 0 u ∧
      (E.filter fun x => x - u ∉ E).card ≤ 4 * s * siteMaxDist 0 u

/-- A full path step increases stiffness by at least c b^(2/3), apart from
its possibly shortened last step. In each dyadic stiffness interval starting
at u there are at most C u^(1/3) selected levels (L5072 and L5079). -/
def CostPathDyadicCount.Stmt : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ) (B : ℕ → ℝ), 1 ≤ B k →
      (∀ i j, i ≤ j → j ≤ k → c * ((j - i : ℕ) : ℝ) ≤ B i - B j) →
      ∀ u : ℝ, 1 ≤ u →
        (((costLevels B k).filter (fun l => decide (u ≤ B l ∧ B l < 2 * u))).length : ℝ) ≤
          C * u ^ (1 / 3 : ℝ)

/-- The weighted form used for the relative moment error and for the total
lost cost (L5072, L5079, L5089). The exponent must exceed one third. -/
def CostPathScaleSum.Stmt : Prop :=
  ∀ c a : ℝ, 0 < c → 1 / 3 < a → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ) (B : ℕ → ℝ), 1 ≤ B k →
      (∀ i j, i ≤ j → j ≤ k → c * ((j - i : ℕ) : ℝ) ≤ B i - B j) →
      ((costLevels B k).map (fun i => B i ^ (-a))).sum ≤
        C * B k ^ (1 / 3 - a)

/-- x.s1213.path, L5041 and L5081. At a fixed microscopic site, copying the
discarded part merely reads that same descendant in the relevant ancestor cell. -/
def CostPathTelescopes.Stmt : Prop :=
  ∀ (n : ℕ) (s : ℕ → Sph n) (B : ℕ → ℝ) (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (((costPath s A (costLevels B k)).map (fun v => v.2.2)).sum +
      costPathFinal s B k A) = A

end SigmaModel
