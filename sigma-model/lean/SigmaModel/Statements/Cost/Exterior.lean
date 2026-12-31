module

public import SigmaModel.Defs.Cluster.Grid
public import SigmaModel.Defs.Cost.Testing
public import SigmaModel.Statements.Cost.FibreEnergy
public import SigmaModel.Statements.FormCalc.TwoLabels
public import SigmaModel.Statements.FormCalc.Subdivision

/-!
# l.cost.labels/i–ii, exterior coefficients (L4814–L4865)

The conditional dual test restricts to a cell with the other spins fixed.
`FormCalc.CostSubWeighted.Stmt`, `Bg.SmoothFormFix.Stmt` and `Bg.CondTower.Stmt`
give the pairing estimate without a joint choice of cell minimizers.
The costs are bounded and measurable, and the bounded exterior weight allows L² coefficients.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc

/-- L4815–L4819 with the test normalized in the graph of d at speed r/√β.
Taking `a_i` independent of the spins in its own cell is essential. -/
def CostOneExterior.Stmt : Prop :=
  ∀ (n R N : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ β r : ℝ, 0 < β → 0 < r →
    ∀ (Q : Finset (Site R R)) (E : Fin N → Finset (Site R R)),
      (∀ i, (E i).Nonempty ∧ E i ⊆ Q) → (∀ i j, i ≠ j → Disjoint (E i) (E j)) →
    ∀ h : Fin N → ℝ, (∀ i, 0 < h i ∧ h i ≤ r) →
    ∀ (A : Fin N → Matrix (Fin n) (Fin n) ℝ), (∀ i, (A i).transpose = -A i) →
    let ν := torusLaw β R R n
    ∀ (a : Fin N → Config (Site R R) n → ℝ),
      (∀ i, Measurable (a i) ∧ MemLp (a i) 2 ν ∧ DependsOn (a i) ((E i : Set (Site R R))ᶜ)) →
    ∀ (m : ℝ), 1 < m → ∀ v, IsExteriorWeight ν Q m v →
    ∀ (V : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
      (D : Config (Site R R) n → Idx (Site R R) n 2 → ℝ),
      Measurable V → Measurable D →
      (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
        IsClass (boxCls β Q D η) (boxArr Q D η) ∧
        WithLp.toLp 2 (boxCls β Q V η, boxCls β Q D η) ∈
          extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1) →
      costOneTestNorm β Q V D ≤ 1 →
      let U := fun η I => ∑ i, rotArr (𝕜 := ℝ)
        (fun x => if x ∈ E i then a i η else 0) (fun _ => A i) η I
      |costBoxPairing β Q v U V| ^ 2 ≤ ∑ i, (E i).card *
        ∫ η, v η * (a i η) ^ 2 *
          rotCost (condLaw β (E i) η) (β / (h i) ^ 2) (A i) ∂ν

/-- L4827–L4865. Exterior coefficients times a pair of rotations in the separate cells.
`FormCalc.CutoffFamily.Stmt` and `FormCalc.HodgeRestrict.Stmt` localize the tests.
`CostFibreEnergyMeasurable.Stmt` covers the outer test, and `FormCalc.HodgeRestrict.Stmt`
covers conditional energies in the enlargements.
`FormCalc.TwoRotations.Stmt` and the higher moments of the child trace give the gain per pair.
The finitely many sums and outer integrals use the displayed finite coefficient moments. -/
def CostTwoExterior.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ p p₀ Cstar m : ℝ,
    2 ≤ p → 1 ≤ p₀ → 0 ≤ Cstar → 1 < m → m < p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R l N : ℕ) [NeZero R], 3 ≤ R → L ^ l ∣ R →
    ∀ (β : ℝ) (B : ℕ → ℝ), 0 < β → 1 ≤ B l →
    (∀ i ≤ l, IsRemaining n β ((L : ℝ) ^ i) (B i)) →
    let ν := torusLaw β R R n
    let s : ℕ := ⌈4 * p⌉₊
    (∀ i ≤ l, ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ i * B i ^ (-p₀)) a (L ^ i))
        (s : ℝ≥0∞) ν ≤ ENNReal.ofReal (B i ^ Cstar * (B i / β))) →
    let q := 2 / (m⁻¹ - 2 / (s : ℝ))
    let u := L ^ l
    ∀ (Q : Finset (Site R R)) (o : Fin N → Site R R),
      let E := fun i => square (o i) u
      let Y := fun i => square (o i - ((u : ZMod R), (u : ZMod R))) (3 * u)
      (∀ i j, i ≠ j → Disjoint (E i) (E j)) →
      ∀ (P : Finset (Fin N × Fin N)),
        (∀ z ∈ P, z.1 < z.2 ∧ Y z.1 ⊆ Q ∧ Y z.2 ⊆ Q ∧
          ∀ x ∈ E z.1, ∀ y ∈ E z.2, 10 * u ≤ siteMaxDist x y) →
      ∀ (A B' : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A → B'.transpose = -B' →
        soNormSq A ≤ 1 → soNormSq B' ≤ 1 →
      ∀ (a : (Fin N × Fin N) → Config (Site R R) n → ℝ),
        (∀ z ∈ P, Measurable (a z) ∧ MemLp (a z) (ENNReal.ofReal q) ν ∧
          DependsOn (a z) ((↑(Y z.1 ∪ Y z.2) : Set (Site R R))ᶜ)) →
      ∀ r : ℝ, (u : ℝ) ≤ r → ∀ v, IsExteriorWeight ν Q m v →
      ∀ (V : Config (Site R R) n → Idx (Site R R) n 2 → ℝ),
        Measurable V → (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η)) →
        (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q V η) ∂ν) ≤ 1 →
        let U := fun η I => ∑ z ∈ P, a z η * wedgeArr
          (fun xi => if xi.1 ∈ E z.1 then rotField A η xi.1 xi.2 else 0)
          (fun xi => if xi.1 ∈ E z.2 then rotField B' η xi.1 xi.2 else 0) I
        |costBoxPairing β Q v U V| ≤
          C * (u : ℝ) ^ 2 * (B l / β) * B l ^ Cstar *
            Real.sqrt (∑ z ∈ P, (lpNorm (a z) (ENNReal.ofReal q) ν) ^ 2)

end SigmaModel
