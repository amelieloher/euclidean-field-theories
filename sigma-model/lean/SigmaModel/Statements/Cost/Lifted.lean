module

public import SigmaModel.Defs.Cost.Testing
public import SigmaModel.Statements.Cost.FibreEnergy
public import SigmaModel.Statements.FormCalc.Subdivision

/-!
# u.s1213.copied, l.cost.labels/i–ii

L4915 and L4936–L4951. The sum through the lifted differences is linear in the microscopic form.
For a pinned primitive, adjunction pairs its two-form terms with the derivative of a slow test.
`Bg.FibreField.Stmt` supplies common measurable representatives and `FormCalc.NormDual.Stmt`
takes the supremum over the bounded exterior weights.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

open FormCalc

/-- Add the already estimated copy differences of L4915. The equality of the
field with the sum is the telescoping identity of the supplied lift products.
Measurable square integrable fields justify the equality of the integrals. -/
def CostLabelPairingSum.Stmt : Prop :=
  ∀ (n R d N : ℕ) [NeZero R], 3 ≤ R → ∀ (β : ℝ), 0 < β →
    ∀ (Q : Finset (Site R R)), let ν := torusLaw β R R n
    ∀ (v : Config (Site R R) n → ℝ), Measurable v → (∀ η, 0 ≤ v η) →
    (∃ C : ℝ, ∀ η, v η ≤ C) →
    ∀ (V : Config (Site R R) n → Idx (Site R R) n d → ℝ)
      (U : Fin N → Config (Site R R) n → Idx (Site R R) n d → ℝ),
      MemLp (fun η => arr (V η)) 2 ν → (∀ i, MemLp (fun η => arr (U i η)) 2 ν) →
      ∀ a : Fin N → ℝ,
        (∀ i, |costBoxPairing β Q v (U i) V| ≤ a i) →
        |costBoxPairing β Q v (fun η I => ∑ i, U i η I) V| ≤ ∑ i, a i

/-- Apply the conditional primitive identity to a slow test (L4940–L4947).
The derivative bounds for two labels and the error bounds for one label are
tested separately, at their respective levels. The adjoint acts on their sum (L4583–L4585).
The graph test uses scaled d,
while the primitive identity uses unscaled δ, hence the factor √β/r.
`FormCalc.SlowTests.Stmt` supplies both bounds, using d² = 0 for the joint energy.
`CostFibreEnergyMeasurable.Stmt` makes that energy measurable.
The concrete primitive identity is `PinConditionalIdentity` (L4580–L4591). -/
def CostCopiedAdjoint.Stmt : Prop :=
  ∀ (n R N : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R →
    ∀ β r m : ℝ, 0 < β → 0 < r → 1 < m →
    ∀ (Q : Finset (Site R R)), let ν := torusLaw β R R n
    ∀ (U : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
      (T : Fin N → Config (Site R R) n → Idx (Site R R) n 2 → ℝ)
      (E : Fin N → Config (Site R R) n → Idx (Site R R) n 1 → ℝ),
      Measurable U → (∀ l, Measurable (T l) ∧ Measurable (E l)) →
      MemLp (fun η => arr (U η)) (ENNReal.ofReal (2 * m)) ν →
      (∀ l, MemLp (fun η => arr (T l η)) 2 ν ∧ MemLp (fun η => arr (E l η)) 2 ν) →
      (∀ᵐ η ∂ν,
        Bg.GraphAdjoint (extGraph ℝ (condLaw β Q η) (fun _ => 1) 1)
          (∑ l, boxCls β Q (T l) η) (boxCls β Q U η - ∑ l, boxCls β Q (E l) η)) →
      ∀ (a b : Fin N → ℝ), (∀ l, 0 ≤ a l ∧ 0 ≤ b l) →
      (∀ v, IsExteriorWeight ν Q m v →
        ∀ (V : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
          (dV : Config (Site R R) n → Idx (Site R R) n 2 → ℝ),
          Measurable V → Measurable dV →
          (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
            IsClass (boxCls β Q dV η) (boxArr Q dV η) ∧
            WithLp.toLp 2 (boxCls β Q V η, boxCls β Q dV η) ∈
              extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1) →
          costOneTestNorm β Q V dV ≤ 1 →
          (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q dV η) ∂ν) ≤ 1 →
          ∀ l, |costBoxPairing β Q v (T l) dV| ≤ a l ∧
            |costBoxPairing β Q v (E l) V| ≤ b l) →
      slowNorm β r Q (2 * m) U ν ≤
        ENNReal.ofReal (∑ l, ((Real.sqrt β / r) * a l + b l))

end SigmaModel
