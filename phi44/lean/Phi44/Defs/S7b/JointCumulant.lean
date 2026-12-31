module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Joint cumulants of finitely many random variables

The paper writes `cum(F₁, …, F_l)` for the joint cumulant (line 1236) and uses the formula
`cum(f₁, …, f_l) = ∑_π c_π ∏_{Q ∈ π} E[∏_{i ∈ Q} f_i]` over the partitions `π` of the indices (line 1345), with
`c_π = (-1)^{|π|-1} (|π|-1)!`. We take this formula as the definition. Mathlib has the cumulant generating
function of one real variable (`ProbabilityTheory.cgf`), but no joint cumulants.

The formula is total: it is the paper's joint cumulant only for a nonempty index set and a family with
`HasJointMoments` (every product `∏_{i ∈ Q} f_i` integrable). For the empty index set the formula gives `1` (one partition, with
no parts), a value the paper never uses: it partitions nonempty index sets only (lines 1319, 1343–1349, 1421–1425); for a
product that is not integrable the Bochner integral gives `0`. Every statement of this folder that reads `jointCumulant` has a
nonempty index set (`Fin l` with `1 ≤ l`, `Fin (l + 1)`, or `Fin n` with `2 ≤ n`) and asserts `HasJointMoments` of the family it
reads, in its conclusion when its hypotheses give it.
-/

@[expose] public section

open MeasureTheory Finset

namespace Phi44

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- The joint cumulant of the family `F` under `μ` (paper, lines 1236 and 1345):
`∑_π (-1)^{|π|-1} (|π|-1)! ∏_{Q ∈ π} ∫ ∏_{i ∈ Q} F_i dμ`, over the partitions `π` of the index set. -/
noncomputable def jointCumulant (μ : Measure Ω) (F : ι → Ω → ℝ) : ℝ :=
  ∑ π : Finpartition (univ : Finset ι),
    (-1 : ℝ) ^ (#π.parts - 1) * (#π.parts - 1).factorial * ∏ Q ∈ π.parts, ∫ ω, ∏ i ∈ Q, F i ω ∂μ

/-- Every product of some of the functions `F i` is integrable: the moments in the formula of `jointCumulant` exist. -/
def HasJointMoments (μ : Measure Ω) (F : ι → Ω → ℝ) : Prop :=
  ∀ Q : Finset ι, Integrable (fun ω => ∏ i ∈ Q, F i ω) μ

private theorem univ_finpartition_one :
    (univ : Finset (Finpartition (univ : Finset (Fin 1)))) = {⊤} := by decide

private theorem univ_finpartition_two :
    (univ : Finset (Finpartition (univ : Finset (Fin 2)))) = {⊤, ⊥} := by decide

/-- Check of the definition: the cumulant of one variable is its mean. -/
theorem jointCumulant_fin_one (μ : Measure Ω) (F : Fin 1 → Ω → ℝ) :
    jointCumulant μ F = ∫ ω, F 0 ω ∂μ := by
  have h : (⊤ : Finpartition (univ : Finset (Fin 1))).parts = {univ} := by decide
  simp [jointCumulant, univ_finpartition_one, h]

/-- Check of the definition: the cumulant of two variables is their covariance. -/
theorem jointCumulant_fin_two (μ : Measure Ω) (F : Fin 2 → Ω → ℝ) :
    jointCumulant μ F = ∫ ω, F 0 ω * F 1 ω ∂μ - (∫ ω, F 0 ω ∂μ) * ∫ ω, F 1 ω ∂μ := by
  have h : (⊤ : Finpartition (univ : Finset (Fin 2))).parts = {univ} := by decide
  have h' : (⊥ : Finpartition (univ : Finset (Fin 2))).parts = {{0}, {1}} := by decide
  have hne : (⊤ : Finpartition (univ : Finset (Fin 2))) ≠ ⊥ := by decide
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [jointCumulant, univ_finpartition_two, sum_pair hne, h, h']
  simp [prod_pair h01, Fin.prod_univ_two, card_pair h01]
  ring

end Phi44
