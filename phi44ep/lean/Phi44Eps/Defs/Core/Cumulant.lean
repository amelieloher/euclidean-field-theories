module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Joint cumulants and the signed cumulants `V_n`

Paper `paper/phi44eps.tex`, line 218 (`cum_R` is the joint cumulant under `E_R`), e.Vn (line 226), e.src.dW (line 3111). The paper does not write the formula of the
joint cumulant; it is the standard one, `cum(f₁,…,f_l) = ∑_π (-1)^{|π|-1} (|π|-1)! ∏_{Q ∈ π} E[∏_{i ∈ Q} f_i]` over the partitions `π` of the indices, and it is
taken here as the definition (as in the formalization of the four-dimensional model). That it is the mixed derivative at `0` of `log E[exp ∑ tᵢ fᵢ]`, which the paper uses at line 201,
is the background statement `Phi44Eps.JointCumulantDerivative.Stmt`.

The formula is the joint cumulant for a nonempty index type and a family with `HasJointMoments`. For the empty index type it gives `1`, a value never used; for a product
that is not integrable the Bochner integral gives `0`. A statement that reads a cumulant asserts, or has from its hypotheses, that the joint moments exist.
-/

@[expose] public section

open MeasureTheory Finset

namespace Phi44Eps

variable {Ω ι X : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- The joint cumulant of the family `F` under `μ`: `∑_π (-1)^{|π|-1} (|π|-1)! ∏_{Q ∈ π} ∫ ∏_{i ∈ Q} F_i dμ`, over the partitions `π` of the index set. -/
noncomputable def jointCumulant (μ : Measure Ω) (F : ι → Ω → ℝ) : ℝ :=
  ∑ π : Finpartition (univ : Finset ι),
    (-1 : ℝ) ^ (#π.parts - 1) * (#π.parts - 1).factorial * ∏ Q ∈ π.parts, ∫ ω, ∏ i ∈ Q, F i ω ∂μ

omit [DecidableEq ι] [Fintype ι] in
/-- Every product of some of the functions `F i` is integrable: the moments in the formula of `jointCumulant` exist. -/
def HasJointMoments (μ : Measure Ω) (F : ι → Ω → ℝ) : Prop :=
  ∀ Q : Finset ι, Integrable (fun ω => ∏ i ∈ Q, F i ω) μ

/-- The signed cumulant `V_n(x₁,…,x_{2n}) = (-1)^{n-1} cum(φ(x₁),…,φ(x_{2n}))` (e.Vn, line 226) of the field with the law `μ`, for a family of sites indexed by any
finite type with `2n` elements, `n ≥ 1`. The index type is arbitrary because the paper also uses `V` of families such as `B ∪ {a}` with `B ⊂ {1,…,2n}` (line 1706). -/
noncomputable def signedCumulant (μ : Measure (X → ℝ)) (x : ι → X) : ℝ :=
  (-1 : ℝ) ^ (Fintype.card ι / 2 - 1) * jointCumulant μ fun i φ => φ (x i)

/-- For `n ≥ 1`: families of `m` sites whose first point is the origin, `(0, x₂, …, x_m)`. A sum `∑_{x₂,…,x_m} F(0,x₂,…,x_m)` of the paper is the sum of `F` over this
type. -/
abbrev PinnedFamily (X : Type*) [Zero X] (m : ℕ) := {x : Fin m → X // ∀ i, i.val = 0 → x i = 0}

/-! ### Checks -/

private theorem univ_finpartition_one : (univ : Finset (Finpartition (univ : Finset (Fin 1)))) = {⊤} := by decide

private theorem univ_finpartition_two : (univ : Finset (Finpartition (univ : Finset (Fin 2)))) = {⊤, ⊥} := by decide

/-- The cumulant of one variable is its mean. -/
theorem jointCumulant_fin_one (μ : Measure Ω) (F : Fin 1 → Ω → ℝ) : jointCumulant μ F = ∫ ω, F 0 ω ∂μ := by
  have h : (⊤ : Finpartition (univ : Finset (Fin 1))).parts = {univ} := by decide
  simp [jointCumulant, univ_finpartition_one, h]

/-- The cumulant of two variables is their covariance. -/
theorem jointCumulant_fin_two (μ : Measure Ω) (F : Fin 2 → Ω → ℝ) :
    jointCumulant μ F = ∫ ω, F 0 ω * F 1 ω ∂μ - (∫ ω, F 0 ω ∂μ) * ∫ ω, F 1 ω ∂μ := by
  have h : (⊤ : Finpartition (univ : Finset (Fin 2))).parts = {univ} := by decide
  have h' : (⊥ : Finpartition (univ : Finset (Fin 2))).parts = {{0}, {1}} := by decide
  have hne : (⊤ : Finpartition (univ : Finset (Fin 2))) ≠ ⊥ := by decide
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [jointCumulant, univ_finpartition_two, sum_pair hne, h, h']
  simp [prod_pair h01, Fin.prod_univ_two, card_pair h01]
  ring

end Phi44Eps
