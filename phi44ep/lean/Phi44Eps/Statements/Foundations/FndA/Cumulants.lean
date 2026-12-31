module

public import Phi44Eps.Defs.Core.Cumulant
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Background: joint cumulants (survey row C1)

The paper uses joint cumulants freely (`paper/phi44eps.tex`, lines 201, 218, 226, 1049, 1700–1760, 2799, 3111, 4100). The definition is `jointCumulant` of the core, the sum over partitions. That the joint
cumulants are the derivatives of `log E[exp ∑ tᵢFᵢ]` is `JointCumulantDerivative.Stmt` (P1a). Here are the algebraic facts:

* `JointCumulantReindex`, `JointCumulantMultilinear`;
* `PartitionCumulantSplit` (a formal identity) and its consequences `JointCumulantIndependent`, `JointCumulantShift`;
* `PartitionCumulantDerivative`, `JointCumulantFamilyDerivative`: the derivative of a cumulant along a family of laws is a cumulant with one more entry;
* `LeonovShiryaev`: cumulants of products; the case of one group is the formula for moments in terms of cumulants;
* `GaussianCumulants`.

All have a proof for the partition-sum definition in the formalization of the four-dimensional model (`Proofs/Foundations/Fnd/Cumul/*`, 2,082 lines), whose definition is the same.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory

namespace Phi44Eps

/-- The formula of the joint cumulant for an arbitrary function `m` of sets of indices in place of the moments: `∑_π (-1)^{|π|-1}(|π|-1)! ∏_{Q ∈ π} m(Q)`. -/
noncomputable def partitionCumulant {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Finset ι → ℝ) : ℝ :=
  ∑ π : Finpartition (univ : Finset ι), (-1 : ℝ) ^ (#π.parts - 1) * (#π.parts - 1).factorial * ∏ Q ∈ π.parts, m Q

/-- **Change of the index set** (C1): cumulants do not depend on the names or the order of the entries. Size 60. -/
def JointCumulantReindex.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (F : ι → Ω → ℝ),
    (HasJointMoments μ (fun k => F (e k)) ↔ HasJointMoments μ F) ∧ jointCumulant μ (fun k => F (e k)) = jointCumulant μ F

/-- **Cumulants are multilinear** (C1; Section 6, and lines 201, 1726, 2799 for `⟨f,φ⟩ = ∑ f(x)φ(x)`), in the form for finite linear combinations in every entry. Only the joint moments that occur have to exist.
The measure is finite: for empty `κ` the hypothesis is empty, and the conclusion says that constants are integrable.
Route: in each partition the product over the blocks is multilinear, since every index lies in one block. Size 200. -/
def JointCumulantMultilinear.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (a : ι → κ → ℝ) (F : ι → κ → Ω → ℝ),
    (∀ c : ι → κ, HasJointMoments μ fun i => F i (c i)) →
      HasJointMoments μ (fun i ω => ∑ k, a i k * F i k ω) ∧
      jointCumulant μ (fun i ω => ∑ k, a i k * F i k ω) = ∑ c : ι → κ, (∏ i, a i (c i)) * jointCumulant μ fun i => F i (c i)

/-- **The formal cumulant of a split function vanishes** (C1). If `m(Q) = m(Q ∩ S) m(Q ∖ S)` for all `Q`, with a set `S` that is neither empty nor everything, then the partition sum of `m` is zero.
(`m(∅) = 1` is needed: it is the case in which `Q` lies in `S`.) Route: by induction, or by the power series of `log(fg) = log f + log g`; phi44 `PartitionCumulant.eq_zero_of_split`. Size 350. -/
def PartitionCumulantSplit.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : Finset ι → ℝ) (S : Finset ι), S.Nonempty → S ≠ univ → m ∅ = 1 → (∀ Q, m Q = m (Q ∩ S) * m (Q \ S)) →
    partitionCumulant m = 0

/-- **Cumulants of independent groups vanish** (C1). Uses `PartitionCumulantSplit`. Size 60. -/
def JointCumulantIndependent.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ι : Type) [Fintype ι] [DecidableEq ι] (F : ι → Ω → ℝ) (S : Finset ι),
    S.Nonempty → S ≠ univ → (∀ i, AEMeasurable (F i) μ) → IndepFun (fun ω (i : S) => F i ω) (fun ω (i : (Sᶜ : Finset ι)) => F i ω) μ →
      jointCumulant μ F = 0

/-- **Constants do not change cumulants of order at least two** (C1; line 2822: cumulants of `φ - m(h)`). Uses `JointCumulantMultilinear`, `PartitionCumulantSplit`. Size 60. -/
def JointCumulantShift.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ι : Type) [Fintype ι] [DecidableEq ι] (F : ι → Ω → ℝ) (c : ι → ℝ),
    2 ≤ Fintype.card ι → HasJointMoments μ F → jointCumulant μ (fun i ω => F i ω + c i) = jointCumulant μ F

/-- **The formal derivative** (C1). If `m_s(Q)` has the derivative `M(Q ∪ {*}) - M(Q) M({*})` at `s₀`, where `M` is a function of sets of indices from `ι ∪ {*}` with `M(Q) = m_{s₀}(Q)` for `Q ⊂ ι`, then the
partition sum of `m_s` has the partition sum of `M` as its derivative. `*` is `none` in `Option ι`. The index set `ι` is nonempty.
Route: a partition of `ι ∪ {*}` is a partition of `ι` with `*` added to a block or as a new block; `(-1)^k k! = -k (-1)^{k-1}(k-1)!`. Size 300. -/
def PartitionCumulantDerivative.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (m : ℝ → Finset ι → ℝ) (M : Finset (Option ι) → ℝ) (T : Set ℝ) (s₀ : ℝ),
    (∀ Q : Finset ι, Q.Nonempty → M (Q.map Function.Embedding.some) = m s₀ Q) →
    (∀ Q : Finset ι, Q.Nonempty → HasDerivWithinAt (fun s => m s Q) (M (insert none (Q.map Function.Embedding.some)) - m s₀ Q * M {none}) T s₀) →
      HasDerivWithinAt (fun s => partitionCumulant (m s)) (partitionCumulant M) T s₀

/-- **The derivative of a cumulant along a family of laws is a cumulant** (C1; lines 201, 1049, 1700–1726, 2297: the derivative of `cum_s(F)` for the laws with the density `e^{sW}` is `cum_s(F, W)`). The hypothesis is
the formula for the moments, `d/ds E_s[∏F] = E[∏F W] - E[∏F] E[W]`, which `FerroLawDerivative` gives in finite volume. The derivative is taken within a set `T` of parameters.
Uses `PartitionCumulantDerivative`. Size 60. -/
def JointCumulantFamilyDerivative.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : ℝ → Measure Ω) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (F : ι → Ω → ℝ) (W : Ω → ℝ) (T : Set ℝ) (s₀ : ℝ),
    (∀ Q : Finset ι, Q.Nonempty →
      HasDerivWithinAt (fun s => ∫ ω, ∏ i ∈ Q, F i ω ∂μ s)
        ((∫ ω, (∏ i ∈ Q, F i ω) * W ω ∂μ s₀) - (∫ ω, ∏ i ∈ Q, F i ω ∂μ s₀) * ∫ ω, W ω ∂μ s₀) T s₀) →
      HasDerivWithinAt (fun s => jointCumulant (μ s) F) (jointCumulant (μ s₀) fun o : Option ι => o.elim W F) T s₀

/-- The partition `π` of the indices connects the groups `p⁻¹(j)`, `j ∈ κ`: no set of groups other than the empty set and the set of all groups is a union of blocks of `π`. -/
def ConnectsGroups {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (p : ι → κ) (π : Finpartition (univ : Finset ι)) : Prop :=
  ∀ S : Finset κ, S.Nonempty → (∀ Q ∈ π.parts, Q.image p ⊆ S ∨ Disjoint (Q.image p) S) → S = univ

/-- **The formula of Leonov and Shiryaev** (C1; lines 1706, 1746: cumulants of products such as `cum(φ(x), φ(a)φ(b))`). The cumulant of the products `∏_{i : p(i) = j} F_i`, `j ∈ κ`, is the sum over the partitions that connect
the groups of the products of the cumulants of the blocks. For one group (`κ = Unit`) every partition connects, and this is the formula for a moment in terms of cumulants. A group may be empty; its product is `1`.
Route: expand the moments of the right side by the case of one group, which is Möbius inversion; see phi44 `LeonovShiryaev`. Size 700. -/
def LeonovShiryaev.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (p : ι → κ) (F : ι → Ω → ℝ),
    HasJointMoments μ F →
      open Classical in
      jointCumulant μ (fun j ω => ∏ i with p i = j, F i ω) =
        ∑ π : Finpartition (univ : Finset ι) with ConnectsGroups p π, ∏ Q ∈ π.parts, jointCumulant μ fun i : Q => F i

/-- **Cumulants of a Gaussian family** (C1; line 1956 and Section 12): those of order at least three vanish, and all joint moments exist. With `LeonovShiryaev` for one group this is Wick's formula.
Route: `log E[exp ∑ tᵢFᵢ]` is a polynomial of degree two, with `JointCumulantDerivative` (P1a). Size 120. -/
def GaussianCumulants.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ι : Type) [Fintype ι] [DecidableEq ι] (F : ι → Ω → ℝ), HasGaussianLaw (fun ω i => F i ω) μ →
    HasJointMoments μ F ∧ (3 ≤ Fintype.card ι → jointCumulant μ F = 0)

/-! ### Checks -/

/-- The joint cumulant is the partition sum of the moments. -/
theorem jointCumulant_eq_partitionCumulant {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (μ : Measure Ω) (F : ι → Ω → ℝ) :
    jointCumulant μ F = partitionCumulant fun Q => ∫ ω, ∏ i ∈ Q, F i ω ∂μ := rfl

end Phi44Eps
