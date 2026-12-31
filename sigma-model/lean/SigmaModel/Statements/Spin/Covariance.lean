module

public import SigmaModel.Statements.Spin.Variance
public import SigmaModel.Statements.Spin.Expansion
public import SigmaModel.Statements.Spin.Errors

/-!
# Covariance and common-ancestor cancellation

e.spin.cov (L3668–L3672, L3699–L3715), u.s89.cov-expansion (L3673–L3698),
e.spin.same (L3717–L3738). The degree-one identification converts tensors to
ordinary spin coordinates. The covariance and its error use the same rows.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

/-- The ordinary vector represented by a rank-one tensor. -/
def spinRankOne {n : ℕ} (v : Tensor n 1) : Amb n :=
  WithLp.toLp 2 fun j => v (fun _ => j)

/-- The row norm of L3387, used only on absolutely summable rows with an exponential moment. -/
def spinStarNorm (c : ℝ) (o : Lattice) (p : Lattice → ℝ) : ℝ :=
  ∑' y, ((1 + euclNorm (y - o)) ^ 3 * Real.exp (c * euclNorm (y - o))) * |p y|

/-- The finite common-ancestor defect parameter in L3717. It is zero for the empty
array, and includes the total signed mass for arrays which need not have zero mass. -/
def spinCommonDelta (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (c : ℝ) (i : ℕ) (o : Lattice) (u : Lattice →₀ ℝ) : ℝ :=
  |u.sum (fun _ a => a)| +
    sSup (insert 0 ((↑(u.support ×ˢ u.support) : Set (Lattice × Lattice)).image fun xy =>
      spinStarNorm c o (fun v => predChain g C 0 i xy.1 v - predChain g C 0 i xy.2 v)))

/-- The predicates plugged into e.spin.cov and e.spin.same, where the error is calculated
from the actual Bayes density and the actual periodized covariance. -/
def SpinCovPointwise {n : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (C : ℕ → Lattice → Lattice → ℝ) (β : ℝ) (X : TorusChain)
    (i : ℕ) (D : SpinPredictionData n 1 g b 0) (M A : ℝ) : Prop :=
  let F := fun x q => spinRankOne (D.eval (X.per (0 + i)) i x q)
  let E := spinCovError X g b β C F
  ∀ x y : Lattice,
    let T := X.per (0 + i)
    let r := T.dist (T.proj (ancestor g 0 x i)) (T.proj (ancestor g 0 y i))
    |E x y| ≤ A * (spinNoise (b i) ^ 4 / (1 + r) ^ 2 + (b i) ^ (-M))

/-- The gain at a common ancestor. Distinct lifted points in the same array
are charged using infinite rows; the selected square in the variance theorem
has no repetitions modulo the periods. -/
def SpinCovCommon {n : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (C : ℕ → Lattice → Lattice → ℝ) (β : ℝ) (X : TorusChain)
    (i : ℕ) (D : SpinPredictionData n 1 g b 0) (c A : ℝ) : Prop :=
  let F := fun x q => spinRankOne (D.eval (X.per (0 + i)) i x q)
  let E := spinCovError X g b β C F
  ∀ (o : Lattice) (u : Lattice →₀ ℝ), u.sum (fun _ a => |a|) ≤ 1 →
    (∀ x ∈ u.support, ancestor g 0 x i = o) →
    |u.sum (fun x a => u.sum (fun y b => a * b * E x y))| ≤
      A * (spinNoise (b i) ^ 4 * spinCommonDelta g C c i o u + spinNoise (b i) ^ 5)

/-- e.spin.cov, L3668–L3672 and L3699–L3715.
Inputs: `SpinActionExpansion`, `SpinHarmonicJetRows`,
`SpinConnectedPairings`, the divergence transfer and the estimates on the
prediction remainders. All functions of the Bayes laws are integrable:
the tests are bounded continuous and the kernels are probability kernels.
The common-centre estimate uses the same E_xy as the pointwise estimate. -/
def SpinCovarianceErrors.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ F : FormClass, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A P Dlog H M₀ A' : ℝ), 0 < A →
  ∀ (M : ℝ) (d : ℕ), 2 * spinNu n 1 + 6 < M →
  ∃ C' P₀ : ℝ, 0 < C' ∧ 0 < P₀ ∧
  ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
  ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y₀ : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    let s : StepScales n := ⟨L, H, P, Dlog, N⟩
    SpinMeanSetup φ K s A F σpoly β M₀ b B Y₀ κ C →
    ∀ j ≤ N, b₀ ≤ B j →
    ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let X := rectChain (towerSide L t j) (towerSide L w j)
      X.IsAdmitted K.grid s A j →
      LocMargin L N j (towerSide L t j 0) (towerSide L w j 0) (B j) Pper →
      ∀ D : SpinPredictionData n 1 K.grid b 0, SpinPredictionTests C B j A' d D →
      SpinPredictionMoments C B j β 2 M A' X D →
        ∀ i < j, SpinCovPointwise C β X i D M C'

/-- e.spin.same, L3717–L3738. This uses the shared weighted pairing estimate
and the coefficient differences of `SpinHarmonicJetRows`. The caller may lower the rate
to match `SpinCommonRows`. -/
def SpinSameAncestor.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ F : FormClass, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A P Dlog H M₀ A' : ℝ), 0 < A →
  ∀ (M : ℝ) (d : ℕ), 2 * spinNu n 1 + 6 < M →
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c ≤ c₁ →
  ∃ C' P₀ : ℝ, 0 < C' ∧ 0 < P₀ ∧
  ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
  ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y₀ : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    let s : StepScales n := ⟨L, H, P, Dlog, N⟩
    SpinMeanSetup φ K s A F σpoly β M₀ b B Y₀ κ C →
    ∀ j ≤ N, b₀ ≤ B j →
    ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let X := rectChain (towerSide L t j) (towerSide L w j)
      X.IsAdmitted K.grid s A j →
      LocMargin L N j (towerSide L t j 0) (towerSide L w j 0) (B j) Pper →
      ∀ D : SpinPredictionData n 1 K.grid b 0, SpinPredictionTests C B j A' d D →
      SpinPredictionMoments C B j β 2 M A' X D →
        ∀ i < j, SpinCovCommon C β X i D c C'

private theorem starLe_rate {c c' t : ℝ} {z : Lattice} {f : Lattice → ℝ} (hc : c' ≤ c)
    (h : StarLe c z f t) : StarLe c' z f t := fun S =>
  (Finset.sum_le_sum fun y _ => by
    have h0 : 0 ≤ euclNorm (y - z) := Real.sqrt_nonneg _
    gcongr).trans (h S)

private theorem starNorm_le {c t : ℝ} {z : Lattice} {f : Lattice → ℝ} (h : StarLe c z f t) :
    spinStarNorm c z f ≤ t :=
  Real.tsum_le_of_sum_le (fun _ => mul_nonneg (mul_nonneg (pow_nonneg
    (add_nonneg zero_le_one (Real.sqrt_nonneg _)) 3) (Real.exp_nonneg _)) (abs_nonneg _)) h

/-- The rows of `SpinCommonRows` at the rate `c₁` bound the parameter at every rate `c ≤ c₁`. -/
theorem spinCommonDelta_le {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {c c₁ t : ℝ} (hc : c ≤ c₁)
    (ht : 0 ≤ t) (i : ℕ) (o : Lattice) (u : Lattice →₀ ℝ) (hu : u.sum (fun _ a => a) = 0)
    (h : ∀ x ∈ u.support, ∀ y ∈ u.support,
      StarLe c₁ o (fun v => predChain g C 0 i x v - predChain g C 0 i y v) t) :
    spinCommonDelta g C c i o u ≤ t := by
  rw [spinCommonDelta, hu, abs_zero, zero_add]
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro z (rfl | ⟨xy, hxy, rfl⟩)
  · exact ht
  · have := Finset.mem_product.1 (Finset.mem_coe.1 hxy)
    exact starNorm_le (starLe_rate hc (h _ this.1 _ this.2))

end

end SigmaModel


