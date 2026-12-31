module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Weights
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Grad.ResidualPoincare.Cutoff
public import SigmaModel.Statements.Tilt.GrowthAssembly
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The test function of TiltGrowthVariance in ambient coordinates, P2:L5508–5511

The function `log a(y) + lam * D_x` is written for ambient configurations, with its value on
spins, a lower bound of the block mean on a chart, and its smoothness.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Tilt SigmaModel.Grad MeasureTheory

variable {n : ℕ} (g : Grid) (φ : ℝ → ℝ)

/-- The block mean of an ambient configuration. -/
@[expose] noncomputable def ambMean (y : g.Y) (u : g.X → Amb n) : Amb n :=
  ∑ z, g.Q φ y z • u z

/-- The edge cost of an ambient configuration. -/
@[expose] noncomputable def ambCost (x : g.X) (u : g.X → Amb n) : ℝ :=
  ∑ z, weight x z * ∑ a, if siteDist z a = 1 then ‖u a - u z‖ ^ 2 else 0

/-- The test function in ambient coordinates. -/
@[expose] noncomputable def ambTest (lam : ℝ) (x : g.X) (u : g.X → Amb n) : ℝ :=
  -Real.log ‖ambMean g φ (g.index x) u‖ + lam * ambCost g x u

/-- The test function on spins. -/
@[expose] noncomputable def test (lam : ℝ) (x : g.X) (q : Config g.X n) : ℝ :=
  Real.log (gain g φ q (g.index x)) + lam * edgeCost q x

theorem edgeCost_eq (x : g.X) (q : Config g.X n) :
    edgeCost q x = ambCost g x (fun z => (q z : Amb n)) := by
  unfold edgeCost ambCost
  refine Finset.sum_congr rfl fun z _ => ?_
  change weight x z * _ = _
  congr 1
  unfold Grad.edgeVariation
  refine Real.sq_sqrt (Finset.sum_nonneg fun a _ => ?_)
  split
  · positivity
  · exact le_rfl

theorem test_eq (lam : ℝ) (x : g.X) (q : Config g.X n) :
    test g φ lam x q = ambTest g φ lam x (fun z => (q z : Amb n)) := by
  unfold test ambTest
  rw [edgeCost_eq]
  unfold gain Grid.mean ambMean
  rw [Real.log_inv]

theorem measurable_test (lam : ℝ) (x : g.X) :
    Measurable (test (n := n) g φ lam x) := by
  have h : test (n := n) g φ lam x = fun q => ambTest g φ lam x (fun z => (q z : Amb n)) :=
    funext (test_eq g φ lam x)
  rw [h]
  unfold ambTest ambCost ambMean
  refine Measurable.add (by fun_prop) (Measurable.const_mul ?_ _)
  refine Finset.measurable_fun_sum _ fun z _ => Measurable.const_mul ?_ _
  refine Finset.measurable_fun_sum _ fun a _ => ?_
  split
  · fun_prop
  · exact measurable_const

/-- The hypotheses on the grid used for the block mean. -/
structure Legal10 (g : Grid) (φ : ℝ → ℝ) : Prop where
  legal : g.Legal
  ten : 10 ≤ g.L
  bump : IsBump φ

variable {g φ}

theorem Legal10.Q_nonneg (h : Legal10 g φ) (y : g.Y) (z : g.X) : 0 ≤ g.Q φ y z :=
  CompactGridFacts.Q_nonneg h.bump g y z

theorem Legal10.Q_sum (h : Legal10 g φ) (y : g.Y) : ∑ z, g.Q φ y z = 1 :=
  CompactGridFacts.Q_sum h.bump h.legal h.ten y

theorem Legal10.Q_le_one (h : Legal10 g φ) (y : g.Y) (z : g.X) : g.Q φ y z ≤ 1 := by
  rw [← h.Q_sum y]
  exact Finset.single_le_sum (fun w _ => h.Q_nonneg y w) (Finset.mem_univ z)

theorem index_of_Q_ne {y : g.Y} {z : g.X} (h : g.Q φ y z ≠ 0) : g.index z = y := by
  by_contra hc
  exact h (by simp [Grid.Q, Grid.raw, hc])

/-- The block mean differs from a value by the average of the differences. -/
theorem norm_ambMean_sub_le (h : Legal10 g φ) (y : g.Y) (u : g.X → Amb n) (c : Amb n) :
    ‖ambMean g φ y u - c‖ ≤ ∑ z, g.Q φ y z * ‖u z - c‖ := by
  have he : ambMean g φ y u - c = ∑ z, g.Q φ y z • (u z - c) := by
    simp only [ambMean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h.Q_sum, one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun z _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h.Q_nonneg y z)]

/-- On a small chart the block mean is at least one half. -/
theorem half_le_ambMean (h : Legal10 g φ) {τ : ℝ} (hτ : 0 ≤ τ) (hτL : τ * (4 * g.L) ≤ 1)
    (q : Config g.X n) (hq : q ∈ chart τ) (y : g.Y) :
    1 / 2 ≤ ‖ambMean g φ y (fun z => (q z : Amb n))‖ := by
  obtain ⟨z0, hz0⟩ : ∃ z0, g.Q φ y z0 ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    have := h.Q_sum y
    simp [hc] at this
  have hstep : ∀ (x : g.X) (μ : Fin 2),
      ‖(q (x + step g.fine g.fine μ) : Amb n) - q x‖ ≤ τ := fun x μ => by
    have h1 := hq (x, μ)
    rw [chord, norm_sub_rev] at h1
    exact h1.le
  have h1 : ‖ambMean g φ y (fun z => (q z : Amb n)) - (q z0 : Amb n)‖ ≤ 1 / 2 := by
    refine (norm_ambMean_sub_le h y _ _).trans ?_
    have h2 : ∀ z, g.Q φ y z * ‖(q z : Amb n) - q z0‖ ≤ g.Q φ y z * (1 / 2) := by
      intro z
      by_cases hz : g.Q φ y z = 0
      · simp [hz]
      refine mul_le_mul_of_nonneg_left ?_ (h.Q_nonneg y z)
      have hd := CompactMargins.block_diameter g h.legal
        ((index_of_Q_ne hz0).trans (index_of_Q_ne hz).symm)
      have hd' : (siteDist z0 z : ℝ) ≤ 2 * g.L := by exact_mod_cast hd
      refine (CompactForce.path_lipschitz (fun z => (q z : Amb n)) hstep z0 z).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hd' hτ]
    refine (Finset.sum_le_sum fun z _ => h2 z).trans_eq ?_
    rw [← Finset.sum_mul, h.Q_sum, one_mul]
  have h2 := norm_sub_norm_le (q z0 : Amb n) (ambMean g φ y (fun z => (q z : Amb n)))
  rw [norm_sub_rev] at h2
  have h3 : ‖(q z0 : Amb n)‖ = 1 := by simp
  linarith

theorem norm_ambMean_le_one (h : Legal10 g φ) (y : g.Y) (q : Config g.X n) :
    ‖ambMean g φ y (fun z => (q z : Amb n))‖ ≤ 1 := by
  have h1 : ∀ z, ‖g.Q φ y z • (q z : Amb n)‖ = g.Q φ y z := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (h.Q_nonneg y z), norm_eq_of_mem_sphere, mul_one]
  exact (norm_sum_le _ _).trans_eq ((Finset.sum_congr rfl fun z _ => h1 z).trans (h.Q_sum y))

/-- The test function is bounded where the block mean is at least one half. -/
theorem abs_test_le (h : Legal10 g φ) (lam : ℝ) (hlam : 0 ≤ lam) (x : g.X)
    (q : Config g.X n) (hm : 1 / 2 ≤ ‖ambMean g φ (g.index x) (fun z => (q z : Amb n))‖) :
    |test g φ lam x q| ≤ Real.log 2 + lam * GrowthAsm.costBound := by
  have h1 := norm_ambMean_le_one h (g.index x) q
  set m := ‖ambMean g φ (g.index x) (fun z => (q z : Amb n))‖ with hmdef
  have hg : gain g φ q (g.index x) = m⁻¹ := rfl
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have h2 : 0 ≤ Real.log (gain g φ q (g.index x)) := by
    rw [hg]
    exact Real.log_nonneg ((one_le_inv₀ hm0).mpr h1)
  have h3 : Real.log (gain g φ q (g.index x)) ≤ Real.log 2 := by
    rw [hg]
    refine Real.log_le_log (inv_pos.mpr hm0) ?_
    rw [inv_le_comm₀ hm0 two_pos]
    linarith
  have h4 := GrowthAsm.edgeCost_nonneg q x
  have h5 := mul_le_mul_of_nonneg_left (GrowthAsm.edgeCost_le q x) hlam
  unfold test
  rw [abs_of_nonneg (add_nonneg h2 (mul_nonneg hlam h4))]
  exact add_le_add h3 h5

theorem contDiffAt_ambTest (lam : ℝ) (x : g.X) {u : g.X → Amb n}
    (hu : ambMean g φ (g.index x) u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ambTest g φ lam x) u := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun u : g.X → Amb n => ambMean g φ (g.index x) u) :=
    ContDiff.sum fun z _ => (contDiff_apply ℝ _ z).const_smul _
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun u : g.X → Amb n => ambCost g x u) := by
    refine ContDiff.sum fun z _ => contDiff_const.mul (ContDiff.sum fun a _ => ?_)
    split
    · exact ((contDiff_apply ℝ _ a).sub (contDiff_apply ℝ _ z)).norm_sq ℝ
    · exact contDiff_const
  refine ContDiffAt.add ?_ (contDiffAt_const.mul hc.contDiffAt)
  refine ContDiffAt.neg (ContDiffAt.log ?_ (norm_ne_zero_iff.mpr hu))
  exact hm.contDiffAt.norm ℝ hu

/-- The test function is smooth on the chart. -/
theorem contDiffOn_test (h : Legal10 g φ) {τ : ℝ} (hτ : 0 ≤ τ) (hτL : τ * (4 * g.L) ≤ 1)
    (lam : ℝ) (x : g.X) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (test (n := n) g φ lam x))
      (ambientChart (chart τ)) := by
  intro v hv
  obtain ⟨hnz, hch⟩ := hv
  have hU : IsOpen (ambientChart (Set.univ : Set (Config g.X n))) :=
    CompactLocalCentres.isOpen_ambientChart _ isOpen_univ
  have hev : normalizedExtension (test (n := n) g φ lam x) =ᶠ[nhds v]
      fun w => ambTest g φ lam x (fun z => hat (w z)) := by
    filter_upwards [hU.mem_nhds (show v ∈ ambientChart Set.univ from ⟨hnz, trivial⟩)] with w hw
    unfold normalizedExtension
    rw [dite_eq_left hw.1, test_eq]
    rfl
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
  have hH : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : g.X → Amb n => fun z => hat (w z)) v :=
    contDiffAt_pi.mpr fun z => GradResidualPoincare.contDiffAt_hat_apply hnz z
  refine ContDiffAt.comp (g := ambTest g φ lam x)
    (f := fun w : g.X → Amb n => fun z => hat (w z)) v (contDiffAt_ambTest lam x ?_) hH
  have h1 := half_le_ambMean h hτ hτL (fun z => unitSpin (v z) (hnz z)) hch (g.index x)
  refine norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ?_)
  exact h1

end SigmaModel.TiltGrowthVariance
