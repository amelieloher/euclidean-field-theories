module

public import YMFlow.Lib.Laplace.RQ9
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cutoffs and the compact convex set of the coordinates

* a vector-valued function smooth on an open set, multiplied by a smooth cutoff supported in it, is smooth;
* `‖y_f‖ ≤ ‖y‖` and `‖y‖² = Σ_f ‖y_f‖²` for the coordinates `y_f = coordE y f` of the free links;
* `kcSet a = {y | ∀ f, ‖y_f‖ ≤ a}` is compact and convex;
* the product cutoff `χ(y) = Π_f θ(y_f)`: smooth, `1` where every `‖y_f‖ < rIn`, supported where every
  `‖y_f‖ ≤ rOut`.

Taken from `YMFlow.M3.Proofs.Reproduction.Cut`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.SUChart (coordE coordE_apply)

namespace YMFlow.Lib.Laplace

variable {N : ℕ}

/-- A function smooth on an open set, multiplied by a smooth cutoff supported in it, is smooth. -/
theorem contDiff_cutoff_smul {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {θ : X → ℝ} {g : X → F}
    {W : Set X} (hW : IsOpen W) (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g W) (hsupp : tsupport θ ⊆ W) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => θ x • g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · exact hθ.contDiffAt.smul (hg.contDiffAt (hW.mem_nhds hx))
  · have h0 : θ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)
    have h1 : (fun x => θ x • g x) =ᶠ[𝓝 x] fun _ => (0 : F) :=
      h0.mono fun y hy => by simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h1

theorem norm_coordE_sq {ι : Type} [Fintype ι] (y : EuclideanSpace ℝ (ι × LieIdx N)) (i : ι) :
    ‖coordE ι N y i‖ ^ 2 = ∑ a, y (i, a) ^ 2 := by
  have h : coordE ι N y i = (lieBasis N).repr.symm (WithLp.toLp 2 (fun a => y (i, a))) := by
    rw [coordE_apply, ← OrthonormalBasis.sum_repr_symm]
  rw [h, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_sq_eq_sum_coordE {ι : Type} [Fintype ι] (y : EuclideanSpace ℝ (ι × LieIdx N)) :
    ‖y‖ ^ 2 = ∑ i, ‖coordE ι N y i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [norm_coordE_sq, Real.norm_eq_abs, sq_abs]
  rw [← Finset.univ_product_univ, Finset.sum_product]

theorem norm_coordE_le {ι : Type} [Fintype ι] (y : EuclideanSpace ℝ (ι × LieIdx N)) (i : ι) :
    ‖coordE ι N y i‖ ≤ ‖y‖ := by
  have h1 : ‖coordE ι N y i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [norm_sq_eq_sum_coordE y]
    exact Finset.single_le_sum (f := fun j => ‖coordE ι N y j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem norm_extL_le {b : ℕ} {L : ℕ+} (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (e : Link (Torus L)) :
    ‖extL b L y e‖ ≤ ‖y‖ := by
  by_cases he : inTreeT b e
  · rw [extL_tree y he, norm_zero]; exact norm_nonneg _
  · rw [show e = (⟨e, he⟩ : FreeT b L).1 from rfl, extL_free]
    exact norm_coordE_le y _

/-- The compact convex set where every coordinate has norm at most `a`. -/
def kcSet (b : ℕ) (L : ℕ+) (N : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (FreeT b L × LieIdx N)) :=
  {y | ∀ f : FreeT b L, ‖extL b L y f.1‖ ≤ a}

theorem isClosed_kcSet (b : ℕ) (L : ℕ+) (N : ℕ) (a : ℝ) : IsClosed (kcSet b L N a) := by
  have : kcSet b L N a = ⋂ f : FreeT b L, {y | ‖extL b L y f.1‖ ≤ a} := by
    ext y; simp [kcSet]
  rw [this]
  exact isClosed_iInter fun f =>
    isClosed_le ((continuous_apply f.1).comp (extL b L).continuous).norm continuous_const

theorem convex_kcSet (b : ℕ) (L : ℕ+) (N : ℕ) (a : ℝ) : Convex ℝ (kcSet b L N a) := by
  have : kcSet b L N a = ⋂ f : FreeT b L,
      (((LinearMap.proj f.1 : (Link (Torus L) → Lie N) →ₗ[ℝ] Lie N).comp
        (extL b L).toLinearMap) ⁻¹' closedBall (0 : Lie N) a) := by
    ext y; simp [kcSet]
  rw [this]
  exact convex_iInter fun f => (convex_closedBall _ _).linear_preimage _

theorem isCompact_kcSet (b : ℕ) (L : ℕ+) (N : ℕ) (a : ℝ) : IsCompact (kcSet b L N a) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (FreeT b L × LieIdx N))
    (Real.sqrt (Fintype.card (FreeT b L) * a ^ 2))).of_isClosed_subset (isClosed_kcSet b L N a) ?_
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq_eq_sum_coordE y]
  have h : ∀ f : FreeT b L, ‖coordE (FreeT b L) N y f‖ ^ 2 ≤ a ^ 2 := fun f => by
    rw [← extL_free]
    exact pow_le_pow_left₀ (norm_nonneg _) (hy f) 2
  calc ∑ f, ‖coordE (FreeT b L) N y f‖ ^ 2 ≤ ∑ _f : FreeT b L, a ^ 2 := Finset.sum_le_sum fun f _ => h f
    _ = _ := by simp

/-- The product cutoff `Π_f θ(y_f)`. -/
def prodCut {b : ℕ} {L : ℕ+} (θ : ContDiffBump (0 : Lie N)) (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) : ℝ :=
  ∏ f : FreeT b L, θ (extL b L y f.1)

theorem contDiff_prodCut {b : ℕ} {L : ℕ+} (θ : ContDiffBump (0 : Lie N)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (prodCut (b := b) (L := L) θ) := by
  unfold prodCut
  exact contDiff_prod fun f _ => θ.contDiff.comp ((contDiff_apply ℝ (Lie N) f.1).comp (extL b L).contDiff)

theorem prodCut_eq_one {b : ℕ} {L : ℕ+} (θ : ContDiffBump (0 : Lie N))
    {y : EuclideanSpace ℝ (FreeT b L × LieIdx N)} (hy : ∀ f : FreeT b L, ‖extL b L y f.1‖ ≤ θ.rIn) :
    prodCut θ y = 1 :=
  Finset.prod_eq_one fun f _ => θ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hy f)

/-- The cutoff is `1` near a point all of whose coordinates have norm `< rIn`. -/
theorem prodCut_eventually_one {b : ℕ} {L : ℕ+} (θ : ContDiffBump (0 : Lie N))
    {y : EuclideanSpace ℝ (FreeT b L × LieIdx N)} (hy : ∀ f : FreeT b L, ‖extL b L y f.1‖ < θ.rIn) :
    ∀ᶠ y' in 𝓝 y, prodCut θ y' = 1 := by
  have h : ∀ f : FreeT b L, ∀ᶠ y' in 𝓝 y, ‖extL b L y' f.1‖ < θ.rIn := fun f =>
    (((continuous_apply f.1).comp (extL b L).continuous).norm.continuousAt (x := y)).eventually
      (gt_mem_nhds (hy f))
  filter_upwards [eventually_all.2 h] with y' hy'
  exact prodCut_eq_one θ fun f => (hy' f).le

theorem tsupport_prodCut {b : ℕ} {L : ℕ+} (θ : ContDiffBump (0 : Lie N)) :
    tsupport (prodCut (b := b) (L := L) θ) ⊆ kcSet b L N θ.rOut := by
  refine closure_minimal (fun y hy => ?_) (isClosed_kcSet b L N θ.rOut)
  intro f
  have hne : θ (extL b L y f.1) ≠ 0 := fun h0 =>
    hy (Finset.prod_eq_zero (Finset.mem_univ f) h0)
  have hm : extL b L y f.1 ∈ Function.support θ := hne
  rw [θ.support_eq, mem_ball, dist_zero_right] at hm
  exact hm.le

end YMFlow.Lib.Laplace
