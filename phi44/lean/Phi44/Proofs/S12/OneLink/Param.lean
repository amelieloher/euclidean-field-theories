module

public import Phi44.Proofs.S12.OneLink.Bounded
public import Phi44.Defs.S12.Links
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Calc.Image
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Dependence of the link on the coarse field (paper lines 3909–3912)

The coarse field `φ'` enters the conditional potential through the linear term `-⟨T*φ', φ⟩` and an additive constant, so
`TransferMatrix.SmoothInParameters.Stmt` applies: the link is jointly smooth in `(φ', φ)` and its first derivatives grow at most
exponentially in `φ`.
-/

open MeasureTheory Finset
open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b N' : ℕ} [NeZero b] [NeZero N']

public theorem oneLink_sitePartial_sub_const {X : Type*} [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (k : ℝ) (x : X) :
    sitePartial x (fun φ => W φ - k) = sitePartial x W := by
  funext φ
  simp only [sitePartial]
  rw [fderiv_sub_const]

theorem oneLink_gibbsLaw_sub_const {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ} (hD : HasGibbsDensity W)
    (k : ℝ) : gibbsLaw (fun φ => W φ - k) = gibbsLaw W := by
  unfold gibbsLaw
  have := calcTilt_add_const (volume : Measure (X → ℝ)) (f := fun φ => -W φ) hD.1 k
  rw [← this]
  congr 1
  funext φ
  ring

theorem oneLink_isTransfer_sub_const {X Y : Type*} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ}
    (hD : HasGibbsDensity W) (k : ℝ) {Tadj : X → Y → ℝ} {J : (X → ℝ) → X → Y → ℝ}
    (h : IsTransferMatrix W Tadj J) : IsTransferMatrix (fun φ => W φ - k) Tadj J := by
  refine ⟨h.contDiff, ?_, ?_⟩
  · intro x y
    rw [oneLink_gibbsLaw_sub_const hD k]
    exact h.memLp x y
  · intro y φ I
    have := h.equation y φ I
    simpa only [hsOperator, oneLink_sitePartial_sub_const] using this


/-- **Joint smoothness and exponential growth of the link** (`TransferMatrix.SmoothInParameters.Stmt`, paper line 1589, 3910). -/
public theorem oneLink_joint_smooth (hSmooth : Phi44.TransferMatrix.SmoothInParameters.Stmt)
    {V : TorusField (b * N') → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hH : ∀ φ' : TorusField N', HessianGE c (conditionalPotential b V φ'))
    (hD : ∀ φ' : TorusField N', HasGibbsDensity (conditionalPotential b V φ'))
    {Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ}
    (hJ : IsLink b V Jl) (u : TorusSite (b * N')) (y : TorusSite N') :
    ContDiff ℝ ∞ (fun p : TorusField N' × TorusField (b * N') => Jl p.1 p.2 u y) ∧
    ∀ s₀ : TorusField N', ∃ K a : ℝ, ∀ φ : TorusField (b * N'),
      ‖fderiv ℝ (fun p : TorusField N' × TorusField (b * N') => Jl p.1 p.2 u y) (s₀, φ)‖ ≤
        K * Real.exp (a * ‖φ‖) := by
  classical
  let d := Fintype.card (TorusSite N')
  let e : TorusSite N' ≃ Fin d := Fintype.equivFin _
  let T := blockAvg b N'
  let W₀ : TorusField (b * N') → ℝ := conditionalPotential b V 0
  let Wi : Fin d → TorusField (b * N') → ℝ := fun i φ => -(T (e.symm i) ⬝ᵥ φ)
  let J' : (Fin d → ℝ) → TorusField (b * N') → TorusSite (b * N') → TorusSite N' → ℝ :=
    fun s φ => fun x y => Jl (fun z => s (e z)) φ x y
  have hpot : ∀ s : Fin d → ℝ, (fun φ => W₀ φ + ∑ i, s i * Wi i φ) =
      fun φ => conditionalPotential b V (fun z => s (e z)) φ - calcQuadratic (fun z => s (e z)) := by
    intro s
    funext φ
    have h1 := calcConditional_expand V (fun z => s (e z)) φ
    rw [h1]
    have h2 : ∑ i, s i * Wi i φ = -∑ j, s (e j) * calcBlockCoordinate b N' j φ := by
      rw [← Equiv.sum_comp e, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Wi, calcBlockCoordinate_apply, Equiv.symm_apply_apply]
      rw [mul_neg]
      rfl
    show conditionalPotential b V 0 φ + _ = _
    rw [h2]
    ring
  have hW₀ : HasBoundedHigherDerivs W₀ := oneLink_cond_bounded hV 0
  have hWi : ∀ i, HasBoundedHigherDerivs (Wi i) := fun i => oneLink_linear_bounded _
  have hHess : ∀ s ∈ (Set.univ : Set (Fin d → ℝ)), HessianGE c fun φ => W₀ φ + ∑ i, s i * Wi i φ := by
    intro s _
    rw [hpot s]
    intro φ f
    simpa only [oneLink_sitePartial_sub_const] using hH (fun z => s (e z)) φ f
  have hJs : ∀ s ∈ (Set.univ : Set (Fin d → ℝ)),
      IsTransferMatrix (fun φ => W₀ φ + ∑ i, s i * Wi i φ) (blockAvg b N')ᵀ (J' s) := by
    intro s _
    rw [hpot s]
    exact oneLink_isTransfer_sub_const (hD _) _ (hJ (fun z => s (e z)))
  obtain ⟨_, hsm⟩ := hSmooth (TorusSite (b * N')) (TorusSite N') d W₀ Wi c Set.univ hc isOpen_univ hW₀ hWi hHess
    (blockAvg b N')ᵀ J' hJs
  obtain ⟨hcd, hgrow⟩ := hsm u y
  let σ : TorusField N' →L[ℝ] (Fin d → ℝ) := (LinearMap.funLeft ℝ ℝ e.symm).toContinuousLinearMap
  let L : TorusField N' × TorusField (b * N') →L[ℝ] (Fin d → ℝ) × TorusField (b * N') :=
    σ.prodMap (ContinuousLinearMap.id ℝ _)
  let Φ : (Fin d → ℝ) × TorusField (b * N') → ℝ := fun q => J' q.1 q.2 u y
  have hΦ : ContDiff ℝ ∞ Φ := by
    rw [← contDiffOn_univ]
    simpa [Set.univ_prod_univ] using hcd
  have hcomp : (fun p : TorusField N' × TorusField (b * N') => Jl p.1 p.2 u y) = Φ ∘ L := by
    funext p
    simp only [Function.comp_apply, Φ, J', L, σ, ContinuousLinearMap.coe_prodMap']
    congr 2
    funext z
    simp [LinearMap.funLeft]
  refine ⟨by rw [hcomp]; exact hΦ.comp L.contDiff, fun s₀ => ?_⟩
  obtain ⟨ε, hε, K, a, hK⟩ := hgrow (σ s₀) (Set.mem_univ _)
  refine ⟨K * ‖L‖, a, fun φ => ?_⟩
  have h1 : HasFDerivAt (fun p : TorusField N' × TorusField (b * N') => Jl p.1 p.2 u y)
      ((fderiv ℝ Φ (L (s₀, φ))).comp L) (s₀, φ) := by
    rw [hcomp]
    exact (hΦ.differentiable (by simp) (L (s₀, φ))).hasFDerivAt.comp (s₀, φ) L.hasFDerivAt
  rw [h1.fderiv]
  calc ‖(fderiv ℝ Φ (L (s₀, φ))).comp L‖ ≤ ‖fderiv ℝ Φ (L (s₀, φ))‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (K * Real.exp (a * ‖φ‖)) * ‖L‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have := hK (σ s₀) (Metric.mem_ball_self hε) φ
      simpa [L, Φ] using this
    _ = _ := by ring

end Phi44.Proofs
