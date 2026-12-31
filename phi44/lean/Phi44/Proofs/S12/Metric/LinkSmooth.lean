module

public import Phi44.Defs.S12.Links
import Phi44.Proofs.S7b.Calc.Image
import Phi44.Proofs.S7b.Shift.Coercive
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Locally uniform growth of the conditional link

The coarse field enters the conditional potential as a linear tilt and an
additive constant (paper lines 3908–3912). The parameter smoothness hypothesis
therefore gives uniform exponential derivative bounds on a coarse-field
neighbourhood, as needed for differentiation at line 3953.
-/

open Filter MeasureTheory Finset
open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem metric_linear_bounded {X : Type*} [Fintype X] (A : (X → ℝ) →L[ℝ] ℝ) :
    HasBoundedHigherDerivs (fun x => A x) := by
  refine ⟨A.contDiff, fun k hk => ⟨‖iteratedFDeriv ℝ k (fun x => A x) 0‖, fun x => ?_⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m = (m + 1) + 1 by omega]
  simp only [iteratedFDeriv_succ_eq_comp_right]
  have hA : fderiv ℝ (fun x => A x) = fun _ => A := funext fun _ => A.hasFDerivAt.fderiv
  simp only [hA, iteratedFDeriv_const_of_ne (show m + 1 ≠ 0 by omega), Function.comp_apply,
    Pi.zero_apply, le_refl]

private theorem metric_sub_constant {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ}
    (a : ℝ) (z : X) :
    sitePartial z (fun x => W x - a) = sitePartial z W := by
  funext x
  simp only [sitePartial, fderiv_sub_const]

private theorem metric_shift_transfer {X Y : Type*} [Fintype X] [DecidableEq X]
    {W : (X → ℝ) → ℝ} (hD : HasGibbsDensity W) (a : ℝ) {T : X → Y → ℝ}
    {J : (X → ℝ) → X → Y → ℝ} (hJ : IsTransferMatrix W T J) :
    IsTransferMatrix (fun x => W x - a) T J := by
  have hEq : gibbsLaw (fun x => W x - a) = gibbsLaw W := by
    unfold gibbsLaw
    rw [← calcTilt_add_const volume hD.1 a]
    congr 1
    funext x
    ring
  refine ⟨hJ.contDiff, fun x y => hEq ▸ hJ.memLp x y, ?_⟩
  intro y x I
  simpa only [hsOperator, metric_sub_constant] using hJ.equation y x I

/-- Smoothness of the link in both fields and exponential domination of its
joint derivative, locally uniform in the coarse argument. -/
public theorem metric_link_smooth (hSmooth : TransferMatrix.SmoothInParameters.Stmt)
    {V : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hH : ∀ s : TorusField N, HessianGE c (conditionalPotential b V s))
    (hD : ∀ s : TorusField N, HasGibbsDensity (conditionalPotential b V s))
    {J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (hJ : IsLink b V J) (u : TorusSite (b * N)) (y : TorusSite N) :
    let F := fun p : TorusField N × TorusField (b * N) => J p.1 p.2 u y
    ContDiff ℝ ∞ F ∧ ∀ s₀ : TorusField N, ∃ r > 0, ∃ K : ℝ, ∃ a : ℝ,
      ∀ s ∈ Metric.ball s₀ r, ∀ x : TorusField (b * N),
        ‖fderiv ℝ F (s, x)‖ ≤ K * Real.exp (a * ‖x‖) := by
  classical
  let d := Fintype.card (TorusSite N)
  let e : TorusSite N ≃ Fin d := Fintype.equivFin _
  let σ : TorusField N →L[ℝ] (Fin d → ℝ) :=
    (LinearMap.funLeft ℝ ℝ e.symm).toContinuousLinearMap
  let L : TorusField N × TorusField (b * N) →L[ℝ] (Fin d → ℝ) × TorusField (b * N) :=
    σ.prodMap (ContinuousLinearMap.id ℝ _)
  let W₀ := conditionalPotential b V (0 : TorusField N)
  let W : Fin d → TorusField (b * N) → ℝ := fun i x => -calcBlockCoordinate b N (e.symm i) x
  let toCoarse := fun (s : Fin d → ℝ) (z : TorusSite N) => s (e z)
  let J' := fun (s : Fin d → ℝ) (x : TorusField (b * N)) => J (toCoarse s) x
  have hPot (s : Fin d → ℝ) :
      (fun x => W₀ x + ∑ i, s i * W i x) =
        fun x => conditionalPotential b V (toCoarse s) x - calcQuadratic (toCoarse s) := by
    funext x
    rw [calcConditional_expand, ← Equiv.sum_comp e (fun i => s i * W i x)]
    simp only [W, e.symm_apply_apply, mul_neg, sum_neg_distrib, toCoarse, W₀]
    ring
  have hW (i : Fin d) : HasBoundedHigherDerivs (W i) :=
    metric_linear_bounded (-calcBlockCoordinate b N (e.symm i))
  have hHess (s : Fin d → ℝ) (_ : s ∈ Set.univ) : HessianGE c (fun x => W₀ x + ∑ i, s i * W i x) := by
    rw [hPot]
    intro x v
    simpa only [metric_sub_constant] using hH (toCoarse s) x v
  have hJs (s : Fin d → ℝ) (_ : s ∈ Set.univ) :
      IsTransferMatrix (fun x => W₀ x + ∑ i, s i * W i x) (blockAvg b N)ᵀ (J' s) := by
    rw [hPot]
    exact metric_shift_transfer (hD _) _ (hJ (toCoarse s))
  obtain ⟨_, hsm⟩ := hSmooth (TorusSite (b * N)) (TorusSite N) d W₀ W c Set.univ hc
    isOpen_univ (shift_conditional_bounded hV 0) hW hHess (blockAvg b N)ᵀ J' hJs
  obtain ⟨hcd, hgrow⟩ := hsm u y
  let F' := fun p : (Fin d → ℝ) × TorusField (b * N) => J' p.1 p.2 u y
  have hF' : ContDiff ℝ ∞ F' := by
    rw [← contDiffOn_univ]
    simpa only [Set.univ_prod_univ] using hcd
  have hcomp : (fun p : TorusField N × TorusField (b * N) => J p.1 p.2 u y) = F' ∘ L := by
    funext p
    have hσ : toCoarse (σ p.1) = p.1 := by
      funext z
      simp [σ, LinearMap.funLeft, toCoarse]
    change J p.1 p.2 u y = J (toCoarse (σ p.1)) p.2 u y
    rw [hσ]
  dsimp only
  rw [hcomp]
  refine ⟨hF'.comp L.contDiff, fun s₀ => ?_⟩
  obtain ⟨ε, hε, K, a, hK⟩ := hgrow (σ s₀) (Set.mem_univ _)
  let r := ε / (‖σ‖ + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  refine ⟨r, hr, K * ‖L‖, a, fun s hs x => ?_⟩
  have hball : σ s ∈ Metric.ball (σ s₀) ε := by
    rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
    rw [Metric.mem_ball, dist_eq_norm] at hs
    calc
      _ ≤ ‖σ‖ * ‖s - s₀‖ := σ.le_opNorm _
      _ ≤ (‖σ‖ + 1) * ‖s - s₀‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖σ‖ + 1) * r := mul_lt_mul_of_pos_left hs (by positivity)
      _ = ε := by dsimp [r]; field_simp
  have hd := (hF'.differentiable (by simp) (L (s, x))).hasFDerivAt.comp (s, x) L.hasFDerivAt
  rw [hd.fderiv]
  calc
    _ ≤ ‖fderiv ℝ F' (L (s, x))‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (K * Real.exp (a * ‖x‖)) * ‖L‖ := mul_le_mul_of_nonneg_right (hK (σ s) hball x) (norm_nonneg _)
    _ = _ := by ring

end Phi44.Proofs
