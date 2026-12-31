module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Integrating jets on the closed boxes of the Gaussian comparisons

For LiftGaussianCompare and LiftGaussianVectorCompare, L3958–L3967. The Gaussian growth
assumptions hold on the closed box. Dominated convergence gives continuous jet fields on the
box, and the derivative identities on the interior determine the derivatives within the box.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace SigmaModel.LiftGaussianCompareAnalysis

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {f : E → F} {r : ℕ}

/-- Bounds on the within derivatives control ordinary derivatives on a closed convex domain. -/
theorem norm_iteratedFDeriv_le_within (hS : IsClosed S) (hconv : Convex ℝ S)
    (hne : (interior S).Nonempty) (hf : ContDiffOn ℝ r f S)
    {x : E} (hx : x ∈ S) {k : ℕ} (hk : k ≤ r) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ ‖iteratedFDerivWithin ℝ k f S x‖ := by
  cases k with
  | zero => simp
  | succ k =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDerivWithin_succ_eq_comp_left]
    simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
    by_cases hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x
    · have hdense : closure (interior S) = S :=
        (hconv.closure_interior_eq_closure_of_nonempty_interior hne).trans hS.closure_eq
      have huid : UniqueDiffWithinAt ℝ (interior S) x :=
        uniqueDiffWithinAt_convex hconv.interior (by rwa [interior_interior]) (hdense.symm ▸ hx)
      have hu := uniqueDiffOn_convex hconv hne
      have heq : EqOn (iteratedFDeriv ℝ k f) (iteratedFDerivWithin ℝ k f S) (interior S) :=
        fun y hy => (iteratedFDerivWithin_eq_iteratedFDeriv hu
          ((hf y (interior_subset hy)).contDiffAt (mem_interior_iff_mem_nhds.mp hy) |>.of_le
            (by exact_mod_cast Nat.le_of_succ_le hk)) (interior_subset hy)).symm
      have hc := hf.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast Nat.le_of_succ_le hk) hu x hx
      have he : iteratedFDeriv ℝ k f x = iteratedFDerivWithin ℝ k f S x := by
        have hn : NeBot (𝓝[interior S] x) := mem_closure_iff_nhdsWithin_neBot.mp (hdense.symm ▸ hx)
        have hleft : Tendsto (iteratedFDeriv ℝ k f) (𝓝[interior S] x)
            (𝓝 (iteratedFDeriv ℝ k f x)) := hd.continuousAt.continuousWithinAt
        have hright : Tendsto (iteratedFDerivWithin ℝ k f S) (𝓝[interior S] x)
            (𝓝 (iteratedFDerivWithin ℝ k f S x)) := hc.mono interior_subset
        exact tendsto_nhds_unique hleft
          (hright.congr' (eventually_nhdsWithin_of_forall fun y hy => (heq hy).symm))
      have hwithin : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k f S) S x :=
        hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hk) hu x hx
      have h₁ := (hd.hasFDerivAt.hasFDerivWithinAt :
        HasFDerivWithinAt (iteratedFDeriv ℝ k f) _ (interior S) x).fderivWithin huid
      have h₂ := (hwithin.hasFDerivWithinAt.congr_mono heq he interior_subset).fderivWithin huid
      rw [← h₁, h₂]
    · rw [fderiv_zero_of_not_differentiableAt hd]
      exact (norm_zero (E := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F)).trans_le
        (norm_nonneg (fderivWithin ℝ (iteratedFDerivWithin ℝ k f S) S x))

private theorem closedTaylor (hS : IsClosed S) (hconv : Convex ℝ S)
    (hne : (interior S).Nonempty) (J : E → FormalMultilinearSeries ℝ E F)
    (hzero : ∀ x ∈ S, J x 0 (fun _ => 0) = f x)
    (hc : ∀ j ≤ r, ContinuousOn (fun x => J x j) S)
    (hd : ∀ j < r, ∀ x ∈ interior S,
      HasFDerivAt (fun y => J y j) ((J x (j + 1)).curryLeft) x) :
    HasFTaylorSeriesUpToOn r f J S := by
  have hcl := (hconv.closure_interior_eq_closure_of_nonempty_interior hne).trans hS.closure_eq
  refine ⟨hzero, ?_, fun j hj => hc j (by exact_mod_cast hj)⟩
  intro j hj x hx
  have hj' : j < r := by exact_mod_cast hj
  have hD : DifferentiableOn ℝ (fun y => J y j) (interior S) :=
    fun y hy => (hd j hj' y hy).differentiableAt.differentiableWithinAt
  have hC : ∀ y ∈ closure (interior S), ContinuousWithinAt (fun y => J y j) (interior S) y :=
    fun y hy => (hc j hj'.le y (hcl ▸ hy)).mono interior_subset
  have hlim : Tendsto (fun y => fderiv ℝ (fun z => J z j) y) (𝓝[interior S] x)
      (𝓝 (J x (j + 1)).curryLeft) := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
    have h := (L.continuous.continuousAt.comp_continuousWithinAt
      ((hc (j + 1) hj' x hx).mono interior_subset))
    exact h.congr' (eventually_nhdsWithin_of_forall fun y hy => (hd j hj' y hy).fderiv.symm)
  rw [← hcl]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv hD hconv.interior isOpen_interior hC hlim

/-- Differentiation under a fixed measure on a closed convex set with nonempty interior. -/
theorem closedIntegralJets [MeasurableSpace Ω] [CompleteSpace F] [FiniteDimensional ℝ E]
    (μ : Measure Ω) (G : E → Ω → F) (B : Ω → ℝ) (hS : IsClosed S)
    (hconv : Convex ℝ S) (hne : (interior S).Nonempty) (hB : Integrable B μ)
    (hm : ∀ x ∈ S, ∀ k ≤ r,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ k (G · z) x) μ)
    (hG : ∀ᵐ z ∂μ, ∀ x ∈ S, ContDiffAt ℝ r (G · z) x ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (G · z) x‖ ≤ B z) :
    ContDiffOn ℝ r (fun x => ∫ z, G x z ∂μ) S ∧ ∀ x ∈ S, ∀ k ≤ r,
      iteratedFDerivWithin ℝ k (fun y => ∫ z, G y z ∂μ) S x =
        ∫ z, iteratedFDeriv ℝ k (G · z) x ∂μ := by
  let J (x : E) (k : ℕ) := ∫ z, iteratedFDeriv ℝ k (G · z) x ∂μ
  have hi (x : E) (hx : x ∈ S) (k : ℕ) (hk : k ≤ r) :
      Integrable (fun z => iteratedFDeriv ℝ k (G · z) x) μ :=
    hB.mono' (hm x hx k hk) (hG.mono fun z hz => (hz x hx).2 k hk)
  have hc (k : ℕ) (hk : k ≤ r) : ContinuousOn (fun x => J x k) S := by
    apply continuousOn_of_dominated (fun x hx => hm x hx k hk)
      (fun x hx => hG.mono fun z hz => (hz x hx).2 k hk) hB
    exact hG.mono fun z hz x hx =>
      ((hz x hx).1.continuousAt_iteratedFDeriv (by exact_mod_cast hk)).continuousWithinAt
  have ho := Bg.ParametricIntegralJet.proof (𝕜 := ℝ) (V := E) (W := F) (Ω := Ω)
  obtain ⟨ho, he⟩ := ho μ r (interior S) G B isOpen_interior hB
    (fun x hx => hm x (interior_subset hx)) (hG.mono fun z hz =>
      ⟨fun x hx => (hz x (interior_subset hx)).1.contDiffWithinAt,
        fun x hx => (hz x (interior_subset hx)).2⟩)
  have hd (j : ℕ) (hj : j < r) (x : E) (hx : x ∈ interior S) :
      HasFDerivAt (fun y => J y j) ((J x (j + 1)).curryLeft) x := by
    have hdiff := (ho.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := j) (by exact_mod_cast hj)
    have hnext := ((he x hx).1 (j + 1) hj).2
    have heq : iteratedFDeriv ℝ j (fun y => ∫ z, G y z ∂μ) =ᶠ[𝓝 x] (J · j) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
      (fun y hy => ((he y hy).1 j hj.le).2)
    have h := hdiff.hasFDerivAt.congr_of_eventuallyEq heq.symm
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply] at hnext
    have hD := congrArg (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) => E) F) hnext
    simp only [LinearIsometryEquiv.apply_symm_apply] at hD
    rwa [hD] at h
  have ht : HasFTaylorSeriesUpToOn r (fun x => ∫ z, G x z ∂μ) J S := by
    refine closedTaylor hS hconv hne J (fun x hx => ?_) hc hd
    let L := continuousMultilinearCurryFin0 ℝ E F
    have he := L.toContinuousLinearEquiv.integral_comp_comm
      (fun z => iteratedFDeriv ℝ 0 (G · z) x) (μ := μ)
    change (∫ z, iteratedFDeriv ℝ 0 (G · z) x (fun _ => 0) ∂μ) =
      J x 0 (fun _ => 0) at he
    simpa only [iteratedFDeriv_zero_apply] using he.symm
  refine ⟨ht.contDiffOn, fun x hx k hk => ?_⟩
  exact (ht.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by exact_mod_cast hk) (uniqueDiffOn_convex hconv hne) hx).symm

end SigmaModel.LiftGaussianCompareAnalysis
