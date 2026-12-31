module

public import SigmaModel.Proofs.Lift.InverseSource.Closure
public import SigmaModel.Proofs.Lift.InverseError.ClosedIntegral

/-!
# Integrals of within jets on closed convex domains

L3965–L3967. This extends the within-derivative integral argument in
SigmaModel/Proofs/Lift/InverseError/ClosedIntegral.lean to finite jets, using
the closed Taylor argument in SigmaModel/Proofs/Lift/GaussianCompare/ClosedJets.lean.
Both are within this repository.
-/

public section

namespace SigmaModel.LiftInverseSource

open Filter Set MeasureTheory
open scoped Topology

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F} {r : ℕ}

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

/-- Smooth within jets with a dominated interior bound have dominated within
jets on the closure. -/
theorem withinJet_of_interior (hS : IsClosed S) (hc : Convex ℝ S)
    (hne : (interior S).Nonempty) (hf : ContDiffOn ℝ r f S) {B : ℝ}
    (h : ∀ x ∈ interior S, ∀ k ≤ r, ‖iteratedFDeriv ℝ k f x‖ ≤ B)
    (x : E) (hx : x ∈ S) (k : ℕ) (hk : k ≤ r) :
    ‖iteratedFDerivWithin ℝ k f S x‖ ≤ B := by
  have hcl := (hc.closure_interior_eq_closure_of_nonempty_interior hne).trans hS.closure_eq
  have hu := uniqueDiffOn_convex hc hne
  have hC := (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hu).norm
  have hlim : Tendsto (fun y => ‖iteratedFDerivWithin ℝ k f S y‖)
      (𝓝[interior S] x) (𝓝 ‖iteratedFDerivWithin ℝ k f S x‖) :=
    (hC x hx).mono interior_subset
  have : NeBot (𝓝[interior S] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hx)
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu
    ((hf y (interior_subset hy)).contDiffAt (mem_interior_iff_mem_nhds.mp hy) |>.of_le
      (by exact_mod_cast hk)) (interior_subset hy)]
  exact h y hy k hk

/-- The parameter integral is smooth within the closed box when the integrands
are smooth within and their interior jets are dominated by an integrable bound. -/
theorem integral_within_jets [MeasurableSpace Ω] [CompleteSpace F] [FiniteDimensional ℝ E]
    (μ : Measure Ω) (G : E → Ω → F) (B : Ω → ℝ)
    (hS : IsClosed S) (hconv : Convex ℝ S) (hne : (interior S).Nonempty)
    (hB : Integrable B μ) (hG : ∀ z, ContDiffOn ℝ r (G · z) S)
    (hM : ∀ x ∈ S, AEStronglyMeasurable (G x) μ)
    (hbd : ∀ z, ∀ x ∈ interior S, ∀ k ≤ r, ‖iteratedFDeriv ℝ k (G · z) x‖ ≤ B z) :
    ContDiffOn ℝ r (fun x => ∫ z, G x z ∂μ) S := by
  have hu := uniqueDiffOn_convex hconv hne
  have hcl := (hconv.closure_interior_eq_closure_of_nonempty_interior hne).trans hS.closure_eq
  let D (x : E) (k : ℕ) (z : Ω) := iteratedFDerivWithin ℝ k (G · z) S x
  have hdi (x : E) (hx : x ∈ interior S) (k : ℕ) (hk : k ≤ r) (z : Ω) :
      D x k z = iteratedFDeriv ℝ k (G · z) x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hu
      (((hG z) x (interior_subset hx)).contDiffAt (mem_interior_iff_mem_nhds.mp hx) |>.of_le
        (by exact_mod_cast hk)) (interior_subset hx)
  have hdc (z : Ω) (k : ℕ) (hk : k ≤ r) : ContinuousOn (fun x => D x k z) S :=
    (hG z).continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hu
  have hdm (x : E) (hx : x ∈ S) (k : ℕ) (hk : k ≤ r) :
      AEStronglyMeasurable (D x k) μ := by
    obtain ⟨u, hu', hlim⟩ := mem_closure_iff_seq_limit.mp (hcl.symm ▸ hx)
    apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => D (u n) k)
    · intro n
      have hm := Bg.IteratedFDerivMeasurable.proof μ r (interior S) G isOpen_interior
        (fun x hx => hM x (interior_subset hx))
        (ae_of_all _ fun z => (hG z).mono interior_subset) (u n) (hu' n) k hk
      exact hm.congr (ae_of_all _ fun z => (hdi (u n) (hu' n) k hk z).symm)
    · exact ae_of_all _ fun z => ((hdc z k hk) x hx).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n =>
          interior_subset (hu' n)⟩)
  have hdB (x : E) (hx : x ∈ S) (k : ℕ) (hk : k ≤ r) (z : Ω) :
      ‖D x k z‖ ≤ B z :=
    withinJet_of_interior hS hconv hne (hG z) (hbd z) x hx k hk
  let J (x : E) (k : ℕ) := ∫ z, D x k z ∂μ
  have hc (k : ℕ) (hk : k ≤ r) : ContinuousOn (fun x => J x k) S :=
    continuousOn_of_dominated (fun x hx => hdm x hx k hk)
      (fun x hx => ae_of_all _ (hdB x hx k hk)) hB (ae_of_all _ fun z => hdc z k hk)
  have ho := Bg.ParametricIntegralJet.proof (𝕜 := ℝ) (V := E) (W := F) (Ω := Ω)
  obtain ⟨ho, he⟩ := ho μ r (interior S) G B isOpen_interior hB
    (fun x hx k hk => (hdm x (interior_subset hx) k hk).congr
      (ae_of_all _ fun z => hdi x hx k hk z))
    (ae_of_all _ fun z => ⟨(hG z).mono interior_subset, hbd z⟩)
  have hj (x : E) (hx : x ∈ interior S) (k : ℕ) (hk : k ≤ r) :
      iteratedFDeriv ℝ k (fun y => ∫ z, G y z ∂μ) x = J x k := by
    rw [((he x hx).1 k hk).2]
    exact integral_congr_ae (ae_of_all _ fun z => (hdi x hx k hk z).symm)
  have hd (j : ℕ) (hj' : j < r) (x : E) (hx : x ∈ interior S) :
      HasFDerivAt (fun y => J y j) ((J x (j + 1)).curryLeft) x := by
    have hdiff := (ho.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := j) (by exact_mod_cast hj')
    have hnext := hj x hx (j + 1) hj'
    have heq : iteratedFDeriv ℝ j (fun y => ∫ z, G y z ∂μ) =ᶠ[𝓝 x] (J · j) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
      (fun y hy => hj y hy j hj'.le)
    have h := hdiff.hasFDerivAt.congr_of_eventuallyEq heq.symm
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply] at hnext
    have hD := congrArg (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) => E) F) hnext
    simp only [LinearIsometryEquiv.apply_symm_apply] at hD
    rwa [hD] at h
  apply (closedTaylor hS hconv hne J (fun x hx => ?_) hc hd).contDiffOn
  let L := continuousMultilinearCurryFin0 ℝ E F
  have he := L.toContinuousLinearEquiv.integral_comp_comm (D x 0) (μ := μ)
  change (∫ z, iteratedFDerivWithin ℝ 0 (G · z) S x (fun _ => 0) ∂μ) =
    J x 0 (fun _ => 0) at he
  simpa only [iteratedFDerivWithin_zero_apply] using he.symm

end SigmaModel.LiftInverseSource
