module

public import SigmaModel.Defs.Spin.Divergence
import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Smoothness with a moving pole in SpinOutputRegular

Paper 1, L5218. A local smooth rotation reduces regularity to the prediction
with the central spin held fixed.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.SpinOutput

open Bg

noncomputable section

private def unitSpin {n : ℕ} (e₀ : Sph n) (v : Amb n) : Sph n :=
  if hv : v = 0 then e₀ else
    ⟨‖v‖⁻¹ • v, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private theorem unitSpin_coe {n : ℕ} (e₀ : Sph n) {v : Amb n} (hv : v ≠ 0) :
    (unitSpin e₀ v : Amb n) = ‖v‖⁻¹ • v := by simp [unitSpin, hv]

private theorem unitSpin_id {n : ℕ} (e₀ e : Sph n) : unitSpin e₀ e = e := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  apply Subtype.ext
  rw [unitSpin_coe e₀ (norm_ne_zero_iff.mp (by simp [he])), he, inv_one, one_smul]

private theorem unitSpin_smooth {n : ℕ} (e₀ : Sph n) {v : Amb n} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (fun p => (unitSpin e₀ p : Amb n)) v := by
  refine (((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul
    contDiffAt_id).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hv] with u hu
  exact unitSpin_coe e₀ hu

private def tensorAction {n l : ℕ} (A : Amb n →L[ℝ] Amb n) (T : Tensor n l) :
    Tensor n l :=
  WithLp.toLp 2 fun i => ∑ j, T j * ∏ a, A (EuclideanSpace.single (j a) 1) (i a)

private theorem tensorAction_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n l : ℕ} {A : P → Amb n →L[ℝ] Amb n} {T : P → Tensor n l} {p : P}
    (hA : ContDiffAt ℝ 1 A p) (hT : ContDiffAt ℝ 1 T p) :
    ContDiffAt ℝ 1 (fun x => tensorAction (A x) (T x)) p := by
  let To := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l → Fin n => ℝ)).symm
  apply To.toContinuousLinearMap.contDiff.contDiffAt.comp p
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.mul
  · exact ((EuclideanSpace.proj j).contDiff.contDiffAt.comp p hT)
  · apply contDiffAt_prod
    intro a _
    exact (EuclideanSpace.proj (i a)).contDiff.contDiffAt.comp p
      (hA.clm_apply contDiffAt_const)

private theorem pinned_rotation {n : ℕ} (u e : Sph n)
    (h : -1 < inner ℝ (u : Amb n) (e : Amb n)) :
    ∃ R : Amb n ≃ₗᵢ[ℝ] Amb n, R.toContinuousLinearMap = shortestRotation u e ∧ rotSpin R u = e := by
  let A : Amb n →L[ℝ] Amb n := shortestRotation u e
  have hA : ∀ z, ‖A z‖ = ‖z‖ := (ShortestRotation.proof n u e h).1
  have he : A u = (e : Amb n) := (ShortestRotation.proof n u e h).2.1
  let L : Amb n →ₗᵢ[ℝ] Amb n := ⟨A.toLinearMap, hA⟩
  let R := LinearIsometryEquiv.ofSurjective L (LinearMap.injective_iff_surjective.mp L.injective)
  have hR (z : Amb n) : R z = A z := rfl
  refine ⟨R, ContinuousLinearMap.ext hR, Subtype.ext ?_⟩
  change R (u : Amb n) = (e : Amb n)
  rw [hR, he]

private theorem pinned_rotation_smooth {n : ℕ} (a b : Amb n)
    (h : -1 < inner ℝ a b) :
    ContDiffAt ℝ 1 (fun p : Amb n × Amb n => shortestRotation p.1 p.2) (a,b) := by
  let W : Set (Amb n × Amb n) := {p | -1 < inner ℝ p.1 p.2}
  have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Amb n × Amb n =>
      shortestRotation p.1 p.2) W := ShortestRotationSmooth.proof n
  exact (hs.contDiffAt (hW.mem_nhds h)).of_le (by simp)

/-- An equivariant prediction with smooth pinned readouts admits an ambient C¹ extension. -/
theorem unpin_prediction {S : Finset Lattice} {n l : ℕ} (o : S) (e₀ : Sph n)
    (Q : Config S n → Tensor n l)
    (hQ : ∀ (R : Amb n ≃ₗᵢ[ℝ] Amb n) q, Q (rotConfig R q) = tensorRot R (Q q))
    (V : Set (Config S n)) (hV : IsOpen V)
    (hVrot : ∀ R q, q ∈ V → rotConfig R q ∈ V)
    (hpinned : ∀ (e : Sph n), ∃ F : (S → Amb n) → Tensor n l,
      (∀ q : Config S n, q ∈ V → q o = e → F (ambientConfig q) = Q q) ∧
      ∀ q : Config S n, q ∈ V → q o = e → ContDiffAt ℝ 1 F (ambientConfig q)) :
    ∃ F : (S → Amb n) → Tensor n l, SpinTensorEquivariant F ∧
      (∀ q : Config S n, F (ambientConfig q) = Q q) ∧
      ∃ U : Set (S → Amb n), IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
        ∀ q : Config S n, q ∈ V → ambientConfig q ∈ U := by
  let unit : (S → Amb n) → Config S n := fun p y => unitSpin e₀ (p y)
  let F := Q ∘ unit
  have heq (q : Config S n) : F (ambientConfig q) = Q q := by
    exact congrArg Q (funext fun y => unitSpin_id e₀ (q y))
  refine ⟨F, (fun R q => by rw [heq, hQ, heq]), heq, ?_⟩
  let U : Set (S → Amb n) := ⋂ y : S, {p | p y ≠ 0}
  have hU : IsOpen U := isOpen_iInter_of_finite fun y => isOpen_ne_fun (continuous_apply y)
    continuous_const
  have hunit : ContinuousOn unit U := by
    apply continuousOn_pi.mpr
    intro y
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    intro p hp
    have hp₀ : p y ≠ 0 := (Set.mem_iInter.mp hp y)
    have hh : ContinuousAt (fun x : Amb n => (unitSpin e₀ x : Amb n)) (p y) :=
      (unitSpin_smooth e₀ hp₀).continuousAt
    exact (hh.comp (f := fun x : S → Amb n => x y) (continuous_apply y).continuousAt)
      |>.continuousWithinAt
  let U' := U ∩ unit ⁻¹' V
  have hU' : IsOpen U' := hunit.isOpen_inter_preimage hU hV
  refine ⟨U', hU', hU'.contDiffOn_iff.mpr ?_, ?_⟩
  · intro p hp
    have hpV : unit p ∈ V := hp.2
    have hpU : p ∈ U := hp.1
    let e := unit p o
    have hp₀ : ∀ y, p y ≠ 0 := by simpa only [U, Set.mem_iInter, Set.mem_ofPred_eq] using hpU
    have hu (y : S) : ContDiffAt ℝ 1 (fun x => (unit x y : Amb n)) p := by
      let E : (S → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj y
      have hs : ContDiffAt ℝ 1 (fun x : Amb n => (unitSpin e₀ x : Amb n)) (E p) :=
        unitSpin_smooth e₀ (hp₀ y)
      exact hs.comp p E.contDiff.contDiffAt
    let R : (S → Amb n) → Amb n →L[ℝ] Amb n :=
      fun x => shortestRotation (unit x o : Amb n) (e : Amb n)
    have hp' : -1 < inner ℝ (unit p o : Amb n) (e : Amb n) := by
      change -1 < inner ℝ (e : Amb n) (e : Amb n)
      simp
    have hpair : ContDiffAt ℝ 1 (fun x => ((unit x o : Amb n), (e : Amb n))) p :=
      (hu o).prodMk contDiffAt_const
    have hR : ContDiffAt ℝ 1 R p := by
      have hh : ContDiffAt ℝ 1 (fun a : Amb n × Amb n => shortestRotation a.1 a.2)
          ((unit p o : Amb n), (e : Amb n)) := pinned_rotation_smooth _ _ hp'
      exact hh.comp p hpair
    let pull := fun x : S → Amb n => fun y => R x (unit x y)
    have hpull : ContDiffAt ℝ 1 pull p := contDiffAt_pi.mpr fun y => hR.clm_apply (hu y)
    obtain ⟨G, hG, hGdiff⟩ := hpinned e
    have huid : ∀ᶠ x in 𝓝 p, -1 < inner ℝ (unit x o : Amb n) (e : Amb n) :=
      continuousAt_const.eventually_lt (((hu o).continuousAt.inner continuousAt_const)) hp'
    have hrepr (x : S → Amb n) (hx : -1 < inner ℝ (unit x o : Amb n) (e : Amb n)) :
        ∃ g : Amb n ≃ₗᵢ[ℝ] Amb n, g.toContinuousLinearMap = R x ∧
          pull x = ambientConfig (rotConfig g (unit x)) ∧ rotConfig g (unit x) o = e := by
      obtain ⟨g, hg, hg'⟩ := pinned_rotation (unit x o) e hx
      refine ⟨g, hg, ?_, hg'⟩
      funext y
      change R x (unit x y : Amb n) = g (unit x y : Amb n)
      change shortestRotation (unit x o : Amb n) (e : Amb n) (unit x y : Amb n) = _
      rw [← hg]
      rfl
    obtain ⟨g, _, hgp, hge⟩ := hrepr p hp'
    have hGrepr : ContDiffAt ℝ 1 (fun x => G (pull x)) p := by
      apply ContDiffAt.comp p _ hpull
      rw [hgp]
      exact hGdiff _ (hVrot _ _ hpV) hge
    let L : (Amb n →L[ℝ] Amb n) →L[ℝ] (Amb n →L[ℝ] Amb n) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
    have hadj : ContDiffAt ℝ 1 (fun x => (R x).adjoint) p :=
      L.contDiff.contDiffAt.comp p hR
    refine (tensorAction_smooth hadj hGrepr).congr_of_eventuallyEq ?_
    have hv : ∀ᶠ x in 𝓝 p, unit x ∈ V :=
      Filter.mem_of_superset (hU'.mem_nhds hp) fun x hx => hx.2
    filter_upwards [huid, hv] with x hx hxV
    obtain ⟨k, hk, hkp, hke⟩ := hrepr x hx
    rw [hkp, hG _ (hVrot _ _ hxV) hke, ← hk]
    have hadj' : (k.toContinuousLinearMap : Amb n →L[ℝ] Amb n).adjoint =
        k.symm.toContinuousLinearMap := by exact k.adjoint_eq_symm
    rw [hadj']
    change Q (unit x) = tensorRot k.symm (Q (rotConfig k (unit x)))
    rw [← hQ]
    congr 1
    funext y
    apply Subtype.ext
    exact (k.symm_apply_apply (unit x y)).symm
  · intro q hq
    refine ⟨Set.mem_iInter.mpr ?_, ?_⟩
    · intro y
      change (q y : Amb n) ≠ 0
      exact norm_ne_zero_iff.mp (by simp)
    · change unit (ambientConfig q) ∈ V
      rw [show unit (ambientConfig q) = q from funext fun y => unitSpin_id e₀ (q y)]
      exact hq

/-- Ambient differentiable representatives that agree near a fixed pole
have the same differential on the tangent velocities fixing the pole. -/
theorem pinned_derivative_congr {S : Finset Lattice} {n l : ℕ} (o : S)
    (q : Config S n) (V : Set (Config S n)) (hV : IsOpen V) (hq : q ∈ V)
    (F G : (S → Amb n) → Tensor n l)
    (hF : DifferentiableAt ℝ F (ambientConfig q))
    (hG : DifferentiableAt ℝ G (ambientConfig q))
    (he : ∀ p : Config S n, p ∈ V → p o = q o → F (ambientConfig p) = G (ambientConfig p))
    (v : S → Amb n) (hvo : v o = 0) (hv : ∀ y, inner ℝ (q y : Amb n) (v y) = 0) :
    fderiv ℝ F (ambientConfig q) v = fderiv ℝ G (ambientConfig q) v := by
  let c : ℝ → Config S n := fun t y => unitSpin (q y) ((q y : Amb n) + t • v y)
  have hc0 : c 0 = q := by
    funext y
    simpa only [c, zero_smul, add_zero] using unitSpin_id (q y) (q y)
  have hc (y : S) : HasDerivAt (fun t => (c t y : Amb n)) (v y) 0 := by
    let w : ℝ → Amb n := fun t => (q y : Amb n) + t • v y
    have hw0 : w 0 = (q y : Amb n) := by simp [w]
    have hw : HasDerivAt w (v y) 0 := by
      have h := (hasDerivAt_const 0 (q y : Amb n)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (v y))
      change HasDerivAt w (0 + 1 • v y) 0 at h
      simpa only [zero_add, one_smul] using h
    have hn : HasDerivAt (fun t => ‖w t‖) 0 0 := by
      simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), hw0, hv y] using
        hw.norm_sq.sqrt (by simp [hw0])
    have hi : HasDerivAt (fun t => ‖w t‖⁻¹) 0 0 := by
      have h := hn.inv (by simp [hw0])
      change HasDerivAt (fun t => ‖w t‖⁻¹) (-0 / ‖w 0‖ ^ 2) 0 at h
      simpa only [neg_zero, zero_div] using h
    have hprod : HasDerivAt (fun t => ‖w t‖⁻¹ • w t) (v y) 0 := by
      have h := hi.smul hw
      change HasDerivAt (fun t => ‖w t‖⁻¹ • w t)
        (‖w 0‖⁻¹ • v y + (0 : ℝ) • w 0) 0 at h
      simpa only [hw0, norm_eq_of_mem_sphere, inv_one, one_smul, zero_smul, add_zero] using h
    apply hprod.congr_of_eventuallyEq
    have hh : ∀ᶠ t in 𝓝 (0 : ℝ), w t ≠ 0 :=
      hw.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by
        rw [hw0]; exact norm_ne_zero_iff.mp (by simp)))
    exact hh.mono fun t ht => unitSpin_coe (q y) ht
  have hd : HasDerivAt (ambientConfig ∘ c) v 0 := hasDerivAt_pi.mpr hc
  have hcont : ContinuousAt c 0 := by
    apply continuousAt_pi.mpr
    intro y
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hc y).continuousAt
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ V :=
    hcont.preimage_mem_nhds (hV.mem_nhds (by rw [hc0]; exact hq))
  have hcenter (t : ℝ) : c t o = q o := by
    simpa only [c, hvo, smul_zero, add_zero] using unitSpin_id (q o) (q o)
  have hF' : HasFDerivAt F (fderiv ℝ F (ambientConfig q)) ((ambientConfig ∘ c) 0) := by
    simpa only [Function.comp_def, hc0] using hF.hasFDerivAt
  have hG' : HasFDerivAt G (fderiv ℝ G (ambientConfig q)) ((ambientConfig ∘ c) 0) := by
    simpa only [Function.comp_def, hc0] using hG.hasFDerivAt
  have hFe := hF'.comp_hasDerivAt 0 hd
  have hGe := hG'.comp_hasDerivAt 0 hd
  exact hFe.unique (hGe.congr_of_eventuallyEq (hmem.mono fun t ht => he (c t) ht (hcenter t)))

end

end SigmaModel.SpinOutput
