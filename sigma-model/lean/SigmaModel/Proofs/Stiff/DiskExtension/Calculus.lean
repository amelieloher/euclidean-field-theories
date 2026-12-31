module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Second derivatives as bilinear forms

Chain, sum and product-of-sites rules for `fderiv ℝ (fderiv ℝ f)`, used for
`CentreDiskExtension` (P2:L2789–2796). No hypothesis of that statement is used.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Filter
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The second derivative as a continuous bilinear form. -/
@[expose] noncomputable def hess (f : E → F) (u : E) : E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ f) u

theorem differentiableAt_fderiv {f : E → F} {u : E} (hf : ContDiffAt ℝ 2 f u) :
    DifferentiableAt ℝ (fderiv ℝ f) u :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- Chain rule of order two. -/
theorem hess_comp {f : F → G} {Q : E → F} {u : E} (hf : ContDiffAt ℝ 2 f (Q u))
    (hQ : ContDiffAt ℝ 2 Q u) (a b : E) :
    hess (f ∘ Q) u a b =
      hess f (Q u) (fderiv ℝ Q u a) (fderiv ℝ Q u b) + fderiv ℝ f (Q u) (hess Q u a b) := by
  have h : fderiv ℝ (f ∘ Q) =ᶠ[𝓝 u] fun v => (fderiv ℝ f (Q v)).comp (fderiv ℝ Q v) := by
    filter_upwards [hQ.eventually (by simp),
      hQ.continuousAt.eventually (hf.eventually (by simp))] with v hv hv'
    exact fderiv_comp v (hv'.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))
  have hc : HasFDerivAt (fun v => fderiv ℝ f (Q v))
      ((hess f (Q u)).comp (fderiv ℝ Q u)) u :=
    HasFDerivAt.comp u (g := fderiv ℝ f) (differentiableAt_fderiv hf).hasFDerivAt
      (hQ.differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasFDerivAt (fderiv ℝ Q) (hess Q u) u := (differentiableAt_fderiv hQ).hasFDerivAt
  unfold hess at hc hd ⊢
  rw [h.fderiv_eq, (hc.clm_comp hd).fderiv]
  simp [add_comm]

theorem fderiv_comp_at {f : F → G} {Q : E → F} {u : E} (hf : ContDiffAt ℝ 2 f (Q u))
    (hQ : ContDiffAt ℝ 2 Q u) (a : E) :
    fderiv ℝ (f ∘ Q) u a = fderiv ℝ f (Q u) (fderiv ℝ Q u a) := by
  rw [fderiv_comp u (hf.differentiableAt (by norm_num)) (hQ.differentiableAt (by norm_num))]
  rfl

theorem hess_clm (L : E →L[ℝ] F) (u : E) : hess L u = 0 := by
  have h : fderiv ℝ L = fun _ => L := by
    funext v
    exact L.fderiv
  unfold hess
  rw [h, fderiv_fun_const]
  rfl

/-- Precomposition with a linear map. -/
theorem hess_comp_clm {f : F → G} (L : E →L[ℝ] F) {u : E} (hf : ContDiffAt ℝ 2 f (L u))
    (a b : E) : hess (fun v => f (L v)) u a b = hess f (L u) (L a) (L b) := by
  change hess (f ∘ L) u a b = _
  rw [hess_comp hf L.contDiff.contDiffAt, hess_clm, L.fderiv]
  simp

/-- Precomposition with an affine map. -/
theorem hess_comp_affine {f : F → G} (L : E →L[ℝ] F) (c : F) {u : E}
    (hf : ContDiffAt ℝ 2 f (L u + c)) (a b : E) :
    hess (fun v => f (L v + c)) u a b = hess f (L u + c) (L a) (L b) := by
  have hd (v : E) : HasFDerivAt (fun w => L w + c) L v := L.hasFDerivAt.add_const c
  have hQ : ContDiffAt ℝ 2 (fun v => L v + c) u := L.contDiff.contDiffAt.add contDiffAt_const
  have h0 : hess (fun v => L v + c) u = 0 := by
    have h : fderiv ℝ (fun v => L v + c) = fun _ => L := funext fun v => (hd v).fderiv
    unfold hess
    rw [h, fderiv_fun_const]
    rfl
  have h := hess_comp (f := f) (Q := fun v => L v + c) hf hQ a b
  rw [h0, (hd u).fderiv] at h
  refine h.trans ?_
  simp

theorem fderiv_comp_affine {f : F → G} (L : E →L[ℝ] F) (c : F) {u : E}
    (hf : DifferentiableAt ℝ f (L u + c)) (a : E) :
    fderiv ℝ (fun v => f (L v + c)) u a = fderiv ℝ f (L u + c) (L a) := by
  have h : HasFDerivAt (fun v => f (L v + c)) ((fderiv ℝ f (L u + c)).comp L) u :=
    HasFDerivAt.comp u (g := f) hf.hasFDerivAt (L.hasFDerivAt.add_const c)
  rw [h.fderiv]
  rfl

/-- Postcomposition with a linear map. -/
theorem hess_clm_comp (L : F →L[ℝ] G) {f : E → F} {u : E} (hf : ContDiffAt ℝ 2 f u)
    (a b : E) : hess (fun v => L (f v)) u a b = L (hess f u a b) := by
  change hess (L ∘ f) u a b = _
  rw [hess_comp L.contDiff.contDiffAt hf, hess_clm, L.fderiv]
  simp

theorem hess_add {f g : E → F} {u : E} (hf : ContDiffAt ℝ 2 f u) (hg : ContDiffAt ℝ 2 g u)
    (a b : E) : hess (fun v => f v + g v) u a b = hess f u a b + hess g u a b := by
  have h : fderiv ℝ (fun v => f v + g v) =ᶠ[𝓝 u] fun v => fderiv ℝ f v + fderiv ℝ g v := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with v hv hv'
    exact fderiv_fun_add (hv.differentiableAt (by norm_num)) (hv'.differentiableAt (by norm_num))
  unfold hess
  rw [h.fderiv_eq, fderiv_fun_add (differentiableAt_fderiv hf) (differentiableAt_fderiv hg)]
  rfl

theorem hess_sub {f g : E → F} {u : E} (hf : ContDiffAt ℝ 2 f u) (hg : ContDiffAt ℝ 2 g u)
    (a b : E) : hess (fun v => f v - g v) u a b = hess f u a b - hess g u a b := by
  have h : fderiv ℝ (fun v => f v - g v) =ᶠ[𝓝 u] fun v => fderiv ℝ f v - fderiv ℝ g v := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with v hv hv'
    exact fderiv_fun_sub (hv.differentiableAt (by norm_num)) (hv'.differentiableAt (by norm_num))
  unfold hess
  rw [h.fderiv_eq, fderiv_fun_sub (differentiableAt_fderiv hf) (differentiableAt_fderiv hg)]
  rfl

theorem hess_sum {ι : Type*} (s : Finset ι) (f : ι → E → F) {u : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) u) (a b : E) :
    hess (fun v => ∑ i ∈ s, f i v) u a b = ∑ i ∈ s, hess (f i) u a b := by
  have h : fderiv ℝ (fun v => ∑ i ∈ s, f i v) =ᶠ[𝓝 u] fun v => ∑ i ∈ s, fderiv ℝ (f i) v := by
    have h' : ∀ᶠ v in 𝓝 u, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) v :=
      (eventually_all_finset s).mpr fun i hi => (hf i hi).eventually (by simp)
    filter_upwards [h'] with v hv
    exact fderiv_fun_sum fun i hi => (hv i hi).differentiableAt (by norm_num)
  unfold hess
  rw [h.fderiv_eq, fderiv_fun_sum fun i hi => differentiableAt_fderiv (hf i hi)]
  simp only [sum_apply]

/-- A second derivative as the derivative of a directional derivative. -/
theorem hess_eq_fderiv {f : E → F} {u : E} (hf : ContDiffAt ℝ 2 f u) (a b : E) :
    hess f u a b = fderiv ℝ (fun v => fderiv ℝ f v b) u a := by
  rw [fderiv_clm_apply (differentiableAt_fderiv hf) (differentiableAt_const b),
    fderiv_fun_const]
  simp [hess]

section Pi

variable {X : Type*} [Fintype X] {H : X → Type*} {J : X → Type*}
  [∀ x, NormedAddCommGroup (H x)] [∀ x, NormedSpace ℝ (H x)]
  [∀ x, NormedAddCommGroup (J x)] [∀ x, NormedSpace ℝ (J x)]

/-- A map acting separately on every site. -/
theorem contDiffAt_sites (q : ∀ x, H x → J x) {u : ∀ x, H x} {n : ℕ∞}
    (hq : ∀ x, ContDiffAt ℝ n (q x) (u x)) :
    ContDiffAt ℝ n (fun v x => q x (v x)) u :=
  contDiffAt_pi.mpr fun x => by
    have h : ContDiffAt ℝ n (q x)
        ((ContinuousLinearMap.proj (R := ℝ) x : (∀ x, H x) →L[ℝ] H x) u) := hq x
    exact h.comp u (ContinuousLinearMap.proj (R := ℝ) x : (∀ x, H x) →L[ℝ] H x).contDiff.contDiffAt

theorem fderiv_sites (q : ∀ x, H x → J x) {u : ∀ x, H x} (hq : ∀ x, ContDiffAt ℝ 2 (q x) (u x))
    (a : ∀ x, H x) (x : X) :
    fderiv ℝ (fun v x => q x (v x)) u a x = fderiv ℝ (q x) (u x) (a x) := by
  have h : HasFDerivAt (fun v x => q x (v x))
      (ContinuousLinearMap.pi fun x => (fderiv ℝ (q x) (u x)).comp
        (ContinuousLinearMap.proj (R := ℝ) x : (∀ x, H x) →L[ℝ] H x)) u := by
    refine hasFDerivAt_pi.mpr fun y => ?_
    exact HasFDerivAt.comp u (g := q y) (f := fun v : ∀ x, H x => v y)
      ((hq y).differentiableAt (by norm_num)).hasFDerivAt (hasFDerivAt_apply y u)
  rw [h.fderiv]
  rfl

theorem hess_sites (q : ∀ x, H x → J x) {u : ∀ x, H x} (hq : ∀ x, ContDiffAt ℝ 2 (q x) (u x))
    (a b : ∀ x, H x) (x : X) :
    hess (fun v x => q x (v x)) u a b x = hess (q x) (u x) (a x) (b x) := by
  have hQ : ContDiffAt ℝ 2 (fun v x => q x (v x)) u := contDiffAt_sites q (n := 2) hq
  have h1 := hess_clm_comp (ContinuousLinearMap.proj (R := ℝ) x : (∀ x, J x) →L[ℝ] J x) hQ a b
  have h2 := hess_comp_clm (f := q x)
    (ContinuousLinearMap.proj (R := ℝ) x : (∀ x, H x) →L[ℝ] H x) (u := u) (hq x) a b
  exact h1.symm.trans h2

end Pi

/-- A bound on the unit ball gives the bilinear bound. -/
theorem bilin_bound (B : E →L[ℝ] F →L[ℝ] ℝ) {C : ℝ}
    (h : ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |B a b| ≤ C) (a : E) (b : F) :
    |B a b| ≤ C * ‖a‖ * ‖b‖ := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hap : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hbp : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have h1 := h (‖a‖⁻¹ • a) (‖b‖⁻¹ • b)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hap.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbp.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_norm] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hap hbp).le
  calc |B a b| = ‖a‖ * ‖b‖ * (‖b‖⁻¹ * (‖a‖⁻¹ * |B a b|)) := by
        field_simp
    _ ≤ ‖a‖ * ‖b‖ * C := h2
    _ = C * ‖a‖ * ‖b‖ := by ring

theorem lin_bound (B : E →L[ℝ] ℝ) {C : ℝ} (h : ∀ a, ‖a‖ ≤ 1 → |B a| ≤ C) (a : E) :
    |B a| ≤ C * ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  have hap : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h1 := h (‖a‖⁻¹ • a) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hap.ne'])
  simp only [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hap.le
  rwa [← mul_assoc, mul_inv_cancel₀ hap.ne', one_mul, mul_comm] at h2

end SigmaModel.CentreDiskExtension
