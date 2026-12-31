module

public import YMFlow.M2.Proofs.GaussEquation.Cov
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09
import YMFlow.Lib.Taylor.Taylor10

/-!
# x.gaussequation, helper: the divergence and the exterior derivative of `𝖷^f` (09:133)

* `GaussDiv`: for a test function `F`, `E[Σ_e ⟨∂_eF, 𝖷^f_e⟩] = E[F(⟨M(A-JB), 𝖷^f⟩ - Σ_e ∂_e·𝖷^f_e)]`
  (`hs_ibp`) `= E[F(f - E f)]` (`div_Xf`).
* `GaussExtDeriv` with `0`: `ω_a = ⟨f_{[e]}, t_α⟩` (`MΓ = 1`), and the score identity with `Φ = φω_a` gives
  `E[ω_a(∂_{a'}φ - φ s_{a'})] = -E[φ ∂_{a'}ω_a]`; `∂_{a'}ω_a = ∂_aω_{a'}` (`fBracket_closed`).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L Lc : ℕ+} {b : ℕ}

/-- A test function (bounded with its derivative) read through `zeroTree`. -/
theorem test_facts {φ : Field (Torus L) (Lie N) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hb : ∃ C : ℝ, ∀ A, |φ A| ≤ C ∧ ‖fderiv ℝ φ A‖ ≤ C) :
    ContDiff ℝ 1 (fun A => φ (zeroTree b A)) ∧ PG (fun A => φ (zeroTree b A)) ∧
      PG (fderiv ℝ (fun A => φ (zeroTree b A))) := by
  obtain ⟨Cb, hCb⟩ := hb
  have hfun : (fun A => φ (zeroTree b A)) = fun A => φ (Lib.Taylor.ztCLM N b L A) :=
    funext fun A => by rw [Lib.Taylor.ztCLM_apply]
  have hd : ∀ A, fderiv ℝ (fun A => φ (Lib.Taylor.ztCLM N b L A)) A =
      (fderiv ℝ φ (Lib.Taylor.ztCLM N b L A)).comp (Lib.Taylor.ztCLM N b L) := fun A =>
    (((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp A (Lib.Taylor.ztCLM N b L).hasFDerivAt).fderiv
  rw [hfun]
  refine ⟨hφ.comp (Lib.Taylor.ztCLM N b L).contDiff, ⟨Cb, 0, fun A => ?_⟩, ⟨Cb, 0, fun A => ?_⟩⟩
  · rw [pow_zero, mul_one, Real.norm_eq_abs]; exact (hCb _).1
  · rw [pow_zero, mul_one, hd A]
    calc _ ≤ ‖fderiv ℝ φ (Lib.Taylor.ztCLM N b L A)‖ * ‖Lib.Taylor.ztCLM N b L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cb * 1 := mul_le_mul (hCb _).2 norm_ztCLM_le (ContinuousLinearMap.opNorm_nonneg _)
          ((abs_nonneg _).trans (hCb 0).1)
      _ = Cb := mul_one _

variable {Γ : Link (Torus L) → Link (Torus L) → ℝ}
  (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
  (hsym : ∀ e e', Γ e e' = Γ e' e) {M : Matrix (FreeT b L) (FreeT b L) ℝ}
  (hMΓ : ∀ e₀ e'' : FreeT b L, ∑ e', M e₀ e' * Γ e'.1 e''.1 = if e₀ = e'' then 1 else 0)
  (hMsym : ∀ e e', M e e' = M e' e)
  (J : Link (Torus L) → Link (Torus Lc) → ℝ)
  (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))
  (hJ : ∀ e, inTreeT b e → applyJT J B e = 0)
  {C : ℝ} {q : ℕ} (hh : ContDiff ℝ 2 (fun A => f (zeroTree b A) B))
  (h0 : Lib.Taylor.PB (fun A => f (zeroTree b A) B) C q) (h1 : Lib.Taylor.PB (fderiv ℝ (fun A => f (zeroTree b A) B)) C q)
  (hC : 0 ≤ C) (h2 : Lib.Taylor.PB2 (fun A => f (zeroTree b A) B) C q)

include hS hΓt hsym hMΓ hMsym J hJ hh h0 h1 hC h2 in
/-- **The divergence of `𝖷^f`** for the law of `JB + Z` is `f - E[f(JB+Z,B)]` (09:133). -/
theorem gaussDiv_Xf : GaussDiv b Γ J B (fun A => XfField Γ J f A B)
    (fun A => f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B)) := by
  obtain ⟨hXc, hX0, hX1⟩ := Xf_facts hS hΓt hsym J f B hJ hh h1 hC h2
  refine ⟨fun A e he => ?_, memLp_zt hS hΓt hJ (g := fun A => XfField Γ J f A B) hXc.continuous hX0,
    memLp_zt hS hΓt hJ (g := fun A => f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B))
      (hh.continuous.sub continuous_const) ((show PG (fun A => f (zeroTree b A) B) from ⟨C, q, h0⟩).sub
        (PG.const _)), fun F hF hFb => ?_⟩
  · unfold XfField
    simp [hΓt e he]
  · obtain ⟨hFc, hF0, hF1⟩ := test_facts (b := b) hF hFb
    obtain ⟨_, _, heq⟩ := hs_ibp (X := fun A => XfField Γ J f A B) (G := F) hXc hFc hX0 hX1 hF0 hF1
      hS hΓt hsym hMΓ hJ
    refine heq.symm.trans (integral_congr_ae ((ae_van hS hΓt hJ).mono fun x hx => ?_))
    show F _ * _ = _
    rw [div_Xf hS hΓt hsym hMΓ hMsym J f B hJ hh h0 h1 hC h2 hx]

include hΓt hsym hMΓ in
/-- `ω_a = Σ_{e'} M(e,e')⟨𝖷^f_{e'}, t_α⟩ = ⟨f_{[e]}, t_α⟩` (`MΓ = 1`). -/
theorem omega_eq (A : Field (Torus L) (Lie N)) (a : FreeT b L × LieIdx N) :
    ∑ e' : FreeT b L, M a.1 e' * inner ℝ (XfField Γ J f A B e'.1) (lieBasis N a.2) =
      inner ℝ (Fb b Γ J f B A a.1.1) (lieBasis N a.2) := by
  calc ∑ e' : FreeT b L, M a.1 e' * inner ℝ (XfField Γ J f A B e'.1) (lieBasis N a.2)
      = ∑ e' : FreeT b L, ∑ e'' : FreeT b L,
          M a.1 e' * (Γ e'.1 e''.1 * inner ℝ (fBracket Γ J f e''.1 A B) (lieBasis N a.2)) := by
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [Xf_free hΓt hsym J f B A e'.1, sum_inner, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e'' _ => by rw [real_inner_smul_left]
    _ = ∑ e'' : FreeT b L, (if a.1 = e'' then 1 else 0) *
          inner ℝ (fBracket Γ J f e''.1 A B) (lieBasis N a.2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e'' _ => ?_
        rw [← hMΓ a.1 e'', Finset.sum_mul]
        exact Finset.sum_congr rfl fun e' _ => by ring
    _ = _ := by
        rw [Fb_free A a.1]
        simp

include hS hΓt J hJ hh h1 hC h2 in
/-- `∂_{a'}ω_a = ∂_aω_{a'}` at a field which vanishes on `𝒯` (`fBracket_closed`). -/
theorem dOmega_symm {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0)
    (a a' : FreeT b L × LieIdx N) :
    inner ℝ (lieBasis N a.2) (fderiv ℝ (fun Y : Lie N => Fb b Γ J f B (A + atLink a'.1.1 Y) a.1.1) 0
      (lieBasis N a'.2)) =
    inner ℝ (lieBasis N a'.2) (fderiv ℝ (fun Y : Lie N => Fb b Γ J f B (A + atLink a.1.1 Y) a'.1.1) 0
      (lieBasis N a.2)) := by
  have hl : ∀ (e e' : FreeT b L), (fun Y : Lie N => Fb b Γ J f B (A + atLink e'.1 Y) e.1) =
      fun Y => fBracket Γ J f e.1 (A + atLink e'.1 Y) B := fun e e' => funext fun Y => Fb_free _ e
  rw [hl, hl, real_inner_comm, real_inner_comm _ (lieBasis N a'.2)]
  exact fBracket_closed hS hΓt J f B hJ hh h1 hC h2 hA a.1 a'.1 _ _

include hS hΓt hsym hMΓ J hJ hh h1 hC h2 in
/-- **The exterior derivative of `Γ⁻¹𝖷^f` vanishes** for the law of `JB + Z` (09:133). -/
theorem gaussExt_Xf : GaussExtDeriv b Γ M J B (fun A => XfField Γ J f A B) (fun _ _ _ => 0) := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  obtain ⟨hFc, hF0, hF1⟩ := Fb_facts hS hΓt J f B hJ hh h1 hC h2
  refine ⟨fun a a' => integrable_zero _ _ _, fun φ hφ hφb a a' => ?_⟩
  obtain ⟨hφc, hφ0, hφ1⟩ := test_facts (b := b) hφ hφb
  have hsc := fun (a a' : FreeT b L × LieIdx N) => score hS hΓt hsym hMΓ hJ
    (fun A => φ A * inner ℝ (Fb b Γ J f B A a.1.1) (lieBasis N a.2))
    (phi_facts hFc hφc hF0 hF1 hφ0 hφ1 a.1.1 _).1 (phi_facts hFc hφc hF0 hF1 hφ0 hφ1 a.1.1 _).2.1
    (phi_facts hFc hφc hF0 hF1 hφ0 hφ1 a.1.1 _).2.2 a'.1 a'.2
  -- `K - Q` for an ordered pair
  set KQ : FreeT b L × LieIdx N → FreeT b L × LieIdx N → EuclideanSpace ℝ (Link (Torus L) × LieIdx N) → ℝ :=
    fun a a' x => inner ℝ (coordGrad (fun A => φ A * inner ℝ (Fb b Γ J f B A a.1.1) (lieBasis N a.2))
        (applyJT J B + fieldOfCoord x) a'.1.1) (lieBasis N a'.2) -
      (∑ e' : FreeT b L, M a'.1 e' * inner ℝ ((applyJT J B + fieldOfCoord x - applyJT J B) e'.1)
        (lieBasis N a'.2)) * (φ (applyJT J B + fieldOfCoord x) *
          inner ℝ (Fb b Γ J f B (applyJT J B + fieldOfCoord x) a.1.1) (lieBasis N a.2)) with hKQ
  have hKQi : ∀ a a', Integrable (KQ a a') μ := fun a a' => (hsc a a').2.1.sub (hsc a a').1
  have hKQ0 : ∀ a a', ∫ x, KQ a a' x ∂μ = 0 := fun a a' => by
    rw [integral_sub (hsc a a').2.1 (hsc a a').1, (hsc a a').2.2, sub_self]
  have hFd := hFc.differentiable one_ne_zero
  have hφd := hφc.differentiable one_ne_zero
  have hT : ∀ᵐ x ∂μ, KQ a a' x - KQ a' a x =
      (∑ e' : FreeT b L, M a.1 e' * inner ℝ (XfField Γ J f (applyJT J B + fieldOfCoord x) B e'.1)
          (lieBasis N a.2)) *
        (inner ℝ (coordGrad φ (applyJT J B + fieldOfCoord x) a'.1.1) (lieBasis N a'.2) -
          φ (applyJT J B + fieldOfCoord x) * ∑ e' : FreeT b L, M a'.1 e' *
            inner ℝ ((applyJT J B + fieldOfCoord x - applyJT J B) e'.1) (lieBasis N a'.2)) -
      (∑ e' : FreeT b L, M a'.1 e' * inner ℝ (XfField Γ J f (applyJT J B + fieldOfCoord x) B e'.1)
          (lieBasis N a'.2)) *
        (inner ℝ (coordGrad φ (applyJT J B + fieldOfCoord x) a.1.1) (lieBasis N a.2) -
          φ (applyJT J B + fieldOfCoord x) * ∑ e' : FreeT b L, M a.1 e' *
            inner ℝ ((applyJT J B + fieldOfCoord x - applyJT J B) e'.1) (lieBasis N a.2)) := by
    filter_upwards [ae_van hS hΓt hJ] with x hx
    simp only [hKQ]
    rw [omega_eq hΓt hsym hMΓ J f B, omega_eq hΓt hsym hMΓ J f B,
      inner_coordGrad_mul' hFd hφd hx a.1.1 a'.1.2, inner_coordGrad_mul' hFd hφd hx a'.1.1 a.1.2,
      dOmega_symm hS hΓt J f B hJ hh h1 hC h2 hx a a']
    ring
  show ∫ x, 0 * φ (applyJT J B + fieldOfCoord x) ∂μ = _
  rw [← integral_congr_ae hT, integral_sub (hKQi a a') (hKQi a' a), hKQ0, hKQ0]
  simp

end YMFlow.M2.Proofs.GaussEquation
