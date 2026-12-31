module

public import YMFlow.M2.Proofs.GaussEquation.XF
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09

/-!
# x.gaussequation, helper: the divergence of `𝖷^f` (09:133)

At a field `A` which vanishes on `𝒯`, with `MΓ = 1` on the free links (`M` symmetric),
`Σ_{e,e'} M(e,e')⟨(A-JB)_{e'}, 𝖷^f_e⟩ - Σ_e Σ_a ⟨t_a, ∂_{e,t_a}𝖷^f_e⟩ = f(A,B) - E[f(JB+Z,B)]`:
the first sum is `Σ_e ⟨(A-JB)_e, f_{[e]}⟩` and the second `Σ_{e,e'} Γ(e,e') ∂_{e'}·f_{[e]}`, so this is
(e.interpolation) (`interpolation`).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L Lc : ℕ+} {b : ℕ}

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
  {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0)

include hΓt hsym hMΓ hMsym in
theorem div_first (u : Field (Torus L) (Lie N)) :
    ∑ e : FreeT b L, ∑ e' : FreeT b L, M e e' * inner ℝ (u e'.1) (XfField Γ J f A B e.1) =
      ∑ e : FreeT b L, inner ℝ (u e.1) (fBracket Γ J f e.1 A B) := by
  calc ∑ e : FreeT b L, ∑ e' : FreeT b L, M e e' * inner ℝ (u e'.1) (XfField Γ J f A B e.1)
      = ∑ e : FreeT b L, ∑ e' : FreeT b L, ∑ e'' : FreeT b L,
          M e e' * (Γ e.1 e''.1 * inner ℝ (u e'.1) (fBracket Γ J f e''.1 A B)) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
        rw [Xf_free hΓt hsym J f B A e.1, inner_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e'' _ => by rw [inner_smul_right]
    _ = ∑ e' : FreeT b L, ∑ e'' : FreeT b L, ∑ e : FreeT b L,
          M e e' * (Γ e.1 e''.1 * inner ℝ (u e'.1) (fBracket Γ J f e''.1 A B)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e' _ => Finset.sum_comm
    _ = ∑ e' : FreeT b L, ∑ e'' : FreeT b L,
          (if e' = e'' then 1 else 0) * inner ℝ (u e'.1) (fBracket Γ J f e''.1 A B) := by
        refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e'' _ => ?_
        rw [← hMΓ e' e'', Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [hMsym e e']; ring
    _ = ∑ e : FreeT b L, inner ℝ (u e.1) (fBracket Γ J f e.1 A B) := by
        refine Finset.sum_congr rfl fun e' _ => ?_
        simp

include hS hΓt hsym J hJ hh h1 hC h2 hA in
theorem fderiv_Xf_line (e : FreeT b L) :
    fderiv ℝ (fun Y : Lie N => XfField Γ J f (A + atLink e.1 Y) B e.1) 0 =
      ∑ e'' : FreeT b L, Γ e.1 e''.1 •
        fderiv ℝ (fun Z : Lie N => fBracket Γ J f e''.1 (A + atLink e.1 Z) B) 0 := by
  have hfun : (fun Y : Lie N => XfField Γ J f (A + atLink e.1 Y) B e.1) =
      fun Y => ∑ e'' : FreeT b L, Γ e.1 e''.1 • fBracket Γ J f e''.1 (A + atLink e.1 Y) B :=
    funext fun Y => Xf_free hΓt hsym J f B _ e.1
  rw [hfun]
  exact (HasFDerivAt.fun_sum fun e'' _ =>
    ((hasFDerivAt_fBracket_shift hS hΓt J f B hJ hA hh h1 hC h2 e'' e).differentiableAt.hasFDerivAt).const_smul
      (Γ e.1 e''.1)).fderiv

include hS hΓt hsym J hJ hh h1 hC h2 hA in
theorem div_second :
    ∑ e : FreeT b L, ∑ a, inner ℝ (lieBasis N a)
      (fderiv ℝ (fun Y : Lie N => XfField Γ J f (A + atLink e.1 Y) B e.1) 0 (lieBasis N a)) =
    ∑ e : FreeT b L, ∑ e' : FreeT b L, Γ e.1 e'.1 *
      ∑ a, inner ℝ (lieBasis N a)
        (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a)) := by
  calc ∑ e : FreeT b L, ∑ a, inner ℝ (lieBasis N a)
          (fderiv ℝ (fun Y : Lie N => XfField Γ J f (A + atLink e.1 Y) B e.1) 0 (lieBasis N a))
      = ∑ e : FreeT b L, ∑ e'' : FreeT b L, Γ e.1 e''.1 * ∑ a, inner ℝ (lieBasis N a)
          (fderiv ℝ (fun Z : Lie N => fBracket Γ J f e''.1 (A + atLink e.1 Z) B) 0 (lieBasis N a)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [fderiv_Xf_line hS hΓt hsym J f B hJ hh h1 hC h2 hA e]
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
          Pi.smul_apply, inner_sum, inner_smul_right, Finset.mul_sum]
        exact Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by rw [hsym]

include hS hΓt hsym hMΓ hMsym J hJ hh h0 h1 hC h2 hA in
/-- **The divergence of `𝖷^f` is `f - E[f(JB+Z,B)]`** (09:133). -/
theorem div_Xf :
    (∑ e : FreeT b L, ∑ e' : FreeT b L,
        M e e' * inner ℝ ((A - applyJT J B) e'.1) (XfField Γ J f A B e.1)) -
      ∑ e : FreeT b L, ∑ a, inner ℝ (lieBasis N a)
        (fderiv ℝ (fun Y : Lie N => XfField Γ J f (A + atLink e.1 Y) B e.1) 0 (lieBasis N a)) =
    f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B) := by
  rw [interpolation hS hΓt hsym J f B hJ hh h0 h1 hC h2 hA, div_first hΓt hsym hMΓ hMsym J f B,
    div_second hS hΓt hsym J f B hJ hh h1 hC h2 hA]

end YMFlow.M2.Proofs.GaussEquation
