module

public import YMFlow.M2.Proofs.GaussEquation.Div
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09

/-!
# x.gaussequation, helper: (e.covformula) (09:135-146)

`cov[f, G] = E[(f - E f) G] = E[G(⟨M(A-JB), 𝖷^f⟩ - Σ_e ∂_e·𝖷^f_e)]` (the divergence of `𝖷^f`, `div_Xf`)
`= E[Σ_e ⟨∂_eG, 𝖷^f_e⟩]` (the integration by parts `hs_ibp`) `= E[𝓜_G f]` (`MG_eq`).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L Lc : ℕ+} {b : ℕ}

section AE

variable {Γ : Link (Torus L) → Link (Torus L) → ℝ}
  (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
  {J0 : Field (Torus L) (Lie N)} (hJ0 : ∀ e, inTreeT b e → J0 e = 0)

include hS hΓt hJ0 in
theorem ae_van : ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)),
    ∀ e, inTreeT b e → (J0 + fieldOfCoord x) e = 0 := by
  filter_upwards [ae_T Γ hS hΓt] with x hx
  intro e he
  have := hx e he
  simp only [Pi.add_apply, hJ0 e he, zero_add]
  exact this

include hS hΓt hJ0 in
theorem memLp_zt {V : Type} [NormedAddCommGroup V] {g : Field (Torus L) (Lie N) → V}
    (hc : Continuous (fun A => g (zeroTree b A))) (hP : PG (fun A => g (zeroTree b A))) :
    MemLp (fun x => g (J0 + fieldOfCoord x)) 2 (multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  refine (memLp_two_of_PG _ ((hc.comp (continuous_const.add (Lib.Graphs.Tcl N L).continuous)).aestronglyMeasurable)
    (hP.comp_affine J0 (Lib.Graphs.Tcl N L))).ae_eq ((ae_van hS hΓt hJ0).mono fun x hx => ?_)
  show g (zeroTree b (J0 + Lib.Graphs.Tcl N L x)) = g (J0 + fieldOfCoord x)
  rw [Lib.Graphs.Tcl_apply, Lib.Graphs.zeroTree_eq_self hx]

end AE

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

include hΓt hsym in
/-- `𝓜_G f = Σ_e ⟨∂_eG, 𝖷^f_e⟩`. -/
theorem MG_eq (G : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus L) (Lie N)) :
    MG Γ J G f A B = ∑ e : FreeT b L, inner ℝ (coordGrad (fun A' => G A' B) A e.1) (XfField Γ J f A B e.1) := by
  unfold MG
  rw [Lib.Series.sum_free b _ fun e he => by simp [hΓt e he]]
  have h1 : ∀ e : FreeT b L, ∑ e', Γ e.1 e' * inner ℝ (fBracket Γ J f e.1 A B)
      (coordGrad (fun A' => G A' B) A e') = ∑ e' : FreeT b L, Γ e.1 e'.1 *
        inner ℝ (fBracket Γ J f e.1 A B) (coordGrad (fun A' => G A' B) A e'.1) := fun e =>
    Lib.Series.sum_free b _ fun e' he' => by rw [hsym, hΓt e' he', zero_mul]
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Xf_free hΓt hsym J f B A e.1, inner_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [inner_smul_right, hsym, real_inner_comm]

include hS hΓt hsym hMΓ hMsym J hJ hh h0 h1 hC h2 in
/-- **(e.covformula)** at a coarse field `B` (09:135-146). -/
theorem cov_B (G : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) {CG : ℝ} {qG : ℕ}
    (hhG : ContDiff ℝ 2 (fun A => G (zeroTree b A) B)) (hG0 : Lib.Taylor.PB (fun A => G (zeroTree b A) B) CG qG)
    (hG1 : Lib.Taylor.PB (fderiv ℝ (fun A => G (zeroTree b A) B)) CG qG) :
    GaussCovDomain Γ (fun Z => f (applyJT J B + Z) B) (fun Z => G (applyJT J B + Z) B) ∧
      Integrable (fun x => MG Γ J G f (applyJT J B + fieldOfCoord x) B)
        (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
      gaussCovT Γ (fun Z => f (applyJT J B + Z) B) (fun Z => G (applyJT J B + Z) B) =
        gaussExpT Γ (fun Z => MG Γ J G f (applyJT J B + Z) B) := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  have hfm : MemLp (fun x => f (applyJT J B + fieldOfCoord x) B) 2 μ :=
    memLp_zt hS hΓt hJ (g := fun A => f A B) hh.continuous ⟨C, q, h0⟩
  have hGm : MemLp (fun x => G (applyJT J B + fieldOfCoord x) B) 2 μ :=
    memLp_zt hS hΓt hJ (g := fun A => G A B) hhG.continuous ⟨CG, qG, hG0⟩
  have hfi := hfm.integrable one_le_two
  have hGi := hGm.integrable one_le_two
  have hfGi : Integrable (fun x => f (applyJT J B + fieldOfCoord x) B *
      G (applyJT J B + fieldOfCoord x) B) μ := hfm.integrable_mul hGm
  obtain ⟨hXc, hX0, hX1⟩ := Xf_facts hS hΓt hsym J f B hJ hh h1 hC h2
  obtain ⟨hli, hri, heq⟩ := hs_ibp (X := fun A => XfField Γ J f A B) (G := fun A => G A B) hXc
    (hhG.of_le (by norm_num)) hX0 hX1 ⟨CG, qG, hG0⟩ ⟨CG, qG, hG1⟩ hS hΓt hsym hMΓ hJ
  have hMG : ∀ A, MG Γ J G f A B = ∑ e : FreeT b L,
      inner ℝ (coordGrad (fun A' => G A' B) A e.1) (XfField Γ J f A B e.1) :=
    MG_eq hΓt hsym J f B G
  refine ⟨⟨hS, hfi, hGi, hfGi⟩, hri.congr (ae_of_all _ fun x => (hMG _).symm), ?_⟩
  set c := gaussExpT Γ (fun Z => f (applyJT J B + Z) B)
  calc gaussCovT Γ (fun Z => f (applyJT J B + Z) B) (fun Z => G (applyJT J B + Z) B)
      = ∫ x, (f (applyJT J B + fieldOfCoord x) B - c) * G (applyJT J B + fieldOfCoord x) B ∂μ := by
        show gaussExpT Γ (fun Z => f (applyJT J B + Z) B * G (applyJT J B + Z) B) -
          c * gaussExpT Γ (fun Z => G (applyJT J B + Z) B) = _
        have e1 : gaussExpT Γ (fun Z => f (applyJT J B + Z) B * G (applyJT J B + Z) B) =
            ∫ x, f (applyJT J B + fieldOfCoord x) B * G (applyJT J B + fieldOfCoord x) B ∂μ := rfl
        have e2 : gaussExpT Γ (fun Z => G (applyJT J B + Z) B) =
            ∫ x, G (applyJT J B + fieldOfCoord x) B ∂μ := rfl
        rw [e1, e2, ← integral_const_mul, ← integral_sub hfGi (hGi.const_mul c)]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
    _ = _ := integral_congr_ae (((ae_van hS hΓt hJ)).mono fun x hx => by
        show _ = G (applyJT J B + fieldOfCoord x) B * _
        rw [div_Xf hS hΓt hsym hMΓ hMsym J f B hJ hh h0 h1 hC h2 hx]
        ring)
    _ = _ := heq
    _ = gaussExpT Γ (fun Z => MG Γ J G f (applyJT J B + Z) B) :=
        integral_congr_ae (ae_of_all _ fun x => (hMG _).symm)

end YMFlow.M2.Proofs.GaussEquation
