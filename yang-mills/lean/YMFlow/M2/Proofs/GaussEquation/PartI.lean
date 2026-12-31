module

public import YMFlow.M2.Proofs.GaussEquation.Interp2
public import YMFlow.M2.Proofs.GaussEquation.Meas
public import YMFlow.M2.Proofs.GaussEquation.Setup
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: PartInterp

`f_{[e]} ∘ zeroTree` is `C¹` with polynomial bounds (it is `Gh e ∘ zeroTree`), and the assembly of the clauses of
`Interp.lean`, `Interp2.lean` and `Meas.lean` for `Γ^Λ`, `J^Λ` of `K = D²W_0(1)` (`Setup.lean`).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L Lc : ℕ+} {b : ℕ}

section Setting

variable {Γ : Link (Torus L) → Link (Torus L) → ℝ}
  (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
  (J : Link (Torus L) → Link (Torus Lc) → ℝ)
  (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))
  (hJ : ∀ e, inTreeT b e → applyJT J B e = 0)
  {C : ℝ} {q : ℕ} (hh : ContDiff ℝ 2 (fun A => f (zeroTree b A) B))
  (h1 : Lib.Taylor.PB (fderiv ℝ (fun A => f (zeroTree b A) B)) C q)
  (hC : 0 ≤ C) (h2 : Lib.Taylor.PB2 (fun A => f (zeroTree b A) B) C q)

include hS hΓt hJ in
theorem fBracket_zt_eq (e : FreeT b L) :
    (fun A => fBracket Γ J f e.1 (zeroTree b A) B) = fun A =>
      Lib.Taylor.Gh (multivariateGaussian 0 (covMatT (N := N) Γ)) (fun A => f (zeroTree b A) B) (applyJT J B)
        (Lib.Graphs.Tcl N L) e.1 (Lib.Taylor.ztCLM N b L A) :=
  funext fun A => by
    rw [Lib.Taylor.ztCLM_apply]
    exact fBracket_eq hS hΓt J f B hJ ((@Lib.Graphs.zeroTree_apply_of_tree _ _ _ A)) e.2

include hS hΓt hJ hh h1 hC h2 in
/-- `f_{[e]} ∘ zeroTree` is `C¹` (09:133). -/
theorem contDiff_fBracket_zt (e : FreeT b L) :
    ContDiff ℝ 1 (fun A => fBracket Γ J f e.1 (zeroTree b A) B) := by
  rw [fBracket_zt_eq hS hΓt J f B hJ e]
  exact (contDiff_Gh _ hh h1 h2 hC (applyJT J B) (Lib.Graphs.Tcl N L) e.1).comp (Lib.Taylor.ztCLM N b L).contDiff

include hS hΓt hJ hh h1 hC h2 in
/-- `f_{[e]}` and its derivative grow at most polynomially (09:133). -/
theorem bound_fBracket (e : FreeT b L) :
    ∃ (C' : ℝ) (k : ℕ), ∀ A : Field (Torus L) (Lie N), (∀ e'', inTreeT b e'' → A e'' = 0) →
      ‖fBracket Γ J f e.1 A B‖ ≤ C' * (1 + ‖A‖) ^ k ∧
        ‖fderiv ℝ (fun A' => fBracket Γ J f e.1 (zeroTree b A') B) A‖ ≤ C' * (1 + ‖A‖) ^ k := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  set G := Lib.Taylor.Gh μ (fun A => f (zeroTree b A) B) (applyJT J B) (Lib.Graphs.Tcl N L) e.1
  refine ⟨Lib.Taylor.kLam N L e.1 * C * (1 + (‖applyJT J B‖ + ‖Lib.Graphs.Tcl N L‖)) ^ q * Mq μ q, q, fun A hA => ⟨?_, ?_⟩⟩
  · rw [fBracket_eq hS hΓt J f B hJ hA e.2]
    exact norm_Gh_le μ hh h1 _ _ e.1 A
  · rw [fBracket_zt_eq hS hΓt J f B hJ e]
    have hzA : Lib.Taylor.ztCLM N b L A = A := by rw [Lib.Taylor.ztCLM_apply]; exact Lib.Graphs.zeroTree_eq_self hA
    have hG : HasFDerivAt G (fderiv ℝ G (Lib.Taylor.ztCLM N b L A)) (Lib.Taylor.ztCLM N b L A) :=
      (hasFDerivAt_Gh' μ hh h1 h2 hC _ _ e.1 _).differentiableAt.hasFDerivAt
    have hd : HasFDerivAt (fun A => G (Lib.Taylor.ztCLM N b L A))
        ((fderiv ℝ G (Lib.Taylor.ztCLM N b L A)).comp (Lib.Taylor.ztCLM N b L)) A := hG.comp A (Lib.Taylor.ztCLM N b L).hasFDerivAt
    rw [hd.fderiv, hzA]
    have hK := norm_fderiv_Gh_le μ hh h1 h2 hC (applyJT J B) (Lib.Graphs.Tcl N L) e.1 A
    have hK0 : 0 ≤ Lib.Taylor.kLam N L e.1 * C * (1 + (‖applyJT J B‖ + ‖Lib.Graphs.Tcl N L‖)) ^ q * Mq μ q *
        (1 + ‖A‖) ^ q := by
      have := kLam_nonneg (N := N) e.1
      have := Mq_nonneg μ q
      positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun u => ?_
    rw [ContinuousLinearMap.comp_apply]
    calc ‖fderiv ℝ G A (Lib.Taylor.ztCLM N b L u)‖ ≤ ‖fderiv ℝ G A‖ * ‖Lib.Taylor.ztCLM N b L u‖ :=
          (fderiv ℝ G A).le_opNorm _
      _ ≤ ‖fderiv ℝ G A‖ * ‖u‖ := by
          gcongr; rw [Lib.Taylor.ztCLM_apply]; exact Lib.Taylor.norm_zeroTree_le u
      _ ≤ _ := by gcongr

end Setting

variable {ε : ℝ}

/-- **PartInterp** of x.gaussequation (09:110-133). -/
theorem partInterp {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) :
    _root_.YMFlow.M2.GaussEquation.PartInterp N ε K := by
  intro c Cj W0 C0 hW F m hm1 Γ J μ f hfm hf
  have hM := stepMat_posDef hFl W0 hW F hm1
  have hS : (covMatT (N := N) Γ).PosSemidef := (@Lib.Resolvent.covPSDT_gammaT _ _ _ _ _ hM)
  have hΓt : ∀ e, inTreeT K.b e → ∀ e', Γ e e' = 0 := fun e he e' =>
    Lib.Graphs.gammaT_tree_left K.params _ _ _ he e'
  have hsym : ∀ e e', Γ e e' = Γ e' e := (@Lib.Resolvent.gammaT_symm _ _ _ _ hM)
  have hJ : ∀ (B : Field (Torus (F.side (m + 1))) (Lie N)) e, inTreeT K.b e → applyJT J B e = 0 :=
    fun B e he => Lib.Graphs.applyJT_tree K.params _ _ _ B he
  refine ⟨fun e => ⟨measurable_fBracket hS hΓt J f hJ hfm
    (fun B => (Lib.Taylor.hyp_PB F m f hf B).1.differentiable (by norm_num)) e.2, fun B => ?_⟩,
    fun A B hA => ?_⟩
  · obtain ⟨hh, C, q, _, h1, hC, h2⟩ := Lib.Taylor.hyp_PB F m f hf B
    exact ⟨contDiff_fBracket_zt hS hΓt J f B (hJ B) hh h1 hC h2 e,
      bound_fBracket hS hΓt J f B (hJ B) hh h1 hC h2 e⟩
  · obtain ⟨hh, C, q, h0, h1, hC, h2⟩ := Lib.Taylor.hyp_PB F m f hf B
    exact ⟨fun ϑ hϑ => ⟨integ_f hS hΓt J f B (hJ B) hh h0 hA hϑ,
        fun e => integ_grad hS hΓt J f B (hJ B) hh h1 hA hϑ e⟩,
      fun e => intervalIntegrable_gradTheta hS hΓt J f B (hJ B) hh h1 hA e,
      fun ϑ hϑ e e' => integ_second hS hΓt J f B (hJ B) hh hC h2 hA hϑ e e',
      fun e e' a a' => intervalIntegrable_second hS hΓt J f B (hJ B) hh hC h2 hA e e' a a',
      fun ϑ hϑ => hasDerivAt_fTheta hS hΓt hsym J f B (hJ B) hh h0 h1 hC h2 hA hϑ,
      fun e e' => hasFDerivAt_fBracket hS hΓt J f B (hJ B) hh h1 hC h2 hA e e',
      fun e e' X Y => fBracket_closed hS hΓt J f B (hJ B) hh h1 hC h2 hA e e' X Y,
      intervalIntegrable_phi hS hΓt J f B (hJ B) hh h0 h1 h2 hA,
      fun e => phiF_grad hS hΓt J f B (hJ B) hh h0 h1 h2 hA e,
      interpolation hS hΓt hsym J f B (hJ B) hh h0 h1 hC h2 hA⟩

end YMFlow.M2.Proofs.GaussEquation
