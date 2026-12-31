module

public import YMFlow.M2.Proofs.GaussEquation.Cut2
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: PartCov and PartHS

The assembly of `cov_B` (`Cov.lean`), `gaussDiv_Xf`, `gaussExt_Xf` (`HS1.lean`), `byparts_f` (`Cut2.lean`) and
`hs_ibp` (`HS3.lean`) for `Γ^Λ`, `M^Λ`, `J^Λ` of `K = D²W_0(1)` (`Setup.lean`).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {ε : ℝ}

/-- **PartCov** of x.gaussequation (09:135-146). -/
theorem partCov {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) :
    _root_.YMFlow.M2.GaussEquation.PartCov N ε K := by
  intro c Cj W0 C0 hW F m hm1 Γ J f G _ hf _ hG B
  have hM := stepMat_posDef hFl W0 hW F hm1
  have hS : (covMatT (N := N) Γ).PosSemidef := (@Lib.Resolvent.covPSDT_gammaT _ _ _ _ _ hM)
  have hΓt : ∀ e, inTreeT K.b e → ∀ e', Γ e e' = 0 := fun e he e' =>
    Lib.Graphs.gammaT_tree_left K.params _ _ _ he e'
  have hsym : ∀ e e', Γ e e' = Γ e' e := (@Lib.Resolvent.gammaT_symm _ _ _ _ hM)
  have hMsym : ∀ e e', stepMatT K.params (F.side (m + 1)) (F.side m) W0.kernel e e' =
      stepMatT K.params (F.side (m + 1)) (F.side m) W0.kernel e' e := fun e e' => by
    have := hM.isHermitian.apply e' e
    simpa using this
  obtain ⟨hh, C, q, h0, h1, hC, h2⟩ := Lib.Taylor.hyp_PB F m f hf B
  obtain ⟨hhG, CG, qG, hG0, hG1, _, _⟩ := Lib.Taylor.hyp_PB F m G hG B
  exact cov_B hS hΓt hsym (stepMat_mul_gamma hM) hMsym J f B (fun e he => Lib.Graphs.applyJT_tree K.params _ _ _ B he) hh h0 h1 hC h2
    G hhG hG0 hG1

/-- **PartHS** of x.gaussequation (09:133-139). -/
theorem partHS {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) :
    _root_.YMFlow.M2.GaussEquation.PartHS N ε K := by
  intro c Cj W0 C0 hW F m hm1 Γ M J μ
  have hM := stepMat_posDef hFl W0 hW F hm1
  have hS : (covMatT (N := N) Γ).PosSemidef := (@Lib.Resolvent.covPSDT_gammaT _ _ _ _ _ hM)
  have hΓt : ∀ e, inTreeT K.b e → ∀ e', Γ e e' = 0 := fun e he e' =>
    Lib.Graphs.gammaT_tree_left K.params _ _ _ he e'
  have hsym : ∀ e e', Γ e e' = Γ e' e := (@Lib.Resolvent.gammaT_symm _ _ _ _ hM)
  have hMsym : ∀ e e', M e e' = M e' e := fun e e' => by
    have := hM.isHermitian.apply e' e
    simpa using this
  have hMΓ := stepMat_mul_gamma hM
  have hJ : ∀ (B : Field (Torus (F.side (m + 1))) (Lie N)) e, inTreeT K.b e → applyJT J B e = 0 :=
    fun B e he => Lib.Graphs.applyJT_tree K.params _ _ _ B he
  refine ⟨fun f _ hf B => ?_, fun X G hXc hGc hb B => ?_⟩
  · obtain ⟨hh, C, q, h0, h1, hC, h2⟩ := Lib.Taylor.hyp_PB F m f hf B
    have hdiv := gaussDiv_Xf hS hΓt hsym hMΓ hMsym J f B (hJ B) hh h0 h1 hC h2
    refine ⟨⟨⟨_, hdiv⟩, fun _ _ _ => 0, gaussExt_Xf hS hΓt hsym hMΓ J f B (hJ B) hh h1 hC h2,
      memLp_const _⟩, hdiv, gaussExt_Xf hS hΓt hsym hMΓ J f B (hJ B) hh h1 hC h2,
      fun Y g _ hYg => ?_⟩
    obtain ⟨_, hYm, hgm, hYdiv⟩ := hYg
    have hg0 : ∫ x, g (applyJT J B + fieldOfCoord x) ∂μ = 0 := by
      have := hYdiv (fun _ => 1) contDiff_const ⟨1, fun A => ⟨by simp, by
        rw [fderiv_fun_const, Pi.zero_apply]
        exact (le_of_eq ContinuousLinearMap.opNorm_zero).trans zero_le_one⟩⟩
      simp only [one_mul] at this
      rw [← this]
      simp [coordGrad]
    have hfm : MemLp (fun x => f (applyJT J B + fieldOfCoord x) B) 2 μ :=
      memLp_zt hS hΓt (hJ B) (g := fun A => f A B) hh.continuous ⟨C, q, h0⟩
    have hfg : Integrable (fun x => f (applyJT J B + fieldOfCoord x) B * g (applyJT J B + fieldOfCoord x))
        μ := hfm.integrable_mul hgm
    rw [← byparts_f hS hΓt (hJ B) (f0 := fun A => f A B) (hh.of_le (by norm_num)) ⟨C, q, h0⟩ ⟨C, q, h1⟩
      Y g hYm hgm hYdiv]
    have hsub : ∀ x, (f (applyJT J B + fieldOfCoord x) B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B)) *
        g (applyJT J B + fieldOfCoord x) = f (applyJT J B + fieldOfCoord x) B * g (applyJT J B + fieldOfCoord x) -
          gaussExpT Γ (fun Z => f (applyJT J B + Z) B) * g (applyJT J B + fieldOfCoord x) := fun x => by ring
    simp only [hsub]
    rw [integral_sub hfg ((hgm.integrable one_le_two).const_mul _), integral_const_mul, hg0, mul_zero,
      sub_zero]
  · obtain ⟨C', k, hb'⟩ := hb
    have hC' : 0 ≤ C' := by
      have := (hb' 0 fun _ _ => rfl).1
      rw [norm_zero, add_zero, one_pow, mul_one] at this
      exact (norm_nonneg _).trans this
    have hX0 := PG_zt (g := X) hC' fun A hA => (hb' A hA).1
    have hX1 := PG_fderiv_zt (g := X) (hXc.differentiable one_ne_zero) hC' fun A hA => (hb' A hA).2.1
    have hG0 := PG_zt (g := G) hC' fun A hA => by rw [Real.norm_eq_abs]; exact (hb' A hA).2.2.1
    have hG1 := PG_fderiv_zt (g := G) (hGc.differentiable one_ne_zero) hC' fun A hA => (hb' A hA).2.2.2
    exact hs_ibp hXc hGc hX0 hX1 hG0 hG1 hS hΓt hsym hMΓ (hJ B)

end YMFlow.M2.Proofs.GaussEquation
