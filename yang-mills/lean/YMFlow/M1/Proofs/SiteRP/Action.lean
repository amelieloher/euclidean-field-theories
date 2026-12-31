module

public import YMFlow.M1.Proofs.SiteRP.PlaqLinks
public import YMFlow.Defs.Measure
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13

/-!
# Wilson's action splits as `a(U) + a(U^Θ) - c(U)` (helper of SiteRP)
-/

@[expose] public section

namespace YMFlow.M1.SiteRP

open YMFlow

variable {N : ℕ} {L : ℕ+} (i : Dir) (k : ℤ)

open Classical in
/-- The sum of `ρ(U(p))` over the plaquettes with all four links in `Λ_+`. -/
noncomputable def aAct (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ p : Plaq (Torus L), if Pp i k p then rho (hol U p) else 0

open Classical in
/-- The sum of `ρ(U(p))` over the plaquettes in `Λ_+` and in `Λ_-`. -/
noncomputable def cAct (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ p : Plaq (Torus L), if Pp i k p ∧ Pm i k p then rho (hol U p) else 0

theorem aAct_congr (U U' : Field (Torus L) (SU N)) (h : ∀ e ∈ halfLinks L i k, U e = U' e) :
    aAct i k U = aAct i k U' := by
  unfold aAct
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : Pp i k p
  · rw [if_pos hp, if_pos hp, Lib.Misc.hol_congr_LinkRP (W := U) (U := U') (p := p) fun j => h _ (hp j)]
  · rw [if_neg hp, if_neg hp]

theorem cAct_congr (U U' : Field (Torus L) (SU N))
    (h : ∀ e ∈ halfLinks L i k, tau L i k e ∈ halfLinks L i k → U e = U' e) :
    cAct i k U = cAct i k U' := by
  unfold cAct
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : Pp i k p ∧ Pm i k p
  · rw [if_pos hp, if_pos hp, Lib.Misc.hol_congr_LinkRP (W := U) (U := U') (p := p) fun j => h _ (hp.1 j) (hp.2 j)]
  · rw [if_neg hp, if_neg hp]

theorem continuous_aAct : Continuous (aAct i k : Field (Torus L) (SU N) → ℝ) := by
  classical
  unfold aAct
  refine continuous_finsetSum _ fun p _ => ?_
  by_cases hp : Pp i k p
  · simp only [hp, if_true]
    exact (continuous_rho N).comp (Lib.Misc.continuous_hol p)
  · simp only [hp, if_false]
    exact continuous_const

theorem continuous_cAct : Continuous (cAct i k : Field (Torus L) (SU N) → ℝ) := by
  classical
  unfold cAct
  refine continuous_finsetSum _ fun p _ => ?_
  by_cases hp : Pp i k p ∧ Pm i k p
  · simp only [hp, and_self, if_true]
    exact (continuous_rho N).comp (Lib.Misc.continuous_hol p)
  · simp only [hp, if_false]
    exact continuous_const

theorem action_decomp (h4 : 4 ≤ (L : ℕ)) (hpar : (L : ℕ) % 2 = 0)
    (U : Field (Torus L) (SU N)) :
    wilsonAction U = aAct i k U + aAct i k (pullAbs (tau L i k) (sg L i k) U) - cAct i k U := by
  classical
  have h1 : aAct i k (pullAbs (tau L i k) (sg L i k) U) =
      ∑ p : Plaq (Torus L), if Pm i k p then rho (hol U p) else 0 := by
    unfold aAct
    simp_rw [rho_hol_pull]
    rw [← Equiv.sum_comp (Function.Involutive.toPerm (qp L i k) (qp_qp (i := i) (k := k)))
      (fun p => if Pm i k p then rho (hol U p) else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Function.Involutive.coe_toPerm, Pm_qp_iff]
  rw [h1]
  unfold wilsonAction aAct cAct
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases Pp_or_Pm (i := i) (k := k) h4 hpar p with hp | hp
  · by_cases hm : Pm i k p <;> simp [hp, hm]
  · by_cases hm : Pp i k p <;> simp [hp, hm]

theorem action_pull (U : Field (Torus L) (SU N)) :
    wilsonAction (pullAbs (tau L i k) (sg L i k) U) = wilsonAction U := by
  unfold wilsonAction
  simp_rw [rho_hol_pull]
  exact Equiv.sum_comp (Function.Involutive.toPerm (qp L i k) (qp_qp (i := i) (k := k)))
    (fun p => rho (hol U p))

end YMFlow.M1.SiteRP
