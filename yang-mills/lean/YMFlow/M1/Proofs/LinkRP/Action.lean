module

public import YMFlow.M1.Proofs.LinkRP.Cross
import YMFlow.Lib.Misc.Misc11

/-!
# LinkRP: the action of the gauge fixed field (note:2011-2013)

`S(Θ U) = S_+(U) + S_+(U^R) + ∑_{q crossing} ρ(U_{a_q} (U^R_{a_q})⁻¹)`.
-/

@[expose] public section

namespace YMFlow.M1.LinkRP

open YMFlow

variable {N : ℕ} {L : ℕ+} {h : ℕ}

theorem action_split (W : Field (Torus L) (SU N)) :
    wilsonAction W = (∑ p ∈ PP L h, rho (hol W p)) + (∑ p ∈ PM L h, rho (hol W p)) +
      ∑ p ∈ PQ L h, rho (hol W p) := by
  classical
  unfold wilsonAction
  simp only [PP, PM, PQ, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hn : ¬ ((∀ k, p.links k ∈ YMFlow.LinkRP.PlusLinks L h) ∧ ∀ k, p.links k ∈ MinusLinks L h) := by
    rw [allP_iff, allM_iff]
    omega
  by_cases a : ∀ k, p.links k ∈ YMFlow.LinkRP.PlusLinks L h
  · have b : ¬ ∀ k, p.links k ∈ MinusLinks L h := fun b => hn ⟨a, b⟩
    simp [a, b]
  · by_cases b : ∀ k, p.links k ∈ MinusLinks L h <;> simp [a, b]

theorem pull_Theta_P (hL : (L : ℕ) = 2 * h) (U : Field (Torus L) (SU N)) {e : Link (Torus L)}
    (he : e ∈ YMFlow.LinkRP.PlusLinks L h) :
    (YMFlow.LinkRP.reflT L).pull (Theta h U) e = (YMFlow.LinkRP.reflT L).pull U e := by
  rw [pull_refl, pull_refl, Theta_of_M (sig_P hL e he)]

theorem action_theta (hL : (L : ℕ) = 2 * h) (hh : 1 ≤ h) (U : Field (Torus L) (SU N)) :
    wilsonAction (Theta h U) = (∑ p ∈ PP L h, rho (hol U p)) +
      (∑ p ∈ PP L h, rho (hol ((YMFlow.LinkRP.reflT L).pull U) p)) +
      ∑ p ∈ PQ L h, rho (U (aq h p) * ((YMFlow.LinkRP.reflT L).pull U (aq h p))⁻¹) := by
  classical
  have h1 : ∑ p ∈ PP L h, rho (hol (Theta h U) p) = ∑ p ∈ PP L h, rho (hol U p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [PP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Lib.Misc.hol_congr_LinkRP (U := U)]
    intro k
    exact Theta_of_P (hp k)
  have h2 : ∑ p ∈ PM L h, rho (hol (Theta h U) p) =
      ∑ p ∈ PP L h, rho (hol ((YMFlow.LinkRP.reflT L).pull U) p) := by
    refine Finset.sum_nbij' Rpl Rpl (fun p hp => Rpl_mem_PP hL hp) (fun p hp => Rpl_mem_PM hL hp)
      (fun p _ => Rpl_Rpl p) (fun p _ => Rpl_Rpl p) fun p hp => ?_
    have hp' := Rpl_mem_PP hL hp
    simp only [PP, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    have e := rho_hol_pull (Theta h U) (Rpl p)
    rw [Rpl_Rpl] at e
    rw [← e]
    congr 1
    refine Lib.Misc.hol_congr_LinkRP fun k => ?_
    exact pull_Theta_P hL U (hp' k)
  have h3 : ∑ p ∈ PQ L h, rho (hol (Theta h U) p) =
      ∑ p ∈ PQ L h, rho (U (aq h p) * ((YMFlow.LinkRP.reflT L).pull U (aq h p))⁻¹) :=
    Finset.sum_congr rfl fun p hp => rho_cross hL hh hp U
  rw [action_split (h := h), h1, h2, h3]

end YMFlow.M1.LinkRP
