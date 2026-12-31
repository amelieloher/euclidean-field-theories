module

public import YMFlow.M1.Proofs.LinkRP.Geom
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc02

/-!
# LinkRP: gauge invariance of the action, of `F(U^R)`, and the rho lemmas
-/

public section

namespace YMFlow.M1.LinkRP

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem rho_conj_inv (d V : SU N) : rho (d⁻¹ * V⁻¹ * d) = rho V := by
  simpa using (Lib.Haar.rho_conj d⁻¹ V⁻¹).trans (Lib.Misc.rho_inv V)

theorem hol_gauge (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) (p : Plaq (Torus L)) :
    hol (gaugeAct g U) p = g p.1 * hol U p * (g p.1)⁻¹ := by
  simp only [hol, gaugeAct, Link.tgt]
  rw [add_right_comm p.1 (unit p.2.1.1) (unit p.2.1.2)]
  group

theorem wilsonAction_gauge (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) :
    wilsonAction (gaugeAct g U) = wilsonAction U := by
  unfold wilsonAction
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hol_gauge, Lib.Haar.rho_conj]

theorem pull_gauge (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) :
    (YMFlow.LinkRP.reflT L).pull (gaugeAct g U) =
      gaugeAct (fun x => g (Rpt x)) ((YMFlow.LinkRP.reflT L).pull U) := by
  funext ⟨x, i⟩
  by_cases hi : i = 3
  · subst hi
    simp only [pull_refl, gaugeAct, sig, if_true, Link.tgt]
    rw [Rpt_add_unit_three]
    have : Rpt x - unit 3 + unit 3 = Rpt x := sub_add_cancel _ _
    simp only [this]
    group
  · simp only [pull_refl, gaugeAct, sig, hi, if_false, Link.tgt]
    rw [Rpt_add_unit_of_ne _ hi]

end YMFlow.M1.LinkRP
