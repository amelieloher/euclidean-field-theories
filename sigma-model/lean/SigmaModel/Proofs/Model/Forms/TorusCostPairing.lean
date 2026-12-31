module

public import SigmaModel.Statements.Model.CostDual
import SigmaModel.Proofs.Bg.Forms.Penalty.LinkCosts
import SigmaModel.Proofs.Bg.Forms.Penalty.PenaltySpeed
import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
import SigmaModel.Proofs.Bg.Forms.Links.LinkRelations
import SigmaModel.Proofs.FormCalc.Cost.Torus

/-! The torus rotation cost and the full Hodge pairing, L400–L402, L4737–L4749. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel
open Bg FormCalc Bg.FormLinks

theorem TorusCostPairing.proof : TorusCostPairing.Stmt := by
  intro n hn β hβ R _ hR A hA
  let ν := torusLaw β R R n
  have hcard : 0 < Fintype.card (Site R R) := Fintype.card_pos
  obtain ⟨hc, hp⟩ := LinkCosts.proof (Site R R) n ν hcard
  obtain ⟨hU, hcost⟩ := hc A hA
  have he : oneCls ℝ ν (rotField A) = cls ν (rotArr (fun _ => (1 : ℝ)) fun _ => A) := by
    unfold oneCls rotArr
    congr 1
    funext q I
    change rotField A q (I 0).1 (I 0).2 = 1 * rotField A q (I 0).1 (I 0).2
    rw [one_mul]
  have ht := FormCalc.CostTorus.proof ℝ n (by omega) β R R A hA
  change _ ∧ _ at ht
  refine ⟨?_, ?_⟩
  · apply ((LinkRelations.proof (Site R R) n ν).2.2 _ _ hU (MemLp.zero)).2
    rw [he]
    have hzero : funCls ν (0 : Config (Site R R) n → ℝ) = 0 := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [fun_isClass (ν := ν) (f := 0) MemLp.zero,
        Lp.coeFn_zero (Arr ℝ (Site R R) n 0) 2 ν] with q hq hz
      change (funCls ν (0 : Config (Site R R) n → ℝ)).val q =
        (0 : Lp (Arr ℝ (Site R R) n 0) 2 ν) q
      rw [hz]
      exact hq.trans (by ext I; simp [arr, funArr])
    rw [hzero]
    exact ht.1
  · intro w hw
    rw [hcost w hw.le, (PenaltySpeed.proof ℝ (Site R R) n 1 ν w hw _).1,
      hp _ hU _ (inv_pos.mpr hw), he]
    have hspeed := congrArg (fun s : ℝ =>
      ‖minPair (hodgeGraph ℝ ν (fun _ => s) 0)
        (cls ν (rotArr (fun _ => (1 : ℝ)) fun _ => A))‖ ^ 2) (Real.sqrt_inv w)
    refine Eq.trans ?_ hspeed.symm
    change _ = ‖minPair (hodgeGraph ℝ (torusLaw β R R n) (fun _ => (√w)⁻¹) 0)
      (cls (torusLaw β R R n) (rotArr (fun _ => (1 : ℝ)) fun _ => A))‖ ^ 2
    rw [ht.2 _ (inv_ne_zero (Real.sqrt_ne_zero'.2 hw))]
    simp [WithLp.prod_norm_sq_eq_of_L2, ν]

end SigmaModel
