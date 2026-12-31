module

public import SigmaModel.Proofs.Pin.Descent.Components
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The descent scores are future measurable and square integrable (L4317–L4318). -/

public section

open MeasureTheory
open Classical
namespace SigmaModel.PinDescent

open Bg

variable {X : TorusChain} {n J L : ℕ} [NeZero L]
variable (P : LiftData X n J L) (S : ActionData X n J)

theorem pinConfig_pinHistory (r : Config (X.PinSite J) n) :
    X.pinConfig (X.pinHistory r) = r := by
  funext z
  rcases z with ⟨l, x⟩
  rfl

theorem smooth_weight {F : X.LocHistory J n → ℝ}
    (hF : PinSmooth (fun r => F (X.pinHistory r))) :
    PinSmooth (fun r => P.weight F (X.pinHistory r)) := by
  unfold LiftData.weight
  simp only [pinConfig_pinHistory, TorusChain.pinField]
  apply smooth_sum
  intro z _
  exact smooth_mul (P.coeff_smooth z.1.1 (z.1.2, z.2)) (smooth_basisDeriv z hF)

theorem smooth_coeffDeriv (l : Fin (J+1)) :
    PinSmooth (fun r => P.coeffDeriv l (X.pinHistory r)) := by
  simp only [P.coeffDeriv_eq_flat, pinConfig_pinHistory]
  exact smooth_sum _ fun c _ => smooth_basisDeriv _ (P.coeff_smooth l c)

theorem score_smooth (l : Fin J) (hl : l.val < P.i.val) :
    PinSmooth (fun r => X.pinScore P.D S.g S.b S.β l P.i (X.pinHistory r) P.a) := by
  simp only [P.score_eq S l hl]
  exact smooth_sub (smooth_weight P (S.reverse_smooth l)) (smooth_coeffDeriv P l.castSucc)

theorem score_continuous (l : Fin J) (hl : l.val < P.i.val) :
    Continuous (fun q : X.LocHistory J n => X.pinScore P.D S.g S.b S.β l P.i q P.a) := by
  obtain ⟨F, hF, he⟩ := score_smooth P S l hl
  have hc : Continuous (fun q : X.LocHistory J n => ambientConfig (X.pinConfig q)) := by
    unfold ambientConfig TorusChain.pinConfig
    fun_prop
  have e : (fun q : X.LocHistory J n => X.pinScore P.D S.g S.b S.β l P.i q P.a) =
      fun q => F (ambientConfig (X.pinConfig q)) := funext fun q => (he (X.pinConfig q)).symm
  rw [e]
  exact hF.continuous.comp hc

theorem score_depends (l : Fin J) :
    DependsOn (fun q : X.LocHistory J n => X.pinScore P.D S.g S.b S.β l P.i q P.a)
      {k | l.val ≤ k.val} := by
  intro q q' he
  unfold TorusChain.pinScore TorusChain.liftHistoryError
  change X.liftError S.g S.b S.β l ((P.D l).kernel X l) (P.coeff (l.val+1) q)
    (q l.castSucc) (q l.succ) = X.liftError S.g S.b S.β l ((P.D l).kernel X l)
      (P.coeff (l.val+1) q') (q' l.castSucc) (q' l.succ)
  rw [he l.castSucc (by simp), he l.succ (by simp)]
  rw [P.coeff_depends (l.val+1) (fun j hj => he j (by
    change l.val ≤ j.val
    exact Nat.le_trans (by omega) hj))]

theorem score_moments (l : Fin J) (hl : l.val < P.i.val) :
    X.IsLocFuture l.val (fun q => X.pinScore P.D S.g S.b S.β l P.i q P.a) ∧
      MemLp (fun q => X.pinScore P.D S.g S.b S.β l P.i q P.a) 2
        (X.locHistoryLaw S.g S.b S.β J) := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : IsFiniteMeasure (X.locHistoryLaw (n := n) S.g S.b S.β J) := S.history_finite
  have hc := score_continuous P S l hl
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨⟨hc.measurable, score_depends P S l⟩,
    MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun q => hC q trivial)⟩

end SigmaModel.PinDescent
