module

public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08

/-!
# YMFlow.Lib.Torus.Torus05

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Scaling.Trans`
- `YMFlow.M3.Proofs.Scaling.DMat`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem commute_ex {M A : LieEnd N} (h : Commute M A) (r : ℝ) : Commute M (YMFlow.Lib.SUChart.ex A r) :=
  (h.smul_right r).exp_right

theorem magPhase_eq (X : Lie N) (t r : ℝ) : magPhase X t r = YMFlow.Lib.SUChart.ex (adMat X) (r * t) := by
  simp only [magPhase, YMFlow.Lib.SUChart.ex, mul_comm]

theorem smM_magPhase (X : Lie N) (r : ℝ) : YMFlow.Lib.Taylor.SmM (fun t => magPhase X t r) := by
  simp only [magPhase_eq]
  exact YMFlow.Lib.Taylor.smM_ex _ _

theorem commute_Upsilon {M : LieEnd N} {X : Lie N} (h : Commute M (adMat X)) (t : ℝ) (x y : Dir → ℝ) :
    Commute M (Upsilon X t x y) := by
  rw [YMFlow.Lib.SUChart.Upsilon_eq]
  exact commute_ex h _

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}
variable {S S' : Type}

/-- The shifts move the positions by `u`. -/
def ShiftPos (dS : SiteData S) : Prop := ∀ (u : Pt ℤ) (s : S), dS.pos (dS.shift u s) = dS.pos s + ptR u

theorem tcM_eval_le (F : TKer N S S') (s : S) (s' : S') {k : ℕ} (hk : k ≤ 2) :
    YMFlow.Lib.Taylor.tcM_Scaling k (fun t => F.eval t s s') = F ⟨k, by omega⟩ s s' :=
  YMFlow.Lib.Taylor.tcM_eval_Scaling F s s' ⟨k, by omega⟩

theorem commute_eval {X : Lie N} {F : TKer N S S'} (hC : F.CommColourX X) (t : ℝ) (s : S) (s' : S') :
    Commute (F.eval t s s') (adMat X) := by
  simp only [TKer.eval]
  refine Commute.sum_left _ _ _ fun n _ => ?_
  exact ((commute_iff_eq _ _).mpr (hC n s s').symm).smul_left _

/-- **Coefficients in transport frames are invariant under the shifts.** -/
theorem tcM_frame_shift {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} (hp : ShiftPos dS)
    (hp' : ShiftPos dS') {F : TKer N S S'} (hM : F.CommMagnetic X dS dS') (hC : F.CommColourX X)
    (u : Pt ℤ) (s : S) (s' : S') {j : ℕ} (hj : j ≤ 2) :
    YMFlow.Lib.Taylor.tcM_Scaling j (fun t => F.frame X dS dS' t (dS.shift u s) (dS'.shift u s')) =
      YMFlow.Lib.Taylor.tcM_Scaling j (fun t => F.frame X dS dS' t s s') := by
  set x := dS.pos s
  set y := dS'.pos s'
  set A := adMat X
  have hB : ∀ t, F.frame X dS dS' t (dS.shift u s) (dS'.shift u s') =
      Upsilon X t y x * (magPhase X t ((u 0 : ℝ) * x 1) * F.eval t (dS.shift u s) (dS'.shift u s') *
        magPhase X t (-((u 0 : ℝ) * y 1))) := by
    intro t
    have hc := commute_eval hC t (dS.shift u s) (dS'.shift u s')
    simp only [TKer.frame, hp u s, hp' u s']
    rw [magPhase_eq, magPhase_eq, YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq,
      mul_assoc (YMFlow.Lib.SUChart.ex _ _) (F.eval _ _ _) _, (commute_ex hc _).eq, ← mul_assoc (YMFlow.Lib.SUChart.ex _ _) (YMFlow.Lib.SUChart.ex _ _), ← YMFlow.Lib.SUChart.ex_add,
      ← mul_assoc, ← YMFlow.Lib.SUChart.ex_add]
    congr 2
    simp only [YMFlow.Lib.Misc.kU, Pi.add_apply, ptR]
    ring
  simp only [hB]
  refine YMFlow.Lib.Taylor.tcM_mul_congr_right (YMFlow.Lib.Taylor.smM_Upsilon X _ _)
    (((smM_magPhase X _).mul (YMFlow.Lib.Taylor.smM_eval _ _ _)).mul (smM_magPhase X _)) (YMFlow.Lib.Taylor.smM_eval _ _ _) hj fun k hk => ?_
  rw [tcM_eval_le F s s' (hk.trans hj)]
  funext α β
  exact hM u trivial ⟨k, by omega⟩ s s' α β

theorem commColourX_ofFrame {X : Lie N} (dS : SiteData S) (dS' : SiteData S') {Fr : ℝ → S → S' → LieEnd N}
    (hSm : ∀ s s', YMFlow.Lib.Taylor.SmM (fun t => Fr t s s')) (hc : ∀ t s s', Commute (Fr t s s') (adMat X)) :
    (TKer.ofFrame X dS dS' Fr).CommColourX X := by
  intro n s s'
  have hn : (n : ℕ) ≤ 2 := by omega
  have hU : YMFlow.Lib.Taylor.SmM (fun t => Upsilon X t (dS.pos s) (dS'.pos s') * Fr t s s') :=
    (YMFlow.Lib.Taylor.smM_Upsilon X _ _).mul (hSm s s')
  rw [YMFlow.Lib.Taylor.ofFrame_apply, ← YMFlow.Lib.Taylor.tcM_const_mul _ hU hn, ← YMFlow.Lib.Taylor.tcM_mul_const hU _ hn]
  congr 1
  funext t
  have h1 : Commute (Upsilon X t (dS.pos s) (dS'.pos s') * Fr t s s') (adMat X) :=
    ((commute_Upsilon (Commute.refl (adMat X)) t _ _).symm).mul_left (hc t s s')
  exact h1.symm.eq

theorem commMagnetic_ofFrame {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} (hp : ShiftPos dS)
    (hp' : ShiftPos dS') {Fr : ℝ → S → S' → LieEnd N} (hSm : ∀ s s', YMFlow.Lib.Taylor.SmM (fun t => Fr t s s'))
    (hc : ∀ t s s', Commute (Fr t s s') (adMat X))
    (hinv : ∀ t u s s', Fr t (dS.shift u s) (dS'.shift u s') = Fr t s s') :
    (TKer.ofFrame X dS dS' Fr).CommMagnetic X dS dS' := by
  intro u _ n s s' α β
  have hn : (n : ℕ) ≤ 2 := by omega
  set x := dS.pos s
  set y := dS'.pos s'
  have hP : ∀ t, Upsilon X t (dS.pos (dS.shift u s)) (dS'.pos (dS'.shift u s')) * Fr t (dS.shift u s)
      (dS'.shift u s') = Upsilon X t (x + ptR u) (y + ptR u) * Fr t s s' := by
    intro t
    rw [hp, hp', hinv]
  have hSm2 : YMFlow.Lib.Taylor.SmM (fun t => Upsilon X t (x + ptR u) (y + ptR u) * Fr t s s') :=
    (YMFlow.Lib.Taylor.smM_Upsilon X _ _).mul (hSm s s')
  have h1 : YMFlow.Lib.Taylor.tcM_Scaling n (fun t => magPhase X t ((u 0 : ℝ) * x 1) *
      (TKer.ofFrame X dS dS' Fr).eval t (dS.shift u s) (dS'.shift u s') *
      magPhase X t (-((u 0 : ℝ) * y 1))) =
      YMFlow.Lib.Taylor.tcM_Scaling n (fun t => magPhase X t ((u 0 : ℝ) * x 1) * (Upsilon X t (x + ptR u) (y + ptR u) * Fr t s s') *
        magPhase X t (-((u 0 : ℝ) * y 1))) := by
    refine YMFlow.Lib.Taylor.tcM_mul_congr_left ((smM_magPhase X _).mul (YMFlow.Lib.Taylor.smM_eval _ _ _))
      ((smM_magPhase X _).mul hSm2) (smM_magPhase X _) hn fun k hk => ?_
    refine YMFlow.Lib.Taylor.tcM_mul_congr_right (smM_magPhase X _) (YMFlow.Lib.Taylor.smM_eval _ _ _) hSm2 (hk.trans hn) fun k' hk' => ?_
    rw [tcM_eval_le (TKer.ofFrame X dS dS' Fr) _ _ ((hk'.trans hk).trans hn), YMFlow.Lib.Taylor.ofFrame_apply]
    simp only [hP]
  have h2 : ∀ t, magPhase X t ((u 0 : ℝ) * x 1) * (Upsilon X t (x + ptR u) (y + ptR u) * Fr t s s') *
      magPhase X t (-((u 0 : ℝ) * y 1)) = Upsilon X t x y * Fr t s s' := by
    intro t
    have hct := hc t s s'
    rw [magPhase_eq, magPhase_eq, YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq]
    have e2 := (commute_ex hct (-((u 0 : ℝ) * y 1) * t)).eq
    simp only [mul_assoc, e2]
    rw [← mul_assoc (YMFlow.Lib.SUChart.ex _ (YMFlow.Lib.Misc.kU _ _ * t)), ← YMFlow.Lib.SUChart.ex_add, ← mul_assoc, ← YMFlow.Lib.SUChart.ex_add]
    congr 2
    simp only [YMFlow.Lib.Misc.kU, Pi.add_apply, ptR]
    ring
  simp only [h2] at h1
  have := congrFun (congrFun h1 α) β
  simp only [YMFlow.Lib.Taylor.tcM_Scaling] at this
  rw [this]
  rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Matrix
open YMFlow
variable {N : ℕ}

theorem shiftPos_pt : ShiftPos (ptSites) := by
  intro u y
  change ptR (y + u) = ptR y + ptR u
  funext i
  simp [ptR]

theorem shiftPos_link : ShiftPos (linkSites) := by
  intro u e
  change midpt (e.1 + u, e.2) = midpt e + ptR u
  funext i
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, Int.cast_add]
  ring

end YMFlow.Lib.Torus
