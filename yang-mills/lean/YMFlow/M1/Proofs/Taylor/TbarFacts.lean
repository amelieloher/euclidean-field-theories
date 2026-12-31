module

public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Torus
import YMFlow.Lib.Misc.Misc04

/-!
# `T̄` on torus fields (for Statement 6.5)

`TbarM` is additive in the field; it commutes with the translations by `bℤ⁴`; and
`(T̄^Λ A)_f = (T̄ per A)_{f'}` (the periodic kernel of `T̄` is that of the formula of Definition 6.2).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ}

variable {K : Construction N ε}

/-- `(T̄^Λ A)_f = (T̄ per A)_{f'}` for the lift `f'` of `f` in `{0,…,L-1}⁴`. -/
theorem TbarT_eq (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (a : Field (Torus (F.side m)) (Lie N)) (f : Link (Torus (F.side (m + 1)))) :
    F.TbarT m hm1 a f = Tbar K.b K.r K.R₀ K.ψ (periodic (F.side m) a) (liftLink f) := by
  have h1 : periodic (F.side m) a =
      fun g => ∑ e : Link (Torus (F.side m)),
        (periodic (F.side m) (Pi.single e (1 : ℝ)) g) • a e := by
    funext g
    simp [periodic, Pi.single_apply]
  rw [h1, ← TbarM_eq_Tbar, Lib.Misc.TbarM_sum]
  unfold Flow.TbarT TbT
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [TbarM_smul]
  rfl

end YMFlow.M1.Taylor
