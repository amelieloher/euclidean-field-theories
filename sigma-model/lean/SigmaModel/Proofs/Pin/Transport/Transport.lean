module

public import SigmaModel.Statements.Pin.Growth

/-! PinTransport, L4601–L4618: the one-step recursion in absolute level indices. -/

public section

namespace SigmaModel

private theorem dep_value_heq {P : ℕ → Type} (f : (d : ℕ) → P d)
    {a b : ℕ} (h : a = b) : HEq (f a) (f b) := by
  subst b
  rfl

theorem PinRun.atLevel_top {n L J : ℕ} [NeZero L] (X : TorusChain)
    (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (q : X.LocHistory J n) :
    R.atLevel X k A k q = (A q, 0) := by
  simp only [PinRun.atLevel, TorusChain.pinAt, dite_eq_left (Nat.le_refl _)]
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  have h : k.val - k.val = 0 := Nat.sub_self _
  exact (dep_value_heq _ h).trans (by rfl)

theorem PinRun.atLevel_step {n L J : ℕ} [NeZero L] (X : TorusChain)
    (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (i : Fin J) (hi : i.val < k.val) (q : X.LocHistory J n) :
    R.atLevel X k A i q =
      (R.lift i).pinStep R.order R.transport X i
        (X.pinConditionalAction R.grid R.strength R.beta i (q i.succ))
        (q i.castSucc) (q i.succ) (R.atLevel X k A (i.val + 1) q) := by
  have he : k.val - i.val = (k.val - (i.val + 1)) + 1 := by omega
  have hd : k.val - (i.val + 1) < k.val := by omega
  simp only [PinRun.atLevel, TorusChain.pinAt, dite_eq_left (show i.val ≤ k.val by omega),
    dite_eq_left (show i.val + 1 ≤ k.val by omega)]
  apply eq_of_heq
  refine (cast_heq _ _).trans ((dep_value_heq _ he).trans ?_)
  simp only [TorusChain.pinRecursion, dite_eq_left hd]
  have hf : (⟨k.val - ((k.val - (i.val + 1)) + 1), by omega⟩ : Fin J) = i :=
    Fin.ext (by dsimp; omega)
  let d := k.val - (i.val + 1)
  let step (j : Fin J) (h : k.val - d = j.val + 1) :=
    (R.lift j).pinStep R.order R.transport X j
      (X.pinConditionalAction R.grid R.strength R.beta j (q j.succ))
      (q j.castSucc) (q j.succ)
      (cast (congrArg (fun l => PinPair (X.Grp l) n) h)
        (X.pinRecursion R.lift R.order R.transport R.grid R.strength R.beta k (A q) q d))
  have hstep (j : Fin J) (hj : j = i) (h : k.val - d = j.val + 1) :
      HEq (step j h) (step i (by dsimp [d]; omega)) := by
    subst j
    rfl
  exact hstep _ hf (by rw [hf]; dsimp [d]; omega)

theorem PinTransport.proof : PinTransport.Stmt := by
  intro n L J inst X R k A
  refine ⟨fun q => PinRun.atLevel_top X R k A q, ?_⟩
  intro i hi q
  dsimp only
  constructor
  · rw [PinRun.atLevel_step X R k A i hi q]
    rfl
  · funext α
    simp only [PinRun.stepError, TorusChain.pinStepError, Pi.add_apply]
    ring

end SigmaModel
