module

public import SigmaModel.Statements.Pin.History
public import SigmaModel.Proofs.Pin.Brackets.Derivatives
public import SigmaModel.Proofs.Cost.LiftOne.Algebra

/-! PinBracketRecurrence, L4357–L4361. -/

public section

open scoped Matrix
open Classical

namespace SigmaModel.PinBrackets

open Bg LocFreeMoment

noncomputable section

variable {n L J : ℕ} [NeZero L] (X : TorusChain)
variable (D : ℕ → LiftStepData n L)

private theorem pinProduct_self (q : X.LocHistory J n) (i : ℕ) :
    X.pinProduct D i i q = 1 := by
  ext a b
  rw [TorusChain.pinProduct, dite_eq_left rfl]
  rfl

private theorem history_step (q : X.LocHistory J n) (l : Fin J) :
    X.liftHistoryStep D q l = (D l).kernel X l (q l.castSucc) (q l.succ) := by
  simp [TorusChain.liftHistoryStep, l.isLt]

private theorem history_curve_same (r : Config (X.PinSite J) n)
    (l : Fin (J + 1)) (a : LiftLabel (X.Grp l) n) (t : ℝ) :
    X.pinHistory (basisCurve (⟨l, a.1⟩, a.2) r t) l =
      basisCurve a (X.pinHistory r l) t := by
  funext x
  by_cases hx : x = a.1
  · subst x
    apply Subtype.ext
    change (basisCurve (⟨l, a.1⟩, a.2) r t ⟨l, a.1⟩ : Amb n) =
      (basisCurve a (X.pinHistory r l) t a.1 : Amb n)
    calc
      _ = NormedSpace.exp (t • planeGenerator a.2) (r ⟨l, a.1⟩ : Amb n) :=
        basisCurve_apply (⟨l, a.1⟩, a.2) r t
      _ = _ := (basisCurve_apply a (X.pinHistory r l) t).symm
  · have h : (⟨l, x⟩ : X.PinSite J) ≠ ⟨l, a.1⟩ := by
      intro he
      exact hx (Sigma.mk.inj he).2.eq
    change basisCurve (⟨l, a.1⟩, a.2) r t ⟨l, x⟩ =
      basisCurve a (X.pinHistory r l) t x
    exact (basisCurve_of_ne (⟨l, a.1⟩, a.2) r t h).trans
      (basisCurve_of_ne a (X.pinHistory r l) t hx).symm

private theorem history_curve_other (r : Config (X.PinSite J) n)
    (a : LiftLabel (X.PinSite J) n) (l : Fin (J + 1)) (hl : l ≠ a.1.1) (t : ℝ) :
    X.pinHistory (basisCurve a r t) l = X.pinHistory r l := by
  funext x
  have h : (⟨l, x⟩ : X.PinSite J) ≠ a.1 := fun he => hl (congrArg Sigma.fst he)
  simpa only [basisCurve, TorusChain.pinHistory] using
    (rotateSite_of_ne (planeGenerator a.2) (spinGenerator_skew _ _) t r h)

private theorem step_curve_deriv (l : Fin J) (r : Config (X.PinSite J) n)
    (a : LiftLabel (X.PinSite J) n) (x : LiftLabel (X.Grp l) n)
    (y : LiftLabel (X.Grp (l + 1)) n)
    (hs : PinSmooth (fun r : Config (X.PinSite J) n =>
      X.liftHistoryStep D (X.pinHistory r) l x y)) :
    HasDerivAt (fun t => X.liftHistoryStep D (X.pinHistory (basisCurve a r t)) l x y)
      (liftBasisDeriv a (fun r => X.liftHistoryStep D (X.pinHistory r) l x y) r) 0 :=
  smooth_basisCurve a r hs

private abbrev StepSmooth (i : Fin (J + 1)) :=
  ∀ (j : Fin J), j.val < i.val → ∀ a b,
    PinSmooth (fun r : Config (X.PinSite J) n =>
      X.liftHistoryStep D (X.pinHistory r) j a b)

private def coeff (i : Fin (J + 1)) (A : LiftLabel (X.Grp i) n → ℝ)
    (l : Fin (J + 1)) (r : Config (X.PinSite J) n) : LiftLabel (X.Grp l) n → ℝ :=
  X.pinProduct D l i (X.pinHistory r) *ᵥ A

private theorem coeff_top (i : Fin (J + 1)) (A : LiftLabel (X.Grp i) n → ℝ)
    (r : Config (X.PinSite J) n) : coeff X D i A i r = A := by
  simp [coeff, pinProduct_self]

private theorem coeff_step (i : Fin (J + 1)) (A : LiftLabel (X.Grp i) n → ℝ)
    (l : Fin J) (hl : l.val < i.val) (r : Config (X.PinSite J) n)
    (a : LiftLabel (X.Grp l) n) :
    coeff X D i A l.castSucc r a =
      ∑ b, X.liftHistoryStep D (X.pinHistory r) l a b * coeff X D i A l.succ r b := by
  change (X.pinProduct D l i (X.pinHistory r) *ᵥ A) a =
    ∑ b : LiftLabel (X.Grp (l.val + 1)) n,
      X.liftHistoryStep D (X.pinHistory r) l a b *
        (X.pinProduct D (l.val + 1) i (X.pinHistory r) *ᵥ A) b
  rw [CostLiftOne.pinProduct_first D _ hl, ← Matrix.mulVec_mulVec]
  rfl

private theorem coeff_smooth (i : Fin (J + 1)) (hs : StepSmooth X D i)
    (A : LiftLabel (X.Grp i) n → ℝ) (l : Fin (J + 1)) (hl : l ≤ i)
    (a : LiftLabel (X.Grp l) n) : PinSmooth (fun r => coeff X D i A l r a) := by
  induction l using Fin.reverseInduction with
  | last =>
    have he : i = Fin.last J := le_antisymm (Fin.le_last _) hl
    subst i
    simp only [coeff_top]
    exact ⟨fun _ => A a, contDiff_const, fun _ => rfl⟩
  | cast j ih =>
    by_cases he : j.castSucc = i
    · subst i
      simp only [coeff_top]
      exact ⟨fun _ => A a, contDiff_const, fun _ => rfl⟩
    · have hj : j.val < i.val := lt_of_le_of_ne hl (fun h => he (Fin.ext h))
      have hj' : j.succ ≤ i := by exact hj
      choose F hF eF using hs j hj a
      choose G hG eG using fun b => ih hj' b
      refine ⟨fun r => ∑ b, F b r * G b r, ?_, ?_⟩
      · exact ContDiff.sum fun b _ => (hF b).mul (hG b)
      · intro r
        change (∑ b, F b (ambientConfig r) * G b (ambientConfig r)) =
          coeff X D i A j.castSucc r a
        rw [coeff_step X D i A j hj]
        exact Finset.sum_congr rfl fun b _ => by rw [eF, eG]

private theorem pair_deriv_left (l : Fin J) (r : Config (X.PinSite J) n)
    (a : LiftLabel (X.Grp l) n) (f : Config (X.Grp l) n → Config (X.Grp (l+1)) n → ℝ)
    (hs : PinSmooth (fun r : Config (X.PinSite J) n =>
      f (X.pinHistory r l.castSucc) (X.pinHistory r l.succ))) :
    liftBasisDeriv (⟨l.castSucc, a.1⟩, a.2)
        (fun r => f (X.pinHistory r l.castSucc) (X.pinHistory r l.succ)) r =
      liftBasisDeriv a (fun q => f q (X.pinHistory r l.succ))
        (X.pinHistory r l.castSucc) := by
  have hd := smooth_basisCurve (⟨l.castSucc, a.1⟩, a.2) r hs
  have he (t : ℝ) :
      f (X.pinHistory (basisCurve (⟨l.castSucc, a.1⟩, a.2) r t) l.castSucc)
        (X.pinHistory (basisCurve (⟨l.castSucc, a.1⟩, a.2) r t) l.succ) =
      f (basisCurve a (X.pinHistory r l.castSucc) t) (X.pinHistory r l.succ) := by
    rw [history_curve_same, history_curve_other]
    exact fun h => by have := congrArg Fin.val h; simp at this
  exact (basisDeriv_of_curve a _ _ (by simpa only [he] using hd)).symm

private theorem pair_deriv_right (l : Fin J) (r : Config (X.PinSite J) n)
    (a : LiftLabel (X.Grp (l + 1)) n)
    (f : Config (X.Grp l) n → Config (X.Grp (l+1)) n → ℝ)
    (hs : PinSmooth (fun r : Config (X.PinSite J) n =>
      f (X.pinHistory r l.castSucc) (X.pinHistory r l.succ))) :
    liftBasisDeriv (⟨l.succ, a.1⟩, a.2)
        (fun r => f (X.pinHistory r l.castSucc) (X.pinHistory r l.succ)) r =
      liftBasisDeriv a (f (X.pinHistory r l.castSucc)) (X.pinHistory r l.succ) := by
  have hd := smooth_basisCurve (⟨l.succ, a.1⟩, a.2) r hs
  have he (t : ℝ) :
      f (X.pinHistory (basisCurve (⟨l.succ, a.1⟩, a.2) r t) l.castSucc)
        (X.pinHistory (basisCurve (⟨l.succ, a.1⟩, a.2) r t) l.succ) =
      f (X.pinHistory r l.castSucc) (basisCurve a (X.pinHistory r l.succ) t) := by
    rw [history_curve_same, history_curve_other]
    exact fun h => by have := congrArg Fin.val h; simp at this
  exact (basisDeriv_of_curve a _ _ (by simpa only [he] using hd)).symm

private theorem pair_deriv_other (l : Fin J) (r : Config (X.PinSite J) n)
    (a : LiftLabel (X.PinSite J) n)
    (f : Config (X.Grp l) n → Config (X.Grp (l+1)) n → ℝ)
    (h₁ : l.castSucc ≠ a.1.1) (h₂ : l.succ ≠ a.1.1) :
    liftBasisDeriv a (fun r => f (X.pinHistory r l.castSucc) (X.pinHistory r l.succ)) r =
      0 := by
  apply basisDeriv_of_curve
  simpa only [history_curve_other _ _ _ _ h₁, history_curve_other _ _ _ _ h₂] using
    (hasDerivAt_const (0 : ℝ) (f (X.pinHistory r l.castSucc) (X.pinHistory r l.succ)))

private theorem coeff_deriv (i : Fin (J + 1)) (hs : StepSmooth X D i)
    (A : LiftLabel (X.Grp i) n → ℝ) (l : Fin J) (hl : l.val < i.val)
    (r : Config (X.PinSite J) n) (a : LiftLabel (X.Grp l) n)
    (c : LiftLabel (X.PinSite J) n) :
    liftBasisDeriv c (fun z => coeff X D i A l.castSucc z a) r =
      ∑ b, (liftBasisDeriv c (fun z => X.liftHistoryStep D (X.pinHistory z) l a b) r *
          coeff X D i A l.succ r b +
        X.liftHistoryStep D (X.pinHistory r) l a b *
          liftBasisDeriv c (fun z => coeff X D i A l.succ z b) r) := by
  apply basisDeriv_of_curve
  simp_rw [coeff_step X D i A l hl]
  have h (b : LiftLabel (X.Grp (l + 1)) n) :=
    (step_curve_deriv X D l r c a b (hs l hl a b)).mul
      (smooth_basisCurve c r (coeff_smooth X D i hs A l.succ hl b))
  have h' := HasDerivAt.sum (u := Finset.univ) (fun b _ => h b)
  convert h' using 1
  · funext t
    simp [Finset.sum_apply]
  · simp only [basisCurve_zero]

private def historyAlong (i : Fin (J + 1)) (A : LiftLabel (X.Grp i) n → ℝ)
    (r : Config (X.PinSite J) n) (f : Config (X.PinSite J) n → ℝ) : ℝ :=
  ∑ c, X.pinField D i A (X.pinHistory r) c * liftBasisDeriv c f r

private theorem historyAlong_pair (i : Fin (J + 1)) (A : LiftLabel (X.Grp i) n → ℝ)
    (l : Fin J) (hl : l.val < i.val) (r : Config (X.PinSite J) n)
    (f : Config (X.Grp l) n → Config (X.Grp (l+1)) n → ℝ)
    (hs : PinSmooth (fun r : Config (X.PinSite J) n =>
      f (X.pinHistory r l.castSucc) (X.pinHistory r l.succ))) :
    historyAlong X D i A r (fun r => f (X.pinHistory r l.castSucc) (X.pinHistory r l.succ)) =
      liftAlong ((D l).kernel X l) (coeff X D i A l.succ r) f
        (X.pinHistory r l.castSucc) (X.pinHistory r l.succ) := by
  let F (r : Config (X.PinSite J) n) := f (X.pinHistory r l.castSucc) (X.pinHistory r l.succ)
  let term (m : Fin (J+1)) := ∑ a : LiftLabel (X.Grp m) n,
    coeff X D i A m r a * liftBasisDeriv (⟨m, a.1⟩, a.2) F r
  have hsum : historyAlong X D i A r F = ∑ m, term m := by
    unfold historyAlong term
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hzero (m : Fin (J + 1)) (h₁ : m ≠ l.castSucc) (h₂ : m ≠ l.succ) :
      term m = 0 := by
    unfold term
    apply Finset.sum_eq_zero
    intro a _
    rw [pair_deriv_other X l r _ f h₁.symm h₂.symm, mul_zero]
  have hne : l.castSucc ≠ l.succ := by
    intro he
    have := congrArg Fin.val he
    simp at this
  have htwo : ∑ m, term m = term l.castSucc + term l.succ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l.succ)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    have hz : ∑ m ∈ (Finset.univ.erase l.succ).erase l.castSucc, term m = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      exact hzero m (Finset.mem_erase.mp hm).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    rw [hz, zero_add]
  change historyAlong X D i A r F = _
  rw [hsum, htwo]
  unfold term liftAlong F
  simp_rw [pair_deriv_left X l r _ f hs, pair_deriv_right X l r _ f hs]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have h := coeff_step X D i A l hl r a
  rw [h, history_step]
  rfl

private theorem step_mul_smooth (l : Fin J) (i : Fin (J + 1))
    (hl : l.val < i.val) (hs : StepSmooth X D i)
    (a : LiftLabel (X.Grp l) n) (C : LiftLabel (X.Grp (l+1)) n → ℝ) :
    PinSmooth (fun r : Config (X.PinSite J) n =>
      (X.liftHistoryStep D (X.pinHistory r) l *ᵥ C) a) := by
  choose F hF eF using hs l hl a
  refine ⟨fun r => ∑ b, F b r * C b, ContDiff.sum fun b _ =>
    (hF b).mul contDiff_const, ?_⟩
  intro r
  exact Finset.sum_congr rfl fun b _ => by rw [eF]

private theorem step_mul_deriv (l : Fin J) (i : Fin (J + 1))
    (hl : l.val < i.val) (hs : StepSmooth X D i)
    (a : LiftLabel (X.Grp l) n) (C : LiftLabel (X.Grp (l+1)) n → ℝ)
    (r : Config (X.PinSite J) n) (c : LiftLabel (X.PinSite J) n) :
    liftBasisDeriv c (fun z => (X.liftHistoryStep D (X.pinHistory z) l *ᵥ C) a) r =
      ∑ b, liftBasisDeriv c (fun z => X.liftHistoryStep D (X.pinHistory z) l a b) r *
        C b := by
  apply basisDeriv_of_curve
  have h (b : LiftLabel (X.Grp (l+1)) n) :=
    (step_curve_deriv X D l r c a b (hs l hl a b)).mul_const (C b)
  have h' := HasDerivAt.sum (u := Finset.univ) (fun b _ => h b)
  convert h' using 1
  funext t
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply]

private theorem historyAlong_coeff (i : Fin (J+1)) (hs : StepSmooth X D i)
    (A B : LiftLabel (X.Grp i) n → ℝ) (l : Fin J) (hl : l.val < i.val)
    (r : Config (X.PinSite J) n) (a : LiftLabel (X.Grp l) n) :
    historyAlong X D i A r (fun z => coeff X D i B l.castSucc z a) =
      (∑ b, X.liftHistoryStep D (X.pinHistory r) l a b *
        historyAlong X D i A r (fun z => coeff X D i B l.succ z b)) +
      liftAlong ((D l).kernel X l) (coeff X D i A l.succ r)
        (fun q V => ((D l).kernel X l q V *ᵥ coeff X D i B l.succ r) a)
        (X.pinHistory r l.castSucc) (X.pinHistory r l.succ) := by
  let C := coeff X D i B l.succ r
  have hf : (fun z : Config (X.PinSite J) n =>
      ((D l).kernel X l (X.pinHistory z l.castSucc) (X.pinHistory z l.succ) *ᵥ C) a) =
      fun z => (X.liftHistoryStep D (X.pinHistory z) l *ᵥ C) a := by
    funext z
    rw [history_step]
  have hp := historyAlong_pair X D i A l hl r
    (fun q V => ((D l).kernel X l q V *ᵥ C) a)
    (by simpa only [hf] using step_mul_smooth X D l i hl hs a C)
  rw [hf] at hp
  rw [← hp]
  unfold historyAlong
  simp_rw [coeff_deriv X D i hs B l hl r a]
  simp_rw [step_mul_deriv X D l i hl hs a C r]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

private def bracketCoeff (i : Fin (J+1)) (A B : LiftLabel (X.Grp i) n → ℝ)
    (l : Fin (J+1)) (r : Config (X.PinSite J) n) (a : LiftLabel (X.Grp l) n) : ℝ :=
  -pinComm (coeff X D i A l r) (coeff X D i B l r) a +
    historyAlong X D i A r (fun z => coeff X D i B l z a) -
    historyAlong X D i B r (fun z => coeff X D i A l z a)

private theorem bracket_top (i : Fin (J+1)) (A B : LiftLabel (X.Grp i) n → ℝ)
    (r : Config (X.PinSite J) n) : bracketCoeff X D i A B i r = -pinComm A B := by
  funext a
  have hc (c : LiftLabel (X.PinSite J) n) (v : ℝ) :
      liftBasisDeriv c (fun _ => v) r = 0 :=
    basisDeriv_of_curve c r _ (hasDerivAt_const 0 v)
  simp only [bracketCoeff, historyAlong, hc, coeff_top, mul_zero, Finset.sum_const_zero,
    add_zero, sub_zero, Pi.neg_apply]

private theorem bracket_step (i : Fin (J+1)) (hs : StepSmooth X D i)
    (A B : LiftLabel (X.Grp i) n → ℝ) (l : Fin J) (hl : l.val < i.val)
    (r : Config (X.PinSite J) n) :
    bracketCoeff X D i A B l.castSucc r =
      X.liftHistoryStep D (X.pinHistory r) l *ᵥ bracketCoeff X D i A B l.succ r +
        pinBracket ((D l).kernel X l) (coeff X D i A l.succ r)
          (coeff X D i B l.succ r) (X.pinHistory r l.castSucc) (X.pinHistory r l.succ) := by
  have hc (C : LiftLabel (X.Grp i) n → ℝ) :
      coeff X D i C l.castSucc r =
        (D l).kernel X l (X.pinHistory r l.castSucc) (X.pinHistory r l.succ) *ᵥ
          coeff X D i C l.succ r := by
    funext a
    rw [coeff_step X D i C l hl, history_step]
    rfl
  funext a
  simp only [bracketCoeff, pinBracket, Pi.add_apply, hc,
    historyAlong_coeff X D i hs A B l hl, historyAlong_coeff X D i hs B A l hl]
  simp only [Matrix.mulVec, dotProduct, history_step]
  simp only [bracketCoeff, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_add, mul_sub, mul_neg, Finset.sum_neg_distrib]
  ring

end

end SigmaModel.PinBrackets

namespace SigmaModel

open PinBrackets

theorem PinBracketRecurrence.proof : PinBracketRecurrence.Stmt := by
  intro n L J _ X D i hs A B
  dsimp only
  have he (l : Fin (J+1)) (q : X.LocHistory J n) (a : LiftLabel (X.Grp l) n) :
      -pinComm (X.pinProduct D l i q *ᵥ A) (X.pinProduct D l i q *ᵥ B) a +
        ∑ c, (X.pinField D i A q c *
            liftBasisDeriv c (fun z => X.pinField D i B (X.pinHistory z) (⟨l, a.1⟩, a.2))
              (X.pinConfig q) -
          X.pinField D i B q c *
            liftBasisDeriv c (fun z => X.pinField D i A (X.pinHistory z) (⟨l, a.1⟩, a.2))
              (X.pinConfig q)) =
      bracketCoeff X D i A B l (X.pinConfig q) a := by
    obtain ⟨x, τ⟩ := a
    have hround : X.pinHistory (X.pinConfig q) = q := rfl
    simp only [bracketCoeff, historyAlong, coeff, TorusChain.pinField,
      hround, Finset.sum_sub_distrib]
    ring
  constructor
  · intro q
    funext a
    have hround : X.pinHistory (X.pinConfig q) = q := rfl
    simp only [hround]
    rw [he i q a]
    exact congrFun (bracket_top X D i A B (X.pinConfig q)) a
  · intro l hl q
    have hround : X.pinHistory (X.pinConfig q) = q := rfl
    simp only [hround]
    have hF (k : Fin (J+1)) :
        (fun a : LiftLabel (X.Grp k) n =>
          -pinComm (X.pinProduct D k i q *ᵥ A) (X.pinProduct D k i q *ᵥ B) a +
          ∑ c, (X.pinField D i A q c *
              liftBasisDeriv c (fun z => X.pinField D i B (X.pinHistory z)
                (⟨k, a.1⟩, a.2)) (X.pinConfig q) -
            X.pinField D i B q c *
              liftBasisDeriv c (fun z => X.pinField D i A (X.pinHistory z)
                (⟨k, a.1⟩, a.2)) (X.pinConfig q))) =
        bracketCoeff X D i A B k (X.pinConfig q) := funext (he k q)
    rw [hF l.castSucc, hF l.succ]
    exact bracket_step X D i hs A B l hl (X.pinConfig q)

end SigmaModel

