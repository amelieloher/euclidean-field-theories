module

public import SigmaModel.Statements.Pin.History
public import SigmaModel.Proofs.Tools.History.RotationDerivative
public import SigmaModel.Proofs.Loc.Score.Chart

/-! Rotation calculus for the history in PinDescent, L4313–L4325. -/

public section

namespace SigmaModel

open Bg
open Classical

namespace PinDescent

theorem smooth_const {G : Type*} [Fintype G] {n : ℕ} (c : ℝ) :
    PinSmooth (fun _ : Config G n => c) :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

theorem smooth_mul {G : Type*} [Fintype G] {n : ℕ} {f g : Config G n → ℝ}
    (hf : PinSmooth f) (hg : PinSmooth g) : PinSmooth (fun q => f q * g q) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨H, hH, eH⟩ := hg
  exact ⟨fun p => F p * H p, hF.mul hH, fun q => by simp only [eF, eH]⟩

theorem smooth_sub {G : Type*} [Fintype G] {n : ℕ} {f g : Config G n → ℝ}
    (hf : PinSmooth f) (hg : PinSmooth g) : PinSmooth (fun q => f q - g q) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨H, hH, eH⟩ := hg
  exact ⟨fun p => F p - H p, hF.sub hH, fun q => by simp only [eF, eH]⟩

theorem smooth_sum {G I : Type*} [Fintype G] {n : ℕ} (s : Finset I)
    {f : I → Config G n → ℝ} (hf : ∀ a ∈ s, PinSmooth (f a)) :
    PinSmooth (fun q => ∑ a ∈ s, f a q) := by
  choose F hF he using hf
  refine ⟨fun p => ∑ a ∈ s.attach, F a.val a.property p,
    ContDiff.sum (fun a _ => hF a.val a.property), ?_⟩
  intro q
  simp_rw [he]
  exact Finset.sum_attach s (fun a => f a q)

theorem smooth_basisDeriv {G : Type*} [Fintype G] {n : ℕ}
    (a : LiftLabel G n) {f : Config G n → ℝ} (hf : PinSmooth f) :
    PinSmooth (liftBasisDeriv a f) := by
  obtain ⟨F, hF, he⟩ := hf
  refine ⟨rotDeriv a.1 (planeGenerator a.2) F, ?_, ?_⟩
  · exact (hF.fderiv_right (by simp)).clm_apply
      (siteGenerator a.1 (planeGenerator a.2)).contDiff
  · intro q
    rw [show f = fun p => F (ambientConfig p) from funext fun p => (he p).symm]
    exact (Tools.liftBasisDeriv_eq_rotDeriv a (hF.differentiable (by simp)) q).symm

theorem basisDeriv_add {G : Type*} [Fintype G] {n : ℕ}
    (a : LiftLabel G n) {f g : Config G n → ℝ} (hf : PinSmooth f) (hg : PinSmooth g)
    (q : Config G n) :
    liftBasisDeriv a (fun p => f p + g p) q =
      liftBasisDeriv a f q + liftBasisDeriv a g q := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨H, hH, eH⟩ := hg
  rw [show f = fun p => F (ambientConfig p) from funext fun p => (eF p).symm,
      show g = fun p => H (ambientConfig p) from funext fun p => (eH p).symm]
  simp only [Tools.liftBasisDeriv_eq_rotDeriv a
    ((hF.add hH).differentiable (by simp)),
    Tools.liftBasisDeriv_eq_rotDeriv a (hF.differentiable (by simp)),
    Tools.liftBasisDeriv_eq_rotDeriv a (hH.differentiable (by simp)), rotDeriv]
  change (fderiv ℝ (F + H) _ _) = _
  rw [fderiv_add (hF.differentiable (by simp) _) (hH.differentiable (by simp) _)]
  rfl

theorem basisDeriv_sum {G I : Type*} [Fintype G] {n : ℕ}
    (a : LiftLabel G n) (s : Finset I) {f : I → Config G n → ℝ}
    (hf : ∀ c ∈ s, PinSmooth (f c)) (q : Config G n) :
    liftBasisDeriv a (fun p => ∑ c ∈ s, f c p) q =
      ∑ c ∈ s, liftBasisDeriv a (f c) q := by
  choose F hF he using hf
  let H := fun p : G → Amb n => ∑ c ∈ s.attach, F c.val c.property p
  have hH : ContDiff ℝ (⊤ : ENat) H := ContDiff.sum (fun c _ => hF c.val c.property)
  have eh : (fun p => ∑ c ∈ s, f c p) = fun p => H (ambientConfig p) := by
    funext p
    simp only [H, he]
    exact (Finset.sum_attach s (fun c => f c p)).symm
  rw [eh, Tools.liftBasisDeriv_eq_rotDeriv a (hH.differentiable (by simp))]
  rw [← Finset.sum_attach]
  unfold rotDeriv H
  rw [show (fun p => ∑ c ∈ s.attach, F c.val c.property p) =
    ∑ c ∈ s.attach, F c.val c.property from by funext p; simp]
  rw [fderiv_sum (fun c _ => (hF c.val c.property).differentiable (by simp) _)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [show f c.val = fun p => F c.val c.property (ambientConfig p) from
      funext fun p => (he c.val c.property p).symm,
    Tools.liftBasisDeriv_eq_rotDeriv a ((hF c.val c.property).differentiable (by simp))]
  rfl

theorem basisDeriv_const {G : Type*} {n : ℕ} (a : LiftLabel G n)
    (c : ℝ) (q : Config G n) : liftBasisDeriv a (fun _ => c) q = 0 := by
  unfold liftBasisDeriv
  exact LocScore.wordDeriv_singleton _ _ _ _ (hasDerivAt_const _ _)

theorem basisDeriv_sub_const {G : Type*} {n : ℕ} (a : LiftLabel G n)
    (F : Config G n → ℝ) (c : ℝ) (q : Config G n) :
    liftBasisDeriv a (fun v => F v - c) q = liftBasisDeriv a F q := by
  unfold liftBasisDeriv locWordDeriv
  let f : (Fin 1 → ℝ) → ℝ := fun t => F (locSpinFlow [(a.1, Bg.planeGenerator a.2)] t q)
  change iteratedFDeriv ℝ 1 (fun t => f t - c) 0 _ = iteratedFDeriv ℝ 1 f 0 _
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, fderiv_sub_const]

section History

variable {X : TorusChain} {n J : ℕ}

theorem history_rotation (q : X.LocHistory J n) (l : Fin (J + 1))
    (a : LiftLabel (X.Grp l) n) (t : ℝ) :
    X.pinHistory (LocScore.siteCurve (⟨l, a.1⟩ : X.PinSite J)
      (planeGenerator a.2) (X.pinConfig q) t) =
      Function.update q l (LocScore.siteCurve a.1 (planeGenerator a.2) (q l) t) := by
  have hs : SpinSkew (planeGenerator a.2) := LocFreeMoment.spinGenerator_skew _ _
  funext k x
  apply Subtype.ext
  by_cases h : k = l
  · subst k
    rw [Function.update_self]
    unfold TorusChain.pinHistory
    rw [LocScore.siteCurve_apply _ hs, LocScore.siteCurve_apply _ hs]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, TorusChain.pinConfig]
  · rw [Function.update_of_ne h]
    unfold TorusChain.pinHistory
    rw [LocScore.siteCurve_apply _ hs, ite_eq_right]
    · rfl
    · intro e
      exact h (congrArg Sigma.fst e)

theorem history_basisDeriv (q : X.LocHistory J n) (l : Fin (J + 1))
    (a : LiftLabel (X.Grp l) n) (F : X.LocHistory J n → ℝ) :
    liftBasisDeriv (⟨l, a.1⟩, a.2)
      (fun r => F (X.pinHistory r)) (X.pinConfig q) =
      liftBasisDeriv a (fun r => F (Function.update q l r)) (q l) := by
  unfold liftBasisDeriv locWordDeriv
  congr 2
  funext t
  have ht : t = fun _ => t 0 := funext fun i => congrArg t (Fin.eq_zero i)
  change F (X.pinHistory (locSpinFlow [(⟨l, a.1⟩, planeGenerator a.2)] t
    (X.pinConfig q))) = F (Function.update q l
    (locSpinFlow [(a.1, planeGenerator a.2)] t (q l)))
  conv_lhs => rw [ht]
  conv_rhs => rw [ht]
  exact congrArg F (history_rotation q l a (t 0))

end History

end PinDescent
end SigmaModel

