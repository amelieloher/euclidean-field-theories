module

public import SigmaModel.Proofs.Lift.Growth.Fields
public import SigmaModel.Statements.Lift.One

/-! The supported ambient column calculus agrees with the lift error of L3859 and L4064. -/

public section

namespace SigmaModel.LiftGrowth

open Bg Classical
open scoped Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

omit [Fintype X] [Fintype Y] in
private theorem left_flow (a : LiftLabel X n) (t : Fin 1 → ℝ)
    (q : Config X n) (V : Config Y n) :
    locSpinFlow [leftLetter (Y := Y) a] t (Sum.elim q V) =
      Sum.elim (locSpinFlow [(a.1, planeGenerator a.2)] t q) V := by
  funext j
  cases j with
  | inl x =>
    by_cases hx : x = a.1
    · subst x
      simp [locSpinFlow, rotFlow, leftLetter, ambientConfig]
    · simp [locSpinFlow, rotFlow, leftLetter, ambientConfig, hx]
  | inr y =>
    simp [locSpinFlow, rotFlow, leftLetter, ambientConfig]

omit [Fintype X] [Fintype Y] in
private theorem right_flow (a : LiftLabel Y n) (t : Fin 1 → ℝ)
    (q : Config X n) (V : Config Y n) :
    locSpinFlow [rightLetter (X := X) a] t (Sum.elim q V) =
      Sum.elim q (locSpinFlow [(a.1, planeGenerator a.2)] t V) := by
  funext j
  cases j with
  | inl x => simp [locSpinFlow, rotFlow, rightLetter, ambientConfig]
  | inr y =>
    by_cases hy : y = a.1
    · subst y
      simp [locSpinFlow, rotFlow, rightLetter, ambientConfig]
    · simp [locSpinFlow, rotFlow, rightLetter, ambientConfig, hy]

theorem left_trace (a : LiftLabel X n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim q V)) = f q V)
    (q : Config X n) (V : Config Y n) :
    rotWord [leftLetter a] F (ambientConfig (Sum.elim q V)) =
      liftBasisDeriv a (fun q' => f q' V) q := by
  rw [← word_trace _ (left_unit a) _ hF]
  unfold liftBasisDeriv locWordDeriv
  have h : (fun t : Fin 1 → ℝ => F (ambientConfig
      (locSpinFlow [leftLetter (Y := Y) a] t (Sum.elim q V)))) =
      (fun t => f (locSpinFlow [(a.1, planeGenerator a.2)] t q) V) := by
    funext t
    rw [left_flow, he]
  simp only [List.length_cons, List.length_nil]
  rw [h]
  rfl

theorem right_trace (a : LiftLabel Y n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim q V)) = f q V)
    (q : Config X n) (V : Config Y n) :
    rotWord [rightLetter a] F (ambientConfig (Sum.elim q V)) =
      liftBasisDeriv a (f q) V := by
  rw [← word_trace _ (right_unit a) _ hF]
  unfold liftBasisDeriv locWordDeriv
  have h : (fun t : Fin 1 → ℝ => F (ambientConfig
      (locSpinFlow [rightLetter (X := X) a] t (Sum.elim q V)))) =
      (fun t => f q (locSpinFlow [(a.1, planeGenerator a.2)] t V)) := by
    funext t
    rw [right_flow, he]
  simp only [List.length_cons, List.length_nil]
  rw [h]
  rfl

namespace ColumnData

variable (M : ColumnData X Y n) {U : LiftKernel X Y n}
variable (hU : ∀ x a q V, M.coeff x a (ambientConfig (Sum.elim q V)) = U q V x a)

include hU in
theorem along_trace (a : LiftLabel Y n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim q V)) = f q V)
    (q : Config X n) (V : Config Y n) :
    M.along a F (ambientConfig (Sum.elim q V)) = liftAlong U (Pi.single a 1) f q V := by
  unfold along liftAlong
  simp only [hU, left_trace _ hF he, right_trace _ hF he, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [Finset.sum_eq_single a (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
    Pi.single_eq_same, one_mul]
  congr 1
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  rw [← hU, M.trace x a hx, zero_mul]

include hU in
theorem error_trace (a : LiftLabel Y n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim q V)) = f q V)
    (q : Config X n) (V : Config Y n) :
    M.error a F (ambientConfig (Sum.elim q V)) = liftJointDiv f U (Pi.single a 1) q V := by
  unfold error
  rw [M.along_trace hU a hF he]
  unfold liftJointDiv liftDiv liftAlong divergence
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, left_trace _ (M.smooth _ _) (hU _ _)]
  rw [Finset.sum_sub_distrib]
  have hs : (∑ x ∈ M.support a, liftBasisDeriv x (fun q' => U q' V x a) q) =
      ∑ x, liftBasisDeriv x (fun q' => U q' V x a) q := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hz : (fun q' => U q' V x a) = fun _ => 0 := by
      funext q'
      rw [← hU, M.trace x a hx]
    unfold liftBasisDeriv
    rw [hz]
    simp [locWordDeriv]
  rw [hs]
  ring

include hU in
theorem alongWord_trace (w : List (LiftLabel Y n)) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim q V)) = f q V)
    (q : Config X n) (V : Config Y n) :
    M.alongWord w F (ambientConfig (Sum.elim q V)) = liftAlongWord U w f q V := by
  induction w generalizing q V with
  | nil => exact he q V
  | cons a w ih =>
    rw [alongWord, liftAlongWord]
    exact M.along_trace hU a (M.alongWord_smooth w hF) ih q V

end ColumnData

/-- Coefficient and action rotation bounds control the successive derivatives of a defect. -/
theorem supported_error_bound (U : LiftKernel X Y n) (hU : LiftSmoothKernel U)
    (S : LiftLabel Y n → Finset (LiftLabel X n))
    (hS : ∀ x a, x ∉ S a → ∀ q V, U q V x a = 0)
    (r : ℕ) {P : ℝ} (hP : 0 ≤ P) (hcard : ∀ a, (S a).card ≤ P)
    (hjet : ∀ x a (z : LocWord (X ⊕ Y) n), z.length ≤ r + 1 → z.IsUnit →
      ∀ p : Config (X ⊕ Y) n,
        |locWordDeriv z (fun v => U (v ∘ Sum.inl) (v ∘ Sum.inr) x a) p| ≤ P)
    (F : Joint X Y n → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (f : Config X n → Config Y n → ℝ)
    (he : ∀ q V, F (ambientConfig (Sum.elim q V)) = f q V)
    (hact : ∀ z : LocWord (X ⊕ Y) n, 1 ≤ z.length → z.length ≤ r + 1 → z.IsUnit →
      ∀ p : Config (X ⊕ Y) n, |rotWord z F (ambientConfig p)| ≤ P)
    (a : LiftLabel Y n) (w : List (LiftLabel Y n)) (hw : w.length = r)
    (q : Config X n) (V : Config Y n) :
    let H := P * 2 ^ r * P + 1
    |liftAlongWord U w (liftJointDiv f U (Pi.single a 1)) q V| ≤
      H ^ r * (H * P + P * P) := by
  obtain ⟨G, hG, hGe⟩ := hU
  let M : ColumnData X Y n :=
    { coeff := fun x a v => G (v ∘ Sum.inl, v ∘ Sum.inr) x a
      support := S
      smooth := fun x a => (contDiff_pi.mp (contDiff_pi.mp hG x) a).comp
        ((contDiff_pi.mpr fun _ => by fun_prop).prodMk (contDiff_pi.mpr fun _ => by fun_prop))
      trace := by
        intro x a hx q
        change G (ambientConfig (q ∘ Sum.inl), ambientConfig (q ∘ Sum.inr)) x a = 0
        rw [hGe]
        exact hS x a hx _ _ }
  have hMU (x a q V) :
      M.coeff x a (ambientConfig (Sum.elim q V)) = U q V x a :=
    congrFun (congrFun (hGe q V) x) a
  have hM (x a) (z : LocWord (X ⊕ Y) n) (hz : z.length ≤ r + 1) (hunit : z.IsUnit)
      (p : Config (X ⊕ Y) n) :
      |rotWord z (M.coeff x a) (ambientConfig p)| ≤ P := by
    rw [← word_trace z hunit p (M.smooth x a)]
    have e : (fun p : Config (X ⊕ Y) n => M.coeff x a (ambientConfig p)) =
        fun p => U (p ∘ Sum.inl) (p ∘ Sum.inr) x a := by
      funext p
      exact congrFun (congrFun (hGe (p ∘ Sum.inl) (p ∘ Sum.inr)) x) a
    rw [e]
    exact hjet x a z hz hunit p
  have hErr (q V) :
      M.error a F (ambientConfig (Sum.elim q V)) = liftJointDiv f U (Pi.single a 1) q V :=
    M.error_trace hMU a hF he q V
  rw [← M.alongWord_trace hMU w (M.error_smooth a hF) hErr q V]
  have hbound := M.errorWord_bound r a hF hP hP hP hcard hM hact w hw.le
    [] (by simp [LocWord.IsUnit]) (by simpa using hw.le) (Sum.elim q V)
  simpa only [rotWord, hw] using hbound

end SigmaModel.LiftGrowth
