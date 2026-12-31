module

public import SigmaModel.Proofs.Lift.OffsetNear.WeightedAdjoint
public import SigmaModel.Proofs.Tools.History.SmoothKernel
public import SigmaModel.Defs.Lift.Moments

/-! Ambient rotation arrays for the differentiated lift defects, L4096–L4104. -/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Elementwise

namespace SigmaModel.LiftOffsetNear

open Bg Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

noncomputable local instance : DecidableEq (Y ⊕ X) := Classical.decEq _

abbrev Joint (X Y : Type) (n : ℕ) := Y ⊕ X → Amb n

abbrev ArrayLabel (X Y : Type) (n : ℕ) := LiftLabel Y n ⊕ LiftLabel X n

def arraySite (j : ArrayLabel X Y n) : Y ⊕ X :=
  j.elim (fun a => .inl a.1) (fun a => .inr a.1)

noncomputable def arrayRot (j : ArrayLabel X Y n) : Amb n →L[ℝ] Amb n :=
  j.elim (fun a => planeGenerator a.2) (fun a => planeGenerator a.2)

omit [Fintype X] [Fintype Y] in
theorem arrayRot_skew (j : ArrayLabel X Y n) : SpinSkew (arrayRot j) := by
  cases j <;> exact LocFreeMoment.spinGenerator_skew _ _

/-- Smooth coefficient matrix on the joint ambient spin space. -/
structure AmbientLift (U : LiftKernel X Y n) where
  coeff : Joint X Y n → Matrix (LiftLabel X n) (LiftLabel Y n) ℝ
  smooth : ContDiff ℝ (⊤ : ENat) coeff
  trace : ∀ q V, coeff (ambientConfig (Sum.elim V q)) = U q V

theorem ambientLift_exists {U : LiftKernel X Y n} (hU : LiftSmoothKernel U) :
    Nonempty (AmbientLift U) := by
  obtain ⟨F, hF, he⟩ := hU
  let e (p : Joint X Y n) := (p ∘ Sum.inr, p ∘ Sum.inl)
  have he' : ContDiff ℝ (⊤ : ENat) e :=
    (contDiff_pi.mpr fun _ => by fun_prop).prodMk (contDiff_pi.mpr fun _ => by fun_prop)
  exact ⟨⟨F ∘ e, hF.comp he', he⟩⟩

namespace AmbientLift

variable {U : LiftKernel X Y n} (M : AmbientLift U)

noncomputable def column (a : LiftLabel Y n) (j : ArrayLabel X Y n) (v : Joint X Y n) : ℝ :=
  j.elim (fun b => (Pi.single a (1 : ℝ) : LiftLabel Y n → ℝ) b) (fun b => M.coeff v b a)

theorem column_smooth (a : LiftLabel Y n) (j : ArrayLabel X Y n) :
    ContDiff ℝ (⊤ : ENat) (M.column a j) := by
  cases j with
  | inl b => exact contDiff_const
  | inr b => exact contDiff_pi.mp (contDiff_pi.mp M.smooth b) a

noncomputable def along (a : LiftLabel Y n) :=
  arrayAlong arraySite arrayRot (M.column a)

noncomputable def div (a : LiftLabel Y n) :=
  arrayDiv arraySite arrayRot (M.column a)

theorem along_smooth (a : LiftLabel Y n) {f : Joint X Y n → ℝ}
    (hf : ContDiff ℝ (⊤ : ENat) f) : ContDiff ℝ (⊤ : ENat) (M.along a f) :=
  arrayAlong_smooth _ _ _ (M.column_smooth a) hf

theorem div_smooth (a : LiftLabel Y n) {f : Joint X Y n → ℝ}
    (hf : ContDiff ℝ (⊤ : ENat) f) : ContDiff ℝ (⊤ : ENat) (M.div a f) :=
  arrayDiv_smooth _ _ _ (M.column_smooth a) hf

end AmbientLift

omit [Fintype X] [Fintype Y] in
private theorem input_flow (a : LiftLabel X n) (t : Fin 1 → ℝ)
    (q : Config X n) (V : Config Y n) :
    locSpinFlow [(Sum.inr a.1, planeGenerator a.2)] t (Sum.elim V q) =
      Sum.elim V (locSpinFlow [(a.1, planeGenerator a.2)] t q) := by
  funext j
  cases j with
  | inl y => simp [locSpinFlow, rotFlow, ambientConfig]
  | inr x =>
    by_cases hx : x = a.1
    · subst x
      simp [locSpinFlow, rotFlow, ambientConfig]
    · simp [locSpinFlow, rotFlow, ambientConfig, hx]

omit [Fintype X] [Fintype Y] in
private theorem output_flow (a : LiftLabel Y n) (t : Fin 1 → ℝ)
    (q : Config X n) (V : Config Y n) :
    locSpinFlow [(Sum.inl a.1, planeGenerator a.2)] t (Sum.elim V q) =
      Sum.elim (locSpinFlow [(a.1, planeGenerator a.2)] t V) q := by
  funext j
  cases j with
  | inl y =>
    by_cases hy : y = a.1
    · subst y
      simp [locSpinFlow, rotFlow, ambientConfig]
    · simp [locSpinFlow, rotFlow, ambientConfig, hy]
  | inr x => simp [locSpinFlow, rotFlow, ambientConfig]

theorem input_trace (a : LiftLabel X n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim V q)) = f q V)
    (q : Config X n) (V : Config Y n) :
    rotDeriv (Sum.inr a.1) (planeGenerator a.2) F (ambientConfig (Sum.elim V q)) =
      liftBasisDeriv a (fun q' => f q' V) q := by
  have hh := Tools.liftBasisDeriv_eq_rotDeriv (Sum.inr a.1, a.2)
    (hF.differentiable (by simp)) (Sum.elim V q)
  change _ = rotDeriv (Sum.inr a.1) (planeGenerator a.2) F (ambientConfig (Sum.elim V q)) at hh
  rw [← hh]
  unfold liftBasisDeriv locWordDeriv
  have h : (fun t : Fin 1 → ℝ => F (ambientConfig
      (locSpinFlow [(Sum.inr a.1, planeGenerator a.2)] t (Sum.elim V q)))) =
      (fun t => f (locSpinFlow [(a.1, planeGenerator a.2)] t q) V) := by
    funext t
    rw [input_flow, he]
  simp only [List.length_cons, List.length_nil]
  rw [h]
  rfl

theorem output_trace (a : LiftLabel Y n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim V q)) = f q V)
    (q : Config X n) (V : Config Y n) :
    rotDeriv (Sum.inl a.1) (planeGenerator a.2) F (ambientConfig (Sum.elim V q)) =
      liftBasisDeriv a (f q) V := by
  have hh := Tools.liftBasisDeriv_eq_rotDeriv (Sum.inl a.1, a.2)
    (hF.differentiable (by simp)) (Sum.elim V q)
  change _ = rotDeriv (Sum.inl a.1) (planeGenerator a.2) F (ambientConfig (Sum.elim V q)) at hh
  rw [← hh]
  unfold liftBasisDeriv locWordDeriv
  have h : (fun t : Fin 1 → ℝ => F (ambientConfig
      (locSpinFlow [(Sum.inl a.1, planeGenerator a.2)] t (Sum.elim V q)))) =
      (fun t => f q (locSpinFlow [(a.1, planeGenerator a.2)] t V)) := by
    funext t
    rw [output_flow, he]
  simp only [List.length_cons, List.length_nil]
  rw [h]
  rfl

namespace AmbientLift

variable {U : LiftKernel X Y n} (M : AmbientLift U)

theorem along_trace (a : LiftLabel Y n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim V q)) = f q V)
    (q : Config X n) (V : Config Y n) :
    M.along a F (ambientConfig (Sum.elim V q)) = liftAlong U (Pi.single a 1) f q V := by
  unfold along arrayAlong liftAlong
  rw [Fintype.sum_sum_type]
  simp only [arraySite, arrayRot, column, Sum.elim_inl, Sum.elim_inr,
    M.trace, input_trace _ hF he, output_trace _ hF he,
    Matrix.mulVec_single_one, Matrix.col_apply]
  exact add_comm _ _

theorem div_trace (a : LiftLabel Y n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim V q)) = f q V)
    (q : Config X n) (V : Config Y n) :
    M.div a F (ambientConfig (Sum.elim V q)) = liftJointDiv f U (Pi.single a 1) q V := by
  unfold div arrayDiv liftJointDiv liftDiv
  rw [Fintype.sum_sum_type]
  simp only [arraySite, arrayRot, column, Sum.elim_inl, Sum.elim_inr, M.trace,
    input_trace _ hF he, output_trace _ hF he, Matrix.mulVec_single_one, Matrix.col_apply]
  have h (b : LiftLabel X n) :
      rotDeriv (Sum.inr b.1) (planeGenerator b.2) (fun v => M.coeff v b a)
        (ambientConfig (Sum.elim V q)) =
        liftBasisDeriv b (fun q' => U q' V b a) q :=
    input_trace b (contDiff_pi.mp (contDiff_pi.mp M.smooth b) a)
      (fun q V => congrFun (congrFun (M.trace q V) b) a) q V
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    rw [show M.column a (.inr b) = (fun v => M.coeff v b a) from rfl, h b]
  · apply Finset.sum_congr rfl
    intro b _
    rw [show M.column a (.inl b) = (fun _ => (Pi.single a 1 : LiftLabel Y n → ℝ) b) from rfl]
    simp [rotDeriv]

/-- A potential depending only on the output contributes a single output score to the
negative divergence of the lifted column. -/
theorem div_sub_output (a : LiftLabel Y n) (D : Joint X Y n → ℝ)
    (hD : ContDiff ℝ (⊤ : ENat) D) (G : (Y → Amb n) → ℝ)
    (hG : ContDiff ℝ (⊤ : ENat) G) (q : Config X n) (V : Config Y n) :
    let H := fun v : Joint X Y n => G (v ∘ Sum.inl)
    M.div a D (ambientConfig (Sum.elim V q)) =
      M.div a (fun v => D v - H v) (ambientConfig (Sum.elim V q)) +
        liftBasisDeriv a (fun V => G (ambientConfig V)) V := by
  intro H
  have hH : ContDiff ℝ (⊤ : ENat) H :=
    hG.comp (contDiff_pi.mpr fun _ => by fun_prop)
  let v := ambientConfig (Sum.elim V q)
  have hdiff (j : ArrayLabel X Y n) :
      rotDeriv (arraySite j) (arrayRot j) (fun v => D v - H v) v =
        rotDeriv (arraySite j) (arrayRot j) D v -
          rotDeriv (arraySite j) (arrayRot j) H v := by
    unfold rotDeriv
    change fderiv ℝ (D - H) v _ = _
    rw [fderiv_sub (hD.differentiable (by simp) v) (hH.differentiable (by simp) v)]
    rfl
  have hAlong : M.along a H v = liftBasisDeriv a (fun V => G (ambientConfig V)) V := by
    rw [M.along_trace a hH (f := fun _ V => G (ambientConfig V)) (fun _ _ => rfl)]
    unfold liftAlong
    have hz (b : LiftLabel X n) :
        liftBasisDeriv b (fun _ : Config X n => G (ambientConfig V)) q = 0 := by
      simp [liftBasisDeriv, locWordDeriv]
    simp_rw [hz, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single a (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  rw [← hAlong]
  unfold div arrayDiv along arrayAlong
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change M.column a j v * rotDeriv (arraySite j) (arrayRot j) D v -
    rotDeriv (arraySite j) (arrayRot j) (M.column a j) v = _
  rw [hdiff j]
  ring

theorem adjoint_square (a : LiftLabel Y n) (D f : Joint X Y n → ℝ)
    (hD : ContDiff ℝ (⊤ : ENat) D) (hf : ContDiff ℝ (⊤ : ENat) f) :
    let μ := (productUnif (Y ⊕ X) n).withDensity
      (fun q => ENNReal.ofReal (Real.exp (-D (ambientConfig q))))
    let g := M.along a f
    (∫ q, g (ambientConfig q) ^ 2 ∂μ) =
      ∫ q, f (ambientConfig q) *
        (g (ambientConfig q) * M.div a D (ambientConfig q) -
          M.along a g (ambientConfig q)) ∂μ :=
  array_adjoint_square arraySite arrayRot arrayRot_skew (M.column a) D f
    (M.column_smooth a) hD hf

@[expose] noncomputable def alongWord : List (LiftLabel Y n) → (Joint X Y n → ℝ) →
    Joint X Y n → ℝ
  | [], f => f
  | a :: w, f => M.along a (alongWord w f)

theorem alongWord_nil (f : Joint X Y n → ℝ) : M.alongWord [] f = f := rfl

theorem alongWord_cons (a : LiftLabel Y n) (w : List (LiftLabel Y n)) (f : Joint X Y n → ℝ) :
    M.alongWord (a :: w) f = M.along a (M.alongWord w f) := rfl

theorem alongWord_smooth (w : List (LiftLabel Y n)) {f : Joint X Y n → ℝ}
    (hf : ContDiff ℝ (⊤ : ENat) f) : ContDiff ℝ (⊤ : ENat) (M.alongWord w f) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact M.along_smooth a ih

theorem alongWord_trace (w : List (LiftLabel Y n)) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {f : Config X n → Config Y n → ℝ}
    (he : ∀ q V, F (ambientConfig (Sum.elim V q)) = f q V)
    (q : Config X n) (V : Config Y n) :
    M.alongWord w F (ambientConfig (Sum.elim V q)) = liftAlongWord U w f q V := by
  induction w generalizing q V with
  | nil => exact he q V
  | cons a w ih =>
    rw [alongWord_cons, liftAlongWord]
    exact M.along_trace a (M.alongWord_smooth w hF) ih q V

end AmbientLift

end SigmaModel.LiftOffsetNear
