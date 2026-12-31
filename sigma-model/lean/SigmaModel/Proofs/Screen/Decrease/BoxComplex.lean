module
public import SigmaModel.Proofs.Screen.Decrease.BoxBracket
public import SigmaModel.Proofs.Screen.Decrease.Geometry
public import SigmaModel.Proofs.Screen.Decrease.GraphScale

/-! The conditional real-to-complex identification of the fields in L6059–L6068. -/

public section
open MeasureTheory
open scoped ENat InnerProductSpace
namespace SigmaModel.ScreenDecrease
open FormCalc Bg ScreenWaveProof ScreenInterior

variable {n t w : ℕ}

/-- A continuous source on the lattice restricts to a square integrable array on the fibre. -/
theorem box_array_memLp {𝕜 : Type} [RCLike 𝕜] (hn : 0 < n) (β : ℝ)
    (X : Finset (Site t w)) (η : Config (Site t w) n) {p : ℕ}
    (W : Config (Site t w) n → Idx (Site t w) n p → 𝕜)
    (hW : ∀ I, Continuous fun q => W q I) :
    MemLp (fun q => arr (boxArr X W η q)) 2 (condLaw β X η) := by
  let := isProbabilityMeasure_condLaw hn β X η
  exact continuous_array_memLp _ (fun I => (hW _).comp (continuous_glue X η))

private theorem real_cls_continuous {ι : Type} [Fintype ι] {ν : Measure (Config ι n)}
    [IsFiniteMeasure ν] (c : ComplexForms ν) (p : ℕ)
    (W : Config ι n → Idx ι n p → ℝ) (hW : ∀ I, Continuous fun q => W q I) :
    c.real p (cls ν W) = cls ν (fun q I => (W q I : ℂ)) :=
  c.real_cls p W (continuous_array_memLp W hW)
    (continuous_array_memLp _ (fun I => Complex.continuous_ofReal.comp (hW I)))

/-- Continuous real lattice sources commute with complexification on each fibre. -/
theorem real_boxCls {p : ℕ} (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) (c : ComplexForms (condLaw β X η))
    (W : Config (Site t w) n → Idx (Site t w) n p → ℝ)
    (hW : ∀ I, Continuous fun q => W q I) :
    c.real p (boxCls β X W η) = boxCls β X (fun q I => (W q I : ℂ)) η := by
  let := isProbabilityMeasure_condLaw hn β X η
  exact real_cls_continuous c p (boxArr X W η)
    (fun I => (hW _).comp (continuous_glue X η))

/-- The bracket in the complex Hilbert space, at unit speed. -/
theorem complex_box_bracket (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β)
    (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n)
    (hA : A ∈ planes n) (hdiag : ∀ x, f x x = 1) (hsymm : ∀ x y, f x y = f y x)
    (P : Set (Site t w)) (η : Config (Site t w) n) (c : ComplexForms (condLaw β X η)) :
    let ν := condLaw β X η
    let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => planeGen A.1 A.2)
    let W := commOneSource β X f A P
    let O := commOneSource β X f A Pᶜ
    GraphAdjoint (extGraph ℂ ν (fun _ => 1) 1) (boxCls β X (commTwoSource X f A) η)
      ((((n : ℝ)-2 : ℝ) : ℂ) • c.real 1 (boxCls β X U η) +
        boxCls β X (fun q I => (W q I : ℂ)) η +
        boxCls β X (fun q I => (O q I : ℂ)) η) := by
  intro ν U W O
  let T := screenCommForm (fun x y : X => f x y) (planeGen A.1 A.2)
  have h := box_bracket hn β hβ X f A hA hdiag hsymm P η
  have h' := c.real_adjoint 1 (fun _ => 1) _ (cls ν T) h
  change GraphAdjoint (extGraph ℂ ν (fun _ => 1) 1) (c.real 2 (cls ν T))
    (c.real 1 (((n : ℝ)-2) • boxCls β X U η + boxCls β X W η + boxCls β X O η)) at h'
  have hn' : 0 < n := by omega
  let := isProbabilityMeasure_condLaw hn' β X η
  have hT : ∀ I : Idx X n 2, Continuous fun q => T q I :=
    commForm_continuous _ _ 
  have hTc : MemLp (fun q => arr (fun I => (T q I : ℂ))) 2 ν :=
    continuous_array_memLp _ (fun I => Complex.continuous_ofReal.comp (hT I))
  have hTeq : c.real 2 (cls ν T) = boxCls β X (commTwoSource X f A) η := by
    rw [c.real_cls 2 T (continuous_array_memLp _ hT) hTc, boxCls,
      commTwoSource_box X f A η]
  rw [hTeq, c.real_add, c.real_add, c.real_smul,
    real_boxCls hn' β X η c W (commOneSource_continuous _ _ _ _ _),
    real_boxCls hn' β X η c O (commOneSource_continuous _ _ _ _ _)] at h'
  exact h'

/-- A cutoff test vanishes on layers before distance floor h. -/
theorem cutoff_label_layer (X : Finset (Site t w)) {h : ℝ} (hh : 0 < h)
    {ν : Measure (Config X n)} (Y V : FormSp ℂ ν 1)
    (hV : IsLabelMul (fun l : Fin 1 → X => screenInteriorCutoff X h (l 0)) Y V) :
    IsLabelMul (fun l => if (⌊h⌋₊ : ℕ∞) ≤ boundaryLayer X h (l 0) then 1 else 0) V V := by
  filter_upwards [hV] with q hq I
  by_cases hi : (⌊h⌋₊ : ℕ∞) ≤ boundaryLayer X h (I 0).1
  · simp [labels, hi]
  · have hz := cutoff_zero_before_layer hh (I 0).1 hi
    have he : V.val q I = 0 := by simpa [labels, hz] using hq I
    simp [labels, hi, he]

/-- The discarded score is supported on the initial wave layer. -/
theorem discarded_label_layer (hn : 0 < n) (β h : ℝ) (X : Finset (Site t w))
    (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n) (P : Set (Site t w))
    (η : Config (Site t w) n)
    (hP : ∀ x : X, x.val ∉ P → boundaryLayer X h x = 0) :
    let O := boxCls β X (fun q I => (commOneSource β X f A Pᶜ q I : ℂ)) η
    IsLabelMul (fun l => if boundaryLayer X h (l 0) = 0 then 1 else 0) O O := by
  classical
  intro O
  let F : Config (Site t w) n → Idx (Site t w) n 1 → ℂ :=
    fun q I => (commOneSource β X f A Pᶜ q I : ℂ)
  let S : Set X := {x | boundaryLayer X h x = 0}
  have hF := box_array_memLp hn β X η F
    (fun I => Complex.continuous_ofReal.comp (commOneSource_continuous _ _ _ _ _ I))
  have hS (q : Config X n) (I : Idx X n 1) (hi : (I 0).1 ∉ S) :
      boxArr X F η q I = 0 := by
    have hp : (I 0).1.val ∈ P := by
      by_contra hh
      exact hi (hP _ hh)
    unfold F boxArr commOneSource
    simp [hp]
  have ho : O ∈ retained S := cls_supported _ hF S hS
  have hp := Submodule.starProjection_eq_self_iff.mpr ho
  filter_upwards [retained_label_mul S O] with q hq I
  by_cases hi : boundaryLayer X h (I 0).1 = 0
  · simp [labels, hi]
  · simpa [labels, S, hp, hi] using hq I

end SigmaModel.ScreenDecrease
