module
public import SigmaModel.Proofs.Screen.Decrease.Fibre
public import SigmaModel.Proofs.Screen.Decrease.Average
public import SigmaModel.Proofs.Screen.Decrease.Trace

/-! Pointwise form of the absorption in L6074–L6077. -/

public section
open MeasureTheory
open scoped NNReal InnerProductSpace ENat
namespace SigmaModel.ScreenDecrease
open FormCalc Bg ScreenInterior

theorem pointwise_pair_decay {n t w : ℕ} (hComplex : FormComplexify.Stmt)
    (hn : 3 ≤ n) (β r h v a : ℝ) (hβ : 0 < β) (hr : 1 ≤ r)
    (hh : 0 < h) (hv : 0 < v) (ha : 0 < a) (hs : r/h ≤ 1/a) (hl : v/h ≤ 1/a)
    (X : Finset (Site t w)) (hX : ∃ x, x ∉ X)
    (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n)
    (hA : A ∈ planes n) (hdiag : ∀ x, f x x = 1) (hsymm : ∀ x y, f x y = f y x)
    (P : Set (Site t w)) (hP : ∀ x : X, x.val ∉ P → boundaryLayer X h x = 0)
    (C M G : ℝ) (hC : 0 < C) (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hfilter : ∀ z : ℝ≥0, filterSymbol z^2 ≤ C*(1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z)
    (η : Config (Site t w) n) :
    let ν := condLaw β X η
    let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => planeGen A.1 A.2)
    let Y := (boxPair β h X U η).fst
    let W := fun q I => (commOneSource β X f A P q I : ℂ)
    let O := fun q I => (commOneSource β X f A Pᶜ q I : ℂ)
    let m := ‖boxPair β h X U η‖^2
    let u := ‖boxPair β r X U η‖^2
    let t := β/v^2 * screenBoxInverse β r X (commTwoSource X f A) η
    let w := screenBoxInverse β r X W η
    let Q := (4*r^2)^⌊h⌋₊/(Nat.factorial (2*⌊h⌋₊) : ℝ) * ‖boxCls β X O η‖
    ∀ (V : FormSp ℝ ν 1) (D : PairSp ℝ ν 0),
      IsLabelMul (fun l : Fin 1 → X => screenInteriorCutoff X h (l 0)) Y V →
      WithLp.toLp 2 (V,D) ∈ hodgeGraph ℝ ν (fun _ => h/√β) 0 →
      ‖V‖ ≤ ‖Y‖ → Q^2 ≤ G*M/a →
      m ≤ ⟪boxCls β X U η,Y-V⟫_ℝ + m/4 +
        (1+√C+2*C+2*G)*((‖V‖^2+‖D‖^2+u+t+M)/a+w) := by
  intro ν U Y W O m u t w Q V D hV hD hnorm hQ
  let := isProbabilityMeasure_condLaw (by omega : 0 < n) β X η
  obtain ⟨c⟩ := complexForms_exists hComplex ν
  have hpair := fibre_pair_bound hn β r h hβ hr hh X hX f A hA hdiag hsymm
    P hP C hC hfilter η c V D hV hD hnorm
  let p := ‖boxPair β h X U η‖
  let u' := ‖boxPair β r X U η‖
  let t' := √t
  let w' := √w
  have htn : 0 ≤ t := by dsimp [t,screenBoxInverse,screenInverseSq]; positivity
  have hwn : 0 ≤ w := by dsimp [w,screenBoxInverse,screenInverseSq]; positivity
  have ht' : t'^2=t := Real.sq_sqrt htn
  have hw' : w'^2=w := Real.sq_sqrt hwn
  have hscale : √β/h*√(screenBoxInverse β r X (commTwoSource X f A) η) =
      v/h*t' := by
    dsimp [t',t]
    rw [Real.sqrt_mul (by positivity : 0 ≤ β/v^2),
      Real.sqrt_div hβ.le, Real.sqrt_sq hv.le]
    field_simp
  have h₀ : m = ⟪boxCls β X U η,Y⟫_ℝ :=
    FormCalc.Response.minPair_norm (extGraph ℝ ν (fun _ => h/√β) 1) (boxCls β X U η)
  have hm : p^2 ≤ ⟪boxCls β X U η,Y-V⟫_ℝ +
      √C*(r/h)*u'*‖D‖ + √C*(v/h)*t'*‖D‖ + √C*w'*p + Q*p := by
    have hspl : m = ⟪boxCls β X U η,Y-V⟫_ℝ + ⟪boxCls β X U η,V⟫_ℝ := by
      rw [← inner_add_right, sub_add_cancel, ← h₀]
    change p^2 = _ at hspl
    have hpair' : |⟪boxCls β X U η,V⟫_ℝ| ≤
        √C*(r/h)*u'*‖D‖ + √C*(v/h)*t'*‖D‖ + √C*w'*p + Q*p := by
      refine hpair.trans_eq ?_
      dsimp only [u', w', Q, p, w]
      rw [show √C*(√β/h)*√(screenBoxInverse β r X (commTwoSource X f A) η)*‖D‖ =
          √C*(v/h)*t'*‖D‖ by linear_combination (√C*‖D‖)*hscale]
      ring
    rw [hspl]
    linarith [(le_abs_self ⟪boxCls β X U η,V⟫_ℝ).trans hpair']
  have h := pointwise_young ha hC.le hM hG (norm_nonneg D) (norm_nonneg _)
    (Real.sqrt_nonneg t) hs hl (le_add_of_nonneg_left (sq_nonneg ‖V‖)) hQ hm
  rwa [ht',hw'] at h

end SigmaModel.ScreenDecrease
