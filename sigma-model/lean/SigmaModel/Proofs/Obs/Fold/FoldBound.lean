module

public import SigmaModel.Statements.Obs.Grid
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Folding preserves exponential row and column bounds (L782, L1011). -/

public section

namespace SigmaModel

private theorem fibre_sum_bound {I J : Type*} (p : I → J) (f : J → ℝ) (b : I → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hb : Summable b)
    (hle : ∀ j, f j ≤ ∑' i : {i // p i = j}, b i) (M : ℝ) (hM : (∑' i, b i) ≤ M) :
    Summable f ∧ (∑' j, f j) ≤ M := by
  let e := Equiv.sigmaFiberEquiv p
  have he := e.summable_iff.mpr hb
  have hs := he.sigma.of_nonneg_of_le hf hle
  refine ⟨hs, (hs.tsum_le_tsum hle he.sigma).trans ?_⟩
  exact (he.tsum_sigma.symm.trans (e.tsum_eq b)).le.trans hM

private theorem norm_fold_bound {I : Type*} (f b : I → ℝ) (w : ℝ) (hw : 0 < w)
    (hb : Summable b) (hle : ∀ i, w * ‖f i‖ ≤ b i) :
    w * ‖∑' i, f i‖ ≤ ∑' i, b i := by
  have hs : Summable (fun i => ‖f i‖) :=
    (hb.mul_left w⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      rw [← div_eq_inv_mul, le_div_iff₀' hw]
      exact hle i
  calc
    _ ≤ w * ∑' i, ‖f i‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) hw.le
    _ = ∑' i, w * ‖f i‖ := tsum_mul_left.symm
    _ ≤ _ := (hs.mul_left w).tsum_le_tsum hle hb

private theorem fold_column_bound {Γ X Y X' Y' : Type*} [AddGroup Γ]
    [AddAction Γ X] [AddAction Γ Y] (liftX : X' → X) (projX : X → X') (projY : Y → Y')
    (A : X → Y → ℝ) (d : X → Y → ℝ) (d' : X' → Y' → ℝ) (a c : ℝ)
    (ha : 0 ≤ a) (hlift : ∀ x, projX (liftX x) = x)
    (hx : ∀ (γ : Γ) x, projX (γ +ᵥ x) = projX x)
    (hy : ∀ y₁ y₂, projY y₁ = projY y₂ → ∃ γ : Γ, γ +ᵥ y₁ = y₂)
    (hfree : ∀ (γ : Γ) (x : X), γ +ᵥ x = x → γ = 0)
    (hA : ∀ (γ : Γ) x y, A (γ +ᵥ x) (γ +ᵥ y) = A x y)
    (hD : ∀ x y, d' (projX x) (projY y) ≤ d x y)
    (y : Y) (hb : Summable (fun x => Real.exp (a * d x y) * ‖A x y‖))
    (hc : (∑' x, Real.exp (a * d x y) * ‖A x y‖) ≤ c) :
    Summable (fun x => Real.exp (a * d' x (projY y)) * ‖foldKernel liftX projY A x
      (projY y)‖) ∧
    (∑' x, Real.exp (a * d' x (projY y)) * ‖foldKernel liftX projY A x (projY y)‖) ≤ c := by
  classical
  let b (x : X) := Real.exp (a * d x y) * ‖A x y‖
  let f (x : X') := Real.exp (a * d' x (projY y)) * ‖foldKernel liftX projY A x (projY y)‖
  let γ (v : {v : Y // projY v = projY y}) : Γ := (hy y v v.property.symm).choose
  have hγ (v : {v : Y // projY v = projY y}) : γ v +ᵥ y = v :=
    (hy y v v.property.symm).choose_spec
  refine fibre_sum_bound projX f b (fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    hb (fun x => ?_) c hc
  let e (v : {v : Y // projY v = projY y}) : {u : X // projX u = x} :=
    ⟨-(γ v) +ᵥ liftX x, (hx _ _).trans (hlift x)⟩
  have he : Function.Injective e := by
    intro v w h
    have hval : -(γ v) +ᵥ liftX x = -(γ w) +ᵥ liftX x := congrArg Subtype.val h
    have hfix : (γ w + -(γ v)) +ᵥ liftX x = liftX x := by
      rw [← vadd_vadd, hval, vadd_neg_vadd]
    have heq : γ w = γ v := by
      simpa using (add_eq_zero_iff_eq_neg.mp (hfree _ _ hfix))
    exact Subtype.ext (by rw [← hγ v, ← hγ w, heq])
  have hsub := hb.subtype (fun u => projX u = x)
  refine (norm_fold_bound (fun v : {v : Y // projY v = projY y} => A (liftX x) v)
    (fun v => b (e v)) _ (Real.exp_pos _) (hsub.comp_injective he) (fun v => ?_)).trans ?_
  · have hentry : A (liftX x) v = A (e v) y := by
      simpa only [e, vadd_neg_vadd, hγ] using hA (γ v) (-(γ v) +ᵥ liftX x) y
    rw [hentry]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by simpa only [(e v).property] using hD (e v) y) ha
  · exact (hsub.comp_injective he).tsum_le_tsum_of_inj e he (fun u _ => by
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (fun _ => le_rfl) hsub

theorem FoldBound.proof : FoldBound.Stmt := by
  intro Γ X Y X' Y' _ _ _ liftX projX projY A d d' a r c ha hlift hx hy hsur hfree hA hD hb
  constructor
  · intro x
    let b (y : Y) := Real.exp (a * d (liftX x) y) * ‖A (liftX x) y‖
    refine fibre_sum_bound projY _ b (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (hb.1 (liftX x)).1 (fun y => ?_) r (hb.1 (liftX x)).2
    refine norm_fold_bound (fun v : {v : Y // projY v = y} => A (liftX x) v)
      (fun v => b v) _ (Real.exp_pos _) ((hb.1 (liftX x)).1.subtype _) (fun v => ?_)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by simpa only [hlift, v.property] using hD (liftX x) v) ha
  · intro y'
    obtain ⟨y, rfl⟩ := hsur y'
    exact fold_column_bound liftX projX projY A d d' a c ha hlift
      (fun γ x => ((hx _ _).mpr ⟨γ, rfl⟩).symm) (fun y₁ y₂ => (hy y₁ y₂).mp)
      hfree hA hD y (hb.2 y).1 (hb.2 y).2

end SigmaModel
