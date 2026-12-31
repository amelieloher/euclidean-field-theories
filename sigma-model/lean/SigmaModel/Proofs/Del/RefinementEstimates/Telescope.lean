module

public import SigmaModel.Statements.Del.RefinementPieces
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# DelRefinementEstimates: summing the refinement increments
The geometric bounds of P2:L4461–4465 give both two-depth estimates and the unit-disk
slope bound.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open MeasureTheory

private theorem norm_add_sq_split {E : Type*} [NormedAddCommGroup E]
    (x y : E) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ‖x+y‖^2 ≤ ‖x‖^2/(1-r)+‖y‖^2/r := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  refine h.trans ?_
  have hr' : 0 < 1-r := by linarith
  have hsq := sq_nonneg (r*‖x‖-(1-r)*‖y‖)
  apply (le_of_mul_le_mul_right _ (mul_pos hr' hr))
  calc
    _ ≤ ‖x‖^2*r + ‖y‖^2*(1-r) := by nlinarith only [hsq]
    _ = _ := by field_simp

/-- Weighted bound for the squared norm of the sum of two measurable fields. -/
theorem integrate_split {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd₂ E] {B : Set E2} {v w : E2 → E} {r A A' : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hmv : Measurable v) (hmw : Measurable w)
    (hv : IntegrableOn (fun z => ‖v z‖^2) B)
    (hw : IntegrableOn (fun z => ‖w z‖^2) B)
    (hI : (∫ z in B, ‖v z‖^2) ≤ A) (hI' : (∫ z in B, ‖w z‖^2) ≤ A') :
    IntegrableOn (fun z => ‖v z+w z‖^2) B ∧
      (∫ z in B, ‖v z+w z‖^2) ≤ A/(1-r)+A'/r := by
  let f := fun z => ‖v z+w z‖^2
  let g := fun z => ‖v z‖^2/(1-r)+‖w z‖^2/r
  have hi₀ := hv.div_const (1-r)
  have hi₁ := hw.div_const r
  have hi : IntegrableOn g B := hi₀.add hi₁
  have hfg : ∀ᵐ z ∂volume.restrict B, f z ≤ g z :=
    Filter.Eventually.of_forall fun z => norm_add_sq_split (v z) (w z) hr hr₁
  have hif : IntegrableOn f B := hi.mono'
    ((hmv.add hmw).norm.pow_const 2).aestronglyMeasurable
    (hfg.mono fun z h => by rw [Real.norm_of_nonneg (show 0 ≤ f z from sq_nonneg _)]; exact h)
  refine ⟨hif, (integral_mono_ae hif hi hfg).trans ?_⟩
  change (∫ z in B, (fun z => ‖v z‖^2/(1-r)) z+(fun z => ‖w z‖^2/r) z) ≤ _
  rw [integral_add hi₀ hi₁, integral_div, integral_div]
  exact add_le_add (div_le_div_of_nonneg_right hI (by linarith))
    (div_le_div_of_nonneg_right hI' hr.le)

/-- Sum the squared counting-to-continuum errors with geometric weights on a fixed disk. -/
theorem telescope_integral {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E] (v : ℕ → E2 → E) (B : Set E2) {r C : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hC : 0 ≤ C)
    (hm : ∀ j, Measurable (v j)) {j k : ℕ} (hjk : j ≤ k)
    (h : ∀ l, j ≤ l → l < k →
      IntegrableOn (fun z => ‖v (l+1) z-v l z‖^2) B ∧
      (∫ z in B, ‖v (l+1) z-v l z‖^2) ≤ C*(r^2)^l) :
    IntegrableOn (fun z => ‖v k z-v j z‖^2) B ∧
      (∫ z in B, ‖v k z-v j z‖^2) ≤ C/(1-r)^2*(r^2)^j := by
  have hr' : 0 < 1-r := by linarith
  let A := C/(1-r)^2
  have hA : 0 ≤ A := by positivity
  suffices ∀ n l, l ≤ k → k-l = n → j ≤ l →
      IntegrableOn (fun z => ‖v k z-v l z‖^2) B ∧
      (∫ z in B, ‖v k z-v l z‖^2) ≤ A*(r^2)^l by
    exact this (k-j) j hjk rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro l hl hk _
    obtain rfl : l = k := by omega
    simp [mul_nonneg hA (show 0 ≤ (r^2)^l by positivity)]
  | succ n ih =>
    intro l hl hn hjl
    have hl' : l < k := by omega
    obtain ⟨hvi, hvb⟩ := h l hjl hl'
    obtain ⟨hwi, hwb⟩ := ih (l+1) (by omega) (by omega) (by omega)
    have he := integrate_split hr hr₁ ((hm (l+1)).sub (hm l)) ((hm k).sub (hm (l+1)))
      hvi hwi hvb hwb
    have hfun : (fun z => (v (l+1) z-v l z)+(v k z-v (l+1) z)) =
        fun z => v k z-v l z := by funext z; abel
    change IntegrableOn (fun z => ‖((fun z => (v (l+1) z-v l z)+(v k z-v (l+1) z)) z)‖^2) B ∧
      (∫ z in B, ‖((fun z => (v (l+1) z-v l z)+(v k z-v (l+1) z)) z)‖^2) ≤ _ at he
    rw [hfun] at he
    refine ⟨he.1, he.2.trans_eq ?_⟩
    rw [pow_succ]
    dsimp [A]
    field_simp
    ring

/-- Sum the uniform value increments of successive interpolants. -/
theorem telescope_values {E : Type*} [NormedAddCommGroup E] (v : ℕ → E)
    {q C : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hC : 0 ≤ C) {j k : ℕ}
    (hjk : j ≤ k) (h : ∀ l, j ≤ l → l < k → ‖v (l+1)-v l‖ ≤ C*q^l) :
    ‖v k-v j‖ ≤ C/(1-q)*q^j := by
  have hq' : 0 < 1-q := by linarith
  suffices ∀ n l, l ≤ k → k-l = n → j ≤ l → ‖v k-v l‖ ≤ C/(1-q)*q^l by
    exact this (k-j) j hjk rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro l hl hn _
    obtain rfl : l = k := by omega
    simpa using (show 0 ≤ C/(1-q)*q^l by positivity)
  | succ n ih =>
    intro l hl hn hjl
    have h₁ := h l hjl (by omega)
    have h₂ := ih (l+1) (by omega) (by omega) (by omega)
    have h₃ := dist_triangle (v k) (v (l+1)) (v l)
    simp only [dist_eq_norm] at h₃
    refine (h₃.trans (add_le_add h₂ h₁)).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring

end SigmaModel.DelRefinementEstimates
