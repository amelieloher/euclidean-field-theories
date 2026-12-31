module

public import Phi44Eps.Statements.Foundations.FndA.GeneralSpin
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The four functions theorem on finite products of real lines

The target is `productFourFunctions`, used for the inequality FKG (`paper/phi44eps.tex`, line 917). The functions have values in `[0,∞]`, and the `σ`-finite single-spin
measures may differ from site to site. On one line the inequality for two points is integrated by symmetry; Tonelli's theorem and induction give finite products.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

private theorem fourFun_cross_le {A B P Q : ℝ≥0∞} (hA : A ≤ P) (hB : B ≤ P) (h : A * B ≤ P * Q) : A + B ≤ P + Q := by
  rcases eq_or_ne P ⊤ with rfl | hP
  · simp only [top_add, le_top]
  rcases eq_or_ne Q ⊤ with rfl | hQ
  · simp only [add_top, le_top]
  lift P to NNReal using hP
  lift Q to NNReal using hQ
  lift A to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top hA
  lift B to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top hB
  norm_cast at hA hB h ⊢
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [nonpos_iff_eq_zero.mp hA, nonpos_iff_eq_zero.mp hB, add_zero]
    exact zero_le
  rw [← NNReal.coe_le_coe] at hA hB h ⊢
  push_cast at hA hB h ⊢
  have hr : (0 : ℝ) < P := lt_of_le_of_ne P.coe_nonneg (fun e => hP0 (NNReal.coe_eq_zero.mp e.symm))
  refine le_of_mul_le_mul_right ?_ hr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB), h]

private theorem fourFun_line (μ : Measure ℝ) [SigmaFinite μ] {a b c d : ℝ → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (h : ∀ x y, a x * b y ≤ c (min x y) * d (max x y)) :
    (∫⁻ x, a x ∂μ) * ∫⁻ x, b x ∂μ ≤ (∫⁻ x, c x ∂μ) * ∫⁻ x, d x ∂μ := by
  have twoPoint : ∀ x y : ℝ, x ≤ y → a x * b y + a y * b x ≤ c x * d y + c y * d x := by
    intro x y hxy
    apply fourFun_cross_le
    · simpa only [min_eq_left hxy, max_eq_right hxy] using h x y
    · simpa only [min_eq_right hxy, max_eq_left hxy] using h y x
    · have hxx : a x * b x ≤ c x * d x := by simpa only [min_self, max_self] using h x x
      have hyy : a y * b y ≤ c y * d y := by simpa only [min_self, max_self] using h y y
      calc
        (a x * b y) * (a y * b x) = (a x * b x) * (a y * b y) := by ring
        _ ≤ (c x * d x) * (c y * d y) := mul_le_mul' hxx hyy
        _ = (c x * d y) * (c y * d x) := by ring
  have hi : ∫⁻ p : ℝ × ℝ, (a p.1 * b p.2 + b p.1 * a p.2) ∂μ.prod μ ≤
      ∫⁻ p : ℝ × ℝ, (c p.1 * d p.2 + d p.1 * c p.2) ∂μ.prod μ := by
    refine lintegral_mono fun p => ?_
    change a p.1 * b p.2 + b p.1 * a p.2 ≤ c p.1 * d p.2 + d p.1 * c p.2
    rw [mul_comm (b p.1), mul_comm (d p.1)]
    rcases le_total p.1 p.2 with hp | hp
    · exact twoPoint _ _ hp
    · rw [add_comm, add_comm (c p.1 * d p.2)]
      exact twoPoint _ _ hp
  have split {f k : ℝ → ℝ≥0∞} (hf : Measurable f) (hk : Measurable k) :
      ∫⁻ p : ℝ × ℝ, (f p.1 * k p.2 + k p.1 * f p.2) ∂μ.prod μ = 2 * ((∫⁻ x, f x ∂μ) * ∫⁻ x, k x ∂μ) := by
    have hm : Measurable fun p : ℝ × ℝ => f p.1 * k p.2 := (hf.comp measurable_fst).mul (hk.comp measurable_snd)
    rw [lintegral_add_left hm,
      lintegral_prod_mul hf.aemeasurable hk.aemeasurable, lintegral_prod_mul hk.aemeasurable hf.aemeasurable,
      mul_comm (∫⁻ x, k x ∂μ), two_mul]
  rw [split ha hb, split hc hd] at hi
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hi

private theorem fourFun_fin (n : ℕ) (ρ : Fin n → Measure ℝ) [∀ i, SigmaFinite (ρ i)] {a b c d : (Fin n → ℝ) → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (h : ∀ x y, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) :
    (∫⁻ x, a x ∂Measure.pi ρ) * ∫⁻ x, b x ∂Measure.pi ρ ≤ (∫⁻ x, c x ∂Measure.pi ρ) * ∫⁻ x, d x ∂Measure.pi ρ := by
  induction n with
  | zero =>
    have hval (f : (Fin 0 → ℝ) → ℝ≥0∞) : ∫⁻ y, f y ∂Measure.pi ρ = f isEmptyElim := by
      rw [Measure.pi_of_empty ρ isEmptyElim, lintegral_dirac]
    rw [hval a, hval b, hval c, hval d]
    simpa only [inf_idem, sup_idem] using h isEmptyElim isEmptyElim
  | succ n ih =>
    let ν : Measure (Fin n → ℝ) := Measure.pi fun j => ρ (Fin.succAbove 0 j)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have he : MeasurePreserving e ((ρ 0).prod ν) (Measure.pi ρ) := (measurePreserving_piFinSuccAbove ρ 0).symm
    have heval (x : ℝ) (z : Fin n → ℝ) : e (x, z) = Fin.cons x z := by
      simp [e, Fin.insertNthEquiv]
    let marginal (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (x : ℝ) := ∫⁻ z, f (e (x, z)) ∂ν
    have hslice {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) (x : ℝ) : Measurable fun z => f (e (x, z)) :=
      hf.comp (e.measurable.comp (measurable_const.prodMk measurable_id))
    have hmarg {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) : Measurable (marginal f) :=
      (hf.comp e.measurable).lintegral_prod_right'
    have hsplit {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
        ∫⁻ z, f z ∂Measure.pi ρ = ∫⁻ x, marginal f x ∂ρ 0 := by
      rw [← he.lintegral_comp hf]
      exact lintegral_prod _ (hf.comp e.measurable).aemeasurable
    have hm : ∀ x y, marginal a x * marginal b y ≤ marginal c (min x y) * marginal d (max x y) := by
      intro x y
      apply ih (fun j => ρ (Fin.succAbove 0 j)) (hslice ha x) (hslice hb y) (hslice hc (min x y)) (hslice hd (max x y))
      intro z w
      simp only [heval]
      have hmin : Fin.cons x z ⊓ Fin.cons y w = Fin.cons (α := fun _ => ℝ) (min x y) (z ⊓ w) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Pi.inf_apply, Fin.cons_zero]
        · simp only [Pi.inf_apply, Fin.cons_succ]
      have hmax : Fin.cons x z ⊔ Fin.cons y w = Fin.cons (α := fun _ => ℝ) (max x y) (z ⊔ w) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Pi.sup_apply, Fin.cons_zero]
        · simp only [Pi.sup_apply, Fin.cons_succ]
      simpa only [hmin, hmax] using h (Fin.cons x z) (Fin.cons y w)
    rw [hsplit ha, hsplit hb, hsplit hc, hsplit hd]
    exact fourFun_line (ρ 0) (hmarg ha) (hmarg hb) (hmarg hc) (hmarg hd) hm

/-- **The four functions theorem on `ℝ^X`**, for `σ`-finite single-spin measures that may differ from site to site. -/
theorem productFourFunctions : ProductFourFunctions.Stmt := by
  intro X _ ρ _ a b c d ha hb hc hd h
  let j := (Fintype.equivFin X).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : X => ℝ) j
  have he : MeasurePreserving e (Measure.pi fun i => ρ (j i)) (Measure.pi ρ) := measurePreserving_piCongrLeft ρ j
  have hev (x : Fin (Fintype.card X) → ℝ) (i : X) : e x i = x (j.symm i) := by
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  rw [← he.lintegral_comp ha, ← he.lintegral_comp hb, ← he.lintegral_comp hc, ← he.lintegral_comp hd]
  apply fourFun_fin _ (fun i => ρ (j i)) (ha.comp e.measurable) (hb.comp e.measurable) (hc.comp e.measurable) (hd.comp e.measurable)
  intro x y
  have hinf : e (x ⊓ y) = e x ⊓ e y := by
    funext i
    simp only [hev, Pi.inf_apply]
  have hsup : e (x ⊔ y) = e x ⊔ e y := by
    funext i
    simp only [hev, Pi.sup_apply]
  simpa only [Function.comp_apply, hinf, hsup] using h (e x) (e y)

end Phi44Eps.Proofs
