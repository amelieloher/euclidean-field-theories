module

public import SigmaModel.Statements.Excess.Sides
public import SigmaModel.Proofs.Excess.Replacement.CountOneSide
public import SigmaModel.Proofs.Bg.Oper.Reflection.Swap
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! `CountSidesStep`, L7295–L7305: two applications of the one-period estimate. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel
namespace CountSidesStep

private theorem excited_nonneg {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (t : ℝ) :
    0 ≤ D.excited t := by
  apply tsum_nonneg
  intro i
  exact Real.rpow_nonneg (div_nonneg (D.isEigenbasis i.val).1.1 D.norm_pos.le) _

private theorem excited_le {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : Real.log (1 + x) ≤ δ) : x ≤ 2 * δ := by
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by linarith)] at he
  have hc := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ))
    hδ (sub_nonneg.mpr hδ1) (by ring : δ + (1 - δ) = 1)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at hc
  nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hδ]

private theorem closing_le {n w a b : ℕ} {β δ : ℝ} (D : CountSpectrum n β w)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ha : Real.log (1 + D.excited (2 * (a : ℝ))) ≤ δ)
    (hb : Real.log (1 + D.excited (2 * (b : ℝ))) ≤ δ)
    (hab : Real.log (1 + D.excited (a + b : ℕ)) ≤ δ) :
    D.closingError a b ≤ 4 * Real.sqrt δ := by
  have h₁ := excited_le (excited_nonneg D _) hδ hδ1 ha
  have h₂ := excited_le (excited_nonneg D _) hδ hδ1 hb
  have h₃ := excited_le (excited_nonneg D _) hδ hδ1 hab
  have hp : D.excited (2 * (b : ℝ)) * (1 + D.excited (2 * (a : ℝ))) ≤ 9 * δ := by
    calc
      _ ≤ (2 * δ) * 3 := mul_le_mul h₂ (by linarith) (by linarith [excited_nonneg D (2 * (a : ℝ))])
        (by positivity)
      _ ≤ _ := by linarith
  have hroot : Real.sqrt (D.excited (2 * (b : ℝ)) *
      (1 + D.excited (2 * (a : ℝ)))) ≤ 3 * Real.sqrt δ := by
    calc
      _ ≤ Real.sqrt (9 * δ) := Real.sqrt_le_sqrt hp
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
        have h : Real.sqrt 9 = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h]
  have hsq := Real.sq_sqrt hδ
  have hnon := Real.sqrt_nonneg δ
  have hsmall : Real.sqrt δ ≤ 1 := by nlinarith
  have hδsqrt : δ ≤ Real.sqrt δ := by nlinarith
  unfold CountSpectrum.closingError
  linarith

private theorem swap_mem_square {o x : Site 0 0} {s : ℕ} (hx : x ∈ square o s) :
    (x.2, x.1) ∈ square (o.2, o.1) s := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  exact Finset.mem_image.mpr ⟨(j, i), Finset.mem_product.mpr ⟨hj, hi⟩, rfl⟩

private def swapSquare {n : ℕ} (o : Site 0 0) (s : ℕ)
    (q : Config (square (o.2, o.1) s) n) (x : square o s) : Sph n :=
  q ⟨(x.val.2, x.val.1), swap_mem_square x.property⟩

private theorem marginal_swap {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 0 < n) (β : ℝ) (o : Site 0 0) (s : ℕ) :
    (countRectMarginal (n := n) (t := w) (w := t) β (square (o.2, o.1) s)).map
      (swapSquare o s) = countRectMarginal (n := n) (t := t) (w := w) β (square o s) := by
  let T (q : Config (Site t w) n) (x : Site w t) := q (x.2, x.1)
  let g (q : Config (Site w t) n) (x : square (o.2, o.1) s) :=
    q (Bg.reduceSite w t ![coordInt x.val.1, coordInt x.val.2])
  have hT : MeasurePreserving T (torusLaw β t w n) (torusLaw β w t n) :=
    Bg.TorusLawSwap.proof t w n β hn
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have hf : Measurable (swapSquare (n := n) o s) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  change ((torusLaw β w t n).map g).map (swapSquare o s) = _
  rw [← hT.map_eq, Measure.map_map hg hT.measurable,
    Measure.map_map hf (hg.comp hT.measurable)]
  rfl

private theorem side_bound {n : ℕ} (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β)
    (D : CountFamily n) {R U w : ℕ} [NeZero R] [NeZero U] [NeZero w]
    (hR : 12 ≤ R) (hRU : R ≤ U) (hUR : U ≤ 2 * R) (hRw : R ≤ w) (hwR : w ≤ 2 * R)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : ∀ (t w : ℕ), R ≤ 2 * t → t ≤ 4 * R → R ≤ w → w ≤ 2 * R →
      Real.log (1 + D.s β t w) ≤ δ)
    (o : Site 0 0) (s : ℕ) (hs : 3 * s ≤ R) :
    Bg.tv (countRectMarginal (n := n) (t := R) (w := w) β (square o s))
      (countRectMarginal (n := n) (t := U) (w := w) β (square o s)) ≤
      ENNReal.ofReal (8 * Real.sqrt δ) := by
  have hw : 3 ≤ w := by omega
  let S := D β hβ w hw
  let a := R / 3
  have hcount (t : ℕ) (ht : R ≤ 2 * t) (ht' : t ≤ 4 * R) :
      Real.log (1 + S.excited (t : ℝ)) ≤ δ := by
    simpa [CountFamily.s, CountFamily.eval, hβ, hw, S] using hc t w ht ht' hRw hwR
  have hclose (v : ℕ) (hv : R ≤ v) (hv' : v ≤ 2 * R) :
      S.closingError a (v - a) ≤ 4 * Real.sqrt δ := by
    have ha := hcount (2 * a) (by dsimp [a]; omega) (by dsimp [a]; omega)
    have hb := hcount (2 * (v - a)) (by dsimp [a]; omega) (by dsimp [a]; omega)
    have hab := hcount (a + (v - a)) (by dsimp [a]; omega) (by dsimp [a]; omega)
    exact closing_le S hδ hδ1 (by simpa using ha) (by simpa using hb) hab
  refine (CountOneSide.proof n hn β hβ R U w hR hRU hUR hRw hwR S o s hs).trans ?_
  calc
    _ ≤ ENNReal.ofReal (4 * Real.sqrt δ) + ENNReal.ofReal (4 * Real.sqrt δ) :=
      add_le_add (ENNReal.ofReal_le_ofReal (hclose R le_rfl (by omega)))
        (ENNReal.ofReal_le_ofReal (hclose U hRU hUR))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end CountSidesStep

open CountSidesStep in
theorem CountSidesStep.proof : CountSidesStep.Stmt := by
  intro n hn β hβ D R U _ _ hR hRU hUR δ hδ hδ1 hc o s hs
  have h₁ := side_bound hn hβ D hR hRU hUR (w := R) le_rfl (by omega) hδ hδ1 hc o s hs
  have h₂ := side_bound hn hβ D hR hRU hUR (w := U) hRU hUR hδ hδ1 hc (o.2, o.1) s hs
  have hf : Measurable (swapSquare (n := n) o s) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmap := Bg.TotalVariation.map
    (countRectMarginal (n := n) (t := R) (w := U) β (square (o.2, o.1) s))
    (countRectMarginal (n := n) (t := U) (w := U) β (square (o.2, o.1) s)) hf
  rw [marginal_swap (by omega) β o s, marginal_swap (by omega) β o s] at hmap
  refine (Bg.TotalVariation.triangle _
    (countRectMarginal (n := n) (t := U) (w := R) β (square o s)) _).trans ?_
  calc
    _ ≤ ENNReal.ofReal (8 * Real.sqrt δ) + ENNReal.ofReal (8 * Real.sqrt δ) :=
      add_le_add h₁ (hmap.trans h₂)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end SigmaModel
