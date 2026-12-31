module

public import Phi44Eps.Statements.Foundations.FndB.GammaTwo
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bipolar coordinates

Paper `paper/phi44eps.tex`, line 8090. The target is `bipolarCoordinates`. By a reflection the unit vector is the first basis vector. With `h` the first coordinate of `q` and
polar coordinates `(r, θ)` in the plane of the other two, `|q| = √(h² + r²)` and `|ê + q| = √((1+h)² + r²)`. For fixed `h` the variable `r` is replaced by `t₁ = |q|`; then,
for fixed `t₁`, the variable `h ∈ (-t₁, t₁)` is replaced by `t₂ = √(t₁² + 1 + 2h)`.

Also public, for the other files of this folder: `bipolarSet` with `measurableSet_bipolarSet` and `setLIntegral_bipolarSet` (Tonelli on that set), and
`lintegral_slice`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace GammaTwo

/-- The range of `(|q|, |ê + q|)`. -/
@[expose] def bipolarSet : Set (ℝ × ℝ) := {t : ℝ × ℝ | 0 < t.1 ∧ |t.1 - 1| ≤ t.2 ∧ t.2 ≤ t.1 + 1}

theorem measurableSet_bipolarSet : MeasurableSet bipolarSet :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))

theorem setLIntegral_bipolarSet {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t in bipolarSet, F t = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo |t - 1| (t + 1), F (t, s) := by
  rw [← lintegral_indicator measurableSet_bipolarSet, Measure.volume_eq_prod, lintegral_prod _ (hF.indicator measurableSet_bipolarSet).aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.2 ht), setLIntegral_congr Ioo_ae_eq_Icc, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Icc |t - 1| (t + 1)
    · rw [indicator_of_mem hs, indicator_of_mem (show (t, s) ∈ bipolarSet from ⟨ht, hs⟩)]
    · rw [indicator_of_notMem hs, indicator_of_notMem fun h : (t, s) ∈ bipolarSet => hs h.2]
  · rw [indicator_of_notMem (by simpa using ht)]
    refine (lintegral_congr fun s => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h : (t, s) ∈ bipolarSet => ht h.1) _

private theorem lintegral_rotate {e v : Space} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q : Space, G (‖q‖, ‖e + q‖) = ∫⁻ q : Space, G (‖q‖, ‖v + q‖) := by
  let R : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ (v - e))ᗮ.reflection
  have hR : R v = e := Submodule.reflection_sub (hv.trans he.symm)
  rw [← R.measurePreserving.lintegral_comp_emb R.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun q => ?_
  rw [← hR, ← map_add, R.norm_map, R.norm_map]

/-- Cylindrical coordinates: the first coordinate and the plane of the other two. -/
private theorem lintegral_cylinder {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q : Space, G (‖q‖, ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + q‖) =
      ∫⁻ h : ℝ, ∫⁻ y : ℝ × ℝ, G (√(h ^ 2 + (y.1 ^ 2 + y.2 ^ 2)), √((1 + h) ^ 2 + (y.1 ^ 2 + y.2 ^ 2))) := by
  have hm : Measurable fun p : ℝ × (ℝ × ℝ) => G (√(p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)), √((1 + p.1) ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2))) := hG.comp (by fun_prop)
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have h2 : MeasurePreserving (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have h3 := h2.comp h1
  rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod, ← h3.lintegral_comp hm]
  refine lintegral_congr fun q => ?_
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, add_assoc, Fin.tail]

private theorem lintegral_plane {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y : ℝ × ℝ, F (y.1 ^ 2 + y.2 ^ 2) = .ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), .ofReal r * F (r ^ 2) := by
  have hm : Measurable fun r : ℝ => ENNReal.ofReal r * F (r ^ 2) := by fun_prop
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
  have h1 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 • F ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
      ENNReal.ofReal p.1 * F (p.1 ^ 2) := by
    intro p _
    rw [polarCoord_symm_apply, smul_eq_mul]
    congr 2
    linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h1, Measure.volume_eq_prod,
    setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (p.1 ^ 2)) (hm.comp measurable_fst).aemeasurable]
  simp only [setLIntegral_const, Real.volume_Ioo]
  rw [lintegral_mul_const _ hm, mul_comm]
  congr 2
  ring

/-- For a fixed first coordinate `h`, the variable `t₁ = √(h² + r²)`. -/
private theorem lintegral_radius (G : ℝ × ℝ → ℝ≥0∞) (h : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), .ofReal r * G (√(h ^ 2 + r ^ 2), √((1 + h) ^ 2 + r ^ 2)) = ∫⁻ t in Ioi |h|, .ofReal t * G (t, √(t ^ 2 + 1 + 2 * h)) := by
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 < h ^ 2 + r ^ 2 := fun r (hr : 0 < r) => by positivity
  have himg : (fun r : ℝ => √(h ^ 2 + r ^ 2)) '' Ioi 0 = Ioi |h| := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr' : 0 < r := hr
      exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; nlinarith)
    · intro ht
      have ht' : |h| < t := ht
      have h0 : 0 < t := (abs_nonneg h).trans_lt ht'
      have hs : 0 < t ^ 2 - h ^ 2 := by rw [← sq_abs h]; nlinarith [abs_nonneg h]
      refine ⟨√(t ^ 2 - h ^ 2), Real.sqrt_pos.2 hs, ?_⟩
      simp only [Real.sq_sqrt hs.le, add_sub_cancel, Real.sqrt_sq h0.le]
  have hinj : InjOn (fun r : ℝ => √(h ^ 2 + r ^ 2)) (Ioi 0) := by
    intro r hr s hs hrs
    have h2 := (Real.sqrt_inj (hpos r hr).le (hpos s hs).le).1 hrs
    exact (sq_eq_sq₀ (le_of_lt hr) (le_of_lt hs)).1 (by linarith)
  have hder : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => √(h ^ 2 + r ^ 2)) (r / √(h ^ 2 + r ^ 2)) (Ioi 0) r := by
    intro r hr
    have := (((hasDerivAt_pow 2 r).const_add (h ^ 2)).sqrt (hpos r hr).ne').hasDerivWithinAt (s := Ioi 0)
    convert this using 1
    rw [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_div_mul_left _ _ two_ne_zero]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  have hs := Real.sqrt_pos.2 (hpos r hr)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), div_mul_cancel₀ _ hs.ne', Real.sq_sqrt (hpos r hr).le]
  congr 4
  ring

/-- For a fixed `t₁ = t`, the variable `t₂ = √(t² + 1 + 2h)`. -/
private theorem lintegral_height (F : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    ∫⁻ h in Ioo (-t) t, F (√(t ^ 2 + 1 + 2 * h)) = ∫⁻ s in Ioo |t - 1| (t + 1), .ofReal s * F s := by
  have hpos : ∀ h ∈ Ioo (-t) t, 0 < t ^ 2 + 1 + 2 * h := fun h hh => by nlinarith [hh.1, sq_nonneg (t - 1)]
  have himg : (fun h : ℝ => √(t ^ 2 + 1 + 2 * h)) '' Ioo (-t) t = Ioo |t - 1| (t + 1) := by
    ext s
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; nlinarith [hh.1]), (Real.sqrt_lt' (by positivity)).2 (by nlinarith [hh.2])⟩
    · rintro ⟨h1, h2⟩
      have h0 : 0 < s := (abs_nonneg _).trans_lt h1
      have h3 : (t - 1) ^ 2 < s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (t - 1)]
      refine ⟨(s ^ 2 - t ^ 2 - 1) / 2, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      beta_reduce
      rw [show t ^ 2 + 1 + 2 * ((s ^ 2 - t ^ 2 - 1) / 2) = s ^ 2 by ring, Real.sqrt_sq h0.le]
  have hinj : InjOn (fun h : ℝ => √(t ^ 2 + 1 + 2 * h)) (Ioo (-t) t) := by
    intro r hr s hs hrs
    have h2 := (Real.sqrt_inj (hpos r hr).le (hpos s hs).le).1 hrs
    linarith
  have hder : ∀ h ∈ Ioo (-t) t, HasDerivWithinAt (fun h : ℝ => √(t ^ 2 + 1 + 2 * h)) (1 / √(t ^ 2 + 1 + 2 * h)) (Ioo (-t) t) h := by
    intro h hh
    have := ((((hasDerivAt_id' h).const_mul 2).const_add (t ^ 2 + 1)).sqrt (hpos h hh).ne').hasDerivWithinAt (s := Ioo (-t) t)
    convert this using 1
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun h hh => ?_
  have hs := Real.sqrt_pos.2 (hpos h hh)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), one_div_mul_cancel hs.ne', ENNReal.ofReal_one, one_mul]

theorem lintegral_slice {t : ℝ} (ht : 0 < t) : ∫⁻ s in Ioo |t - 1| (t + 1), .ofReal s = .ofReal (2 * t) := by
  have h := lintegral_height (fun _ => 1) ht
  simp only [mul_one, setLIntegral_const, Real.volume_Ioo, one_mul] at h
  rw [← h]
  congr 1
  ring

end GammaTwo

open GammaTwo

theorem bipolarCoordinates : BipolarCoordinates.Stmt := by
  intro e he G hG
  have hF (h : ℝ) : Measurable fun x : ℝ => G (√(h ^ 2 + x), √((1 + h) ^ 2 + x)) := hG.comp (by fun_prop)
  have hK : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.2 * G (p.2, √(p.2 ^ 2 + 1 + 2 * p.1)) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.2).mul (hG.comp (by fun_prop))
  have hT : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2} := measurableSet_lt (by fun_prop) measurable_snd
  have hM : Measurable fun t : ℝ × ℝ => ENNReal.ofReal (2 * Real.pi * t.1 * t.2) * G t := by fun_prop
  change _ = ∫⁻ t in bipolarSet, .ofReal (2 * Real.pi * t.1 * t.2) * G t
  rw [setLIntegral_bipolarSet hM, lintegral_rotate he (v := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp) G, lintegral_cylinder hG]
  simp_rw [fun h => lintegral_plane (hF h), lintegral_radius G]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∫⁻ h : ℝ, ∫⁻ t in Ioi |h|, .ofReal t * G (t, √(t ^ 2 + 1 + 2 * h)) =
      ∫⁻ h : ℝ, ∫⁻ t : ℝ, {p : ℝ × ℝ | |p.1| < p.2}.indicator (fun p => ENNReal.ofReal p.2 * G (p.2, √(p.2 ^ 2 + 1 + 2 * p.1))) (h, t) := by
    refine lintegral_congr fun h => ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    rfl
  have hKT : Measurable (Function.uncurry fun h t : ℝ => {p : ℝ × ℝ | |p.1| < p.2}.indicator (fun p => ENNReal.ofReal p.2 * G (p.2, √(p.2 ^ 2 + 1 + 2 * p.1))) (h, t)) :=
    hK.indicator hT
  rw [h1, lintegral_lintegral_swap hKT.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  by_cases ht : 0 < t
  · have h2 : ∫⁻ h : ℝ, {p : ℝ × ℝ | |p.1| < p.2}.indicator (fun p => ENNReal.ofReal p.2 * G (p.2, √(p.2 ^ 2 + 1 + 2 * p.1))) (h, t) =
        ∫⁻ h in Ioo (-t) t, ENNReal.ofReal t * G (t, √(t ^ 2 + 1 + 2 * h)) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun h => ?_
      simp only [indicator, mem_ofPred_eq, abs_lt, mem_Ioo]
    rw [h2, indicator_of_mem (mem_Ioi.2 ht), lintegral_height (fun s => ENNReal.ofReal t * G (t, s)) ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs0 : 0 ≤ s := (abs_nonneg _).trans hs.1.le
    rw [mul_assoc (2 * Real.pi), ENNReal.ofReal_mul (p := 2 * Real.pi) (by positivity), ENNReal.ofReal_mul ht.le]
    ring
  · rw [indicator_of_notMem (by simpa using ht)]
    refine mul_eq_zero_of_right _ ((lintegral_congr fun h => ?_).trans lintegral_zero)
    exact indicator_of_notMem (fun h' : (h, t) ∈ {p : ℝ × ℝ | |p.1| < p.2} => ht ((abs_nonneg h).trans_lt h')) _

end Phi44Eps.Proofs
