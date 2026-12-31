module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import KPZ.Proofs.Foundations.Convexity.PrekopaMarginal
import KPZ.Proofs.Foundations.Convexity.LaplaceLogConvex

/-!
# The finite-dimensional Prékopa calculation

The denominator in Step 3 of the proof of Lemma 8.2 is the maximum of an exponential
and a Laplace integral. Its logarithm is convex in the joint variables after
the noise has been projected onto finitely many coordinates.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

private noncomputable def expE (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

private theorem expE_combo (x y : ℝ) (a b : ℝ) :
    expE x ^ a * expE y ^ b = expE (a * x + b * y) := by
  unfold expE
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  ring

private theorem toReal_log_combo {x y z : ℝ≥0∞} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxt : x ≠ ⊤) (hyt : y ≠ ⊤) (hzt : z ≠ ⊤) (a b : ℝ) :
    x ^ a * y ^ b ≤ z ↔
      a * Real.log x.toReal + b * Real.log y.toReal ≤ Real.log z.toReal := by
  have he (u : ℝ≥0∞) (hu : u ≠ 0) (hut : u ≠ ⊤) : expE (Real.log u.toReal) = u := by
    rw [expE, Real.exp_log (ENNReal.toReal_pos hu hut), ENNReal.ofReal_toReal hut]
  calc
    _ ↔ expE (a * Real.log x.toReal + b * Real.log y.toReal) ≤ expE (Real.log z.toReal) := by
      rw [← expE_combo, he x hx hxt, he y hy hyt, he z hz hzt]
    _ ↔ _ := by
      rw [expE, expE, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]

private theorem concave_log_marginal {n : ℕ} (f : ℝ × (Fin n → ℝ) → ℝ)
    (hf : Measurable f) (hc : ConcaveOn ℝ univ f)
    (hfin : ∀ z, (∫⁻ v, expE (f (z, v))) ≠ ⊤) :
    ConcaveOn ℝ univ (fun z => Real.log (∫⁻ v, expE (f (z, v))).toReal) := by
  let I := fun z => ∫⁻ v, expE (f (z, v))
  have hpos (z : ℝ) : I z ≠ 0 := by
    have hm : Measurable (fun v => expE (f (z, v))) :=
      ENNReal.measurable_ofReal.comp ((hf.comp (measurable_const.prodMk measurable_id)).exp)
    have hSupp : Function.support (fun v => expE (f (z, v))) = univ :=
      eq_univ_of_forall fun v => (ENNReal.ofReal_pos.mpr (Real.exp_pos (f (z, v)))).ne'
    rw [← pos_iff_ne_zero, show I z = _ from rfl, lintegral_pos_iff_support hm, hSupp]
    exact isOpen_univ.measure_pos volume univ_nonempty
  refine ⟨convex_univ, fun z₀ _ z₁ _ a b ha hb hab => ?_⟩
  have hf' : Measurable (Function.uncurry (fun z v => expE (f (z, v)))) :=
    ENNReal.measurable_ofReal.comp hf.exp
  have h := Foundations.prekopaMarginal n _ hf'
    (fun z₀ z₁ v₀ v₁ t ht₀ ht₁ => by
      rw [expE_combo]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact hc.2 (mem_univ (z₀, v₀)) (mem_univ (z₁, v₁)) (sub_nonneg.mpr ht₁) ht₀
        (sub_add_cancel 1 t))
    z₀ z₁ b hb (by linarith only [hab, ha])
  change I z₀ ^ (1 - b) * I z₁ ^ b ≤ I ((1 - b) * z₀ + b * z₁) at h
  rw [show 1 - b = a by linarith only [hab]] at h
  exact (toReal_log_combo (hpos _) (hpos _) (hpos _) (hfin _) (hfin _) (hfin _) a b).mp h

/-- Prékopa's theorem for the fraction obtained by expanding the numerator of the survival formula. -/
public theorem concave_log_max_laplace_marginal {n m : ℕ}
    (num cut : ℝ × (Fin n → ℝ) → ℝ)
    (g : (ℝ × (Fin n → ℝ)) → (Fin m → ℝ) → ℝ)
    (hnum : Measurable num) (hcut : Measurable cut) (hg : Measurable (Function.uncurry g))
    (hnumc : ConcaveOn ℝ univ num) (hcutc : ConvexOn ℝ univ cut)
    (hgc : ∀ u, ConvexOn ℝ univ (fun p => g p u))
    (hfin : ∀ p, (∫⁻ u, ENNReal.ofReal (Real.exp (g p u))) ≠ ⊤)
    (hmfin : ∀ z, (∫⁻ v, ENNReal.ofReal (Real.exp
      (num (z, v) - max (cut (z, v)) (Real.log
        (∫⁻ u, ENNReal.ofReal (Real.exp (g (z, v) u))).toReal)))) ≠ ⊤) :
    ConcaveOn ℝ univ (fun z => Real.log (∫⁻ v, ENNReal.ofReal (Real.exp
      (num (z, v) - max (cut (z, v)) (Real.log
        (∫⁻ u, ENNReal.ofReal (Real.exp (g (z, v) u))).toReal)))).toReal) := by
  let I := fun p => ∫⁻ u, expE (g p u)
  have hi : Measurable I := (ENNReal.measurable_ofReal.comp hg.exp).lintegral_prod_right'
  have hip (p : ℝ × (Fin n → ℝ)) : I p ≠ 0 := by
    have hm : Measurable (fun u => expE (g p u)) :=
      ENNReal.measurable_ofReal.comp (hg.of_uncurry_left.exp)
    have hSupp : Function.support (fun u => expE (g p u)) = univ :=
      eq_univ_of_forall fun u => (ENNReal.ofReal_pos.mpr (Real.exp_pos (g p u))).ne'
    rw [← pos_iff_ne_zero, show I p = _ from rfl, lintegral_pos_iff_support hm, hSupp]
    exact isOpen_univ.measure_pos volume univ_nonempty
  have hic : ConvexOn ℝ univ (fun p => Real.log (I p).toReal) := by
    refine ⟨convex_univ, fun p₀ _ p₁ _ a b ha hb hab => ?_⟩
    have h := Foundations.laplaceLogConvex _ _ volume g (fun p => hg.of_uncurry_left) hgc
      p₀ p₁ b hb (by linarith only [hab, ha])
    change I ((1 - b) • p₀ + b • p₁) ≤ I p₀ ^ (1 - b) * I p₁ ^ b at h
    rw [show 1 - b = a by linarith only [hab]] at h
    have he (p : ℝ × (Fin n → ℝ)) : expE (Real.log (I p).toReal) = I p := by
      rw [expE, Real.exp_log (ENNReal.toReal_pos (hip p) (hfin p))]
      exact ENNReal.ofReal_toReal (hfin p)
    rwa [← he p₀, ← he p₁, expE_combo, ← he (a • p₀ + b • p₁), expE, expE,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at h
  let f (p : ℝ × (Fin n → ℝ)) := num p - max (cut p) (Real.log (I p).toReal)
  change ConcaveOn ℝ univ (fun z => Real.log (∫⁻ v, expE (f (z, v))).toReal)
  have hf : Measurable f := hnum.sub (hcut.max (Real.measurable_log.comp hi.ennreal_toReal))
  have hfc : ConcaveOn ℝ univ f := hnumc.sub (hcutc.sup hic)
  exact concave_log_marginal f hf hfc hmfin

end KPZ.TailsHeight
