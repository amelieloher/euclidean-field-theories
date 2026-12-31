module

public import KPZ.Statements.Foundations.GeneralGaussian
public import KPZ.Proofs.Foundations.Convexity.PrekopaOneDim
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Prékopa's theorem

The marginal `z ↦ ∫ f(z, y) dy` of a log-concave function `f ≥ 0` on `ℝ × ℝ^m` is log-concave,
with values in `[0, ∞]` and no integrability.

Adapted from `PDE.PrekopaLeindlerProof.ennreal_vec` in `Induction.lean` in
https://github.com/scottnarmstrong/EllipticRegularityLean: the Prékopa–Leindler inequality for
measurable `[0,∞]`-valued functions on `ℝ^d`, by induction on the dimension from the case `d = 1`
(`KPZ.Foundations.PrekopaLeindler.oneDim`) with the splitting `ℝ^{d+1} ≃ ℝ × ℝ^d` and Tonelli.
The theorem is the case of the three slices `f(z₀, ·)`, `f(z₁, ·)`, `f(z_t, ·)` with weight
`1 - t`, and the endpoints `t = 0, 1` are equalities.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace KPZ.Foundations

open PrekopaLeindler

/-- The splitting `(Fin (d + 1) → ℝ) ≃ ℝ × (Fin d → ℝ)` commutes with convex combinations. -/
theorem splitting_symm_combo (d : ℕ) (l : ℝ) (p q : ℝ × (Fin d → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
        (l • p + (1 - l) • q) =
      l • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p +
        (1 - l) • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm q := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;>
    simp [MeasurableEquiv.piFinSuccAbove]

/-- Prékopa--Leindler in `(Fin d → ℝ)` for measurable `[0,∞]`-valued functions. -/
theorem ennreal_vec (d : ℕ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {f g k : (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ k (l • x + (1 - l) • y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, k x := by
  induction d with
  | zero =>
    have h := hyp default default
    have hv : (volume : Measure ((Fin 0 → ℝ))) univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    have e : ∀ u : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, u x = u default := fun u => by
      rw [lintegral_unique, hv, mul_one]; exact congrArg u (Subsingleton.elim _ _)
    rw [e, e, e]
    have hd : (l • (default : (Fin 0 → ℝ)) + (1 - l) • default) = default := Subsingleton.elim _ _
    rwa [hd] at h
  | succ d ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0 with he
    have hmp : MeasurePreserving e.symm (volume : Measure (ℝ × (Fin d → ℝ))) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    have hint : ∀ u : (Fin (d + 1) → ℝ) → ℝ≥0∞, Measurable u →
        ∫⁻ x, u x = ∫⁻ x1 : ℝ, ∫⁻ x' : (Fin d → ℝ), u (e.symm (x1, x')) := by
      intro u hu
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding u, Measure.volume_eq_prod]
      exact lintegral_prod _ (hu.comp e.symm.measurable).aemeasurable
    have hm : ∀ u : (Fin (d + 1) → ℝ) → ℝ≥0∞, Measurable u →
        Measurable fun x1 : ℝ => ∫⁻ x' : (Fin d → ℝ), u (e.symm (x1, x')) := fun u hu =>
      (hu.comp e.symm.measurable).lintegral_prod_right'
    have hfib : ∀ x1 y1 : ℝ, (∫⁻ x' : (Fin d → ℝ), f (e.symm (x1, x'))) ^ l *
        (∫⁻ y' : (Fin d → ℝ), g (e.symm (y1, y'))) ^ (1 - l) ≤
        ∫⁻ z : (Fin d → ℝ), k (e.symm (l • x1 + (1 - l) • y1, z)) := fun x1 y1 => by
      refine ih (f := fun x' => f (e.symm (x1, x'))) (g := fun y' => g (e.symm (y1, y')))
        (k := fun z => k (e.symm (l • x1 + (1 - l) • y1, z)))
        (hf.comp (e.symm.measurable.comp measurable_prodMk_left))
        (hg.comp (e.symm.measurable.comp measurable_prodMk_left))
        (hk.comp (e.symm.measurable.comp measurable_prodMk_left)) fun x' y' => ?_
      have h := hyp (e.symm (x1, x')) (e.symm (y1, y'))
      rw [← splitting_symm_combo] at h
      exact h
    rw [hint f hf, hint g hg, hint k hk]
    exact oneDim hl0 hl1 (hm f hf) (hm g hg) (hm k hk) hfib

public theorem prekopaMarginal : PrekopaMarginal.Stmt := by
  intro m f hmeas hlc z₀ z₁ t ht0 ht1
  have hslice : ∀ z, Measurable (f z) := fun z => hmeas.comp measurable_prodMk_left
  rcases ht0.eq_or_lt with rfl | ht0'
  · simp
  rcases ht1.eq_or_lt with rfl | ht1'
  · simp
  have hl : 0 < 1 - t := sub_pos.2 ht1'
  have h := ennreal_vec m hl (sub_lt_self 1 ht0') (hslice z₀) (hslice z₁)
    (hslice ((1 - t) * z₀ + t * z₁)) fun x y => by
      have := hlc z₀ z₁ x y t ht0 ht1
      simpa using this
  simpa using h

end KPZ.Foundations
