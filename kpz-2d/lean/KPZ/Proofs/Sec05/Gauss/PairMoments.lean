module

public import KPZ.Proofs.Sec05.Gauss.Fiber
public import KPZ.Proofs.Sec05.Gauss.ContactMoments
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Common.Lattice

/-!
Pair moments under the configuration Gaussian. By integrating an endpoint of
a pair that is free under the weight, the bound is independent of every shift.
-/

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

namespace KPZ

private theorem gauss_planar_neg_preserving :
    MeasurePreserving (fun z : Plane => -z) gaussPlanarMeasure gaussPlanarMeasure := by
  have H := (Foundations.split_gaussian_density (0 : Plane) 1 one_ne_zero).symm
  simp only [NNReal.coe_one, Real.sqrt_one, zero_add, one_smul, sub_zero] at H
  have he : gaussPlanarMeasure = stdGaussian Plane := H.trans Measure.map_id
  rw [he]
  exact ⟨measurable_neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Plane))⟩

/-- A periodic moment of a pair is bounded by the planar integral times the
mass of any weight independent of one endpoint of the pair. -/
public theorem gauss_weighted_pair_moment :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {n : ℕ} {l : ℝ≥0∞}, 2 ≤ l → ∀ {i j k : Fin n},
      i ≠ j → (k = i ∨ k = j) → ∀ c : Plane,
      ∀ {F : Plane → ℝ≥0∞}, Measurable F →
      ∀ {A : (Fin n → Plane) → ℝ≥0∞}, Measurable A →
      (∀ X y, A (Function.update X k y) = A X) →
      (∫⁻ X, A X * (∑' β : lattice l, F (X i - X j - c - β)) ∂stdGaussianConfig n) ≤
        C * (∫⁻ z, F z) * (∫⁻ X, A X ∂stdGaussianConfig n) := by
  obtain ⟨C, hC, hbound⟩ := gauss_fiber_periodic_bound
  refine ⟨C, hC, ?_⟩
  intro n l hl i j k hij hk c F hF A hA hfix
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let G (X : Fin n → Plane) := ∑' β : lattice l, F (X i - X j - c - β)
  have hm (r : Fin n) : Measurable (fun X : Fin n → Plane => X r) := measurable_pi_apply r
  have hG : Measurable G := Measurable.tsum (fun β =>
    hF.comp (show Measurable (fun X : Fin n → Plane => X i - X j - c - (β : Plane)) by
      fun_prop))
  refine gauss_fiber_integral_le k hA hG hfix ?_
  intro X
  rcases hk with h | h
  · subst k
    have H (y : Plane) : G (Function.update X i y) =
        ∑' β : lattice l, F ((-X j - c) + y - β) := by
      unfold G
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hij)]
      apply tsum_congr
      intro β
      congr 1
      abel
    simp_rw [H]
    exact hbound hl _ hF
  · subst k
    have H (y : Plane) : G (Function.update X j y) =
        ∑' β : lattice l, F ((X i - c) + (-y) - β) := by
      unfold G
      simp only [Function.update_self, Function.update_of_ne hij]
      apply tsum_congr
      intro β
      congr 1
      abel
    simp_rw [H]
    have hm : Measurable (fun y : Plane => ∑' β : lattice l, F ((X i - c) + y - β)) :=
      Measurable.tsum (fun β => hF.comp ((measurable_const.add measurable_id).sub_const
        (β : Plane)))
    rw [gauss_planar_neg_preserving.lintegral_comp hm]
    exact hbound hl _ hF

/-- The nonzero summand in a separated periodization commutes with positive powers. -/
public theorem gauss_periodized_positive_power {l : ℝ≥0∞} (hl : 2 ≤ l.toReal)
    {f : Plane → ℝ} (hs : ∀ z, 3 / 4 ≤ ‖z‖ → f z = 0)
    {p : ℝ} (hp : 0 < p) (x : Plane) :
    ENNReal.ofReal (periodize l f x ^ p) =
      ∑' β : lattice l, ENNReal.ofReal (f (x - β) ^ p) := by
  classical
  by_cases hx : ∃ β : lattice l, ‖x - β‖ < 1
  · obtain ⟨β, hβ⟩ := hx
    have H (γ : lattice l) (hγ : γ ≠ β) : f (x - γ) = 0 := by
      have hsep := hl.trans (gauss_lattice_separated hl hγ.symm)
      have htri := norm_add_le (β.1 - x) (x - γ.1)
      rw [sub_add_sub_cancel, norm_sub_rev β.1 x] at htri
      exact hs _ (by linarith only [hsep, htri, hβ])
    rw [periodize, tsum_eq_single β H]
    rw [tsum_eq_single β (fun γ hγ => by rw [H γ hγ, Real.zero_rpow hp.ne', ENNReal.ofReal_zero])]
  · push Not at hx
    have H (β : lattice l) : f (x - β) = 0 := hs _ ((by norm_num : (3 : ℝ) / 4 ≤ 1).trans (hx β))
    simp only [periodize, H, tsum_zero, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]

end KPZ
