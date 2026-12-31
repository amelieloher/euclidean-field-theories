module

public import KPZ.Defs.WeakExpansion
import KPZ.Proofs.Sec06.Covariance.ScaledTests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-! Transfer of measurability and spatial decay to the planar coefficient
via fixed cutoffs and periods tending to their limits, Step 4 of the proof of Lemma 6.10. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.CovarianceExpansion

private def limitSide (i : ℕ) : ℝ := (i : ℝ) + 1

private noncomputable def limitCutoff (i : ℕ) : ℝ := (limitSide i)⁻¹

private noncomputable def limitPeriod (i : ℕ) : ℝ≥0∞ := ENNReal.ofReal (limitSide i)

private theorem limitSide_ge (i : ℕ) : 1 ≤ limitSide i :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

private theorem limitCutoff_mem (i : ℕ) : limitCutoff i ∈ Ioc (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (zero_lt_one.trans_le (limitSide_ge i)), inv_le_one_of_one_le₀ (limitSide_ge i)⟩

private theorem limitPeriod_ge (i : ℕ) : 1 ≤ limitPeriod i := by
  simpa only [limitPeriod, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (limitSide_ge i)

private theorem limitPeriod_lt (i : ℕ) : limitPeriod i < ⊤ := ENNReal.ofReal_lt_top

private theorem limitSide_tendsto : Tendsto limitSide atTop atTop :=
  (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

private theorem limitPeriod_real (i : ℕ) : (limitPeriod i).toReal = limitSide i :=
  ENNReal.toReal_ofReal (zero_le_one.trans (limitSide_ge i))

private theorem eventual_lift_eq (y : Plane) :
    ∀ᶠ i in atTop, torusRepresentative (limitPeriod i) y = y ∧
      torusNorm (limitPeriod i) y = ‖y‖ := by
  filter_upwards [limitSide_tendsto.eventually_ge_atTop (4 * ‖y‖)] with i hi
  have hp := zero_lt_one.trans_le (limitSide_ge i)
  have he := representative_eq_self (by rw [limitPeriod_real]; exact hp)
    (x := y) (by rw [limitPeriod_real]; linarith)
  exact ⟨he, ((norm_representative (by rw [limitPeriod_real]; exact hp) y).symm.trans (congrArg norm he))⟩

/-- The rates for the regularized and periodized coefficients identify their
pointwise limit at each fixed time and point in the plane. -/
public theorem plane_coefficients_limit {θ α C : ℝ} (hθ : 0 < θ)
    (A : ℝ → ℝ≥0∞ → ℕ → ℝ × Plane → ℝ) (B : ℕ → ℝ × Plane → ℝ) (k : ℕ)
    (hCmp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      ∀ y : Plane, ∀ j ≤ k,
        |A d l j (t, y) - B j (t, torusRepresentative l y)| ≤
          C * (1 + torusNorm l y) ^ α * (d ^ θ + l.toReal ^ (-θ))) :
    (∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ j ≤ k,
      Measurable (fun z : Icc (0 : ℝ) 1 × Plane => A d l j (z.1, z.2))) →
    (∀ j ≤ k, Measurable (fun z : Icc (0 : ℝ) 1 × Plane => B j (z.1, z.2))) ∧
    ∀ q : ℝ, ∀ D : ℝ,
      (∀ j ≤ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Plane,
        ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
          |A d l j (t, y)| ≤ D * (1 + torusNorm l y) ^ (-q)) →
      ∀ j ≤ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Plane,
        |B j (t, y)| ≤ D * (1 + ‖y‖) ^ (-q) := by
  intro hAm
  have hpow : Tendsto (fun i => (limitSide i) ^ (-θ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp limitSide_tendsto
  have hconv (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Plane) :
      Tendsto (fun i => A (limitCutoff i) (limitPeriod i) j (t, y)) atTop (𝓝 (B j (t, y))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu := (hpow.add hpow).const_mul (C * (1 + ‖y‖) ^ α)
    have hu' : Tendsto (fun i => C * (1 + ‖y‖) ^ α *
        ((limitSide i) ^ (-θ) + (limitSide i) ^ (-θ))) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hu
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu'
    filter_upwards [eventual_lift_eq y] with i hi
    have h := hCmp t ht (limitCutoff i) (limitCutoff_mem i) (limitPeriod i)
      (limitPeriod_ge i) (limitPeriod_lt i) y j hj
    rw [hi.1, hi.2, limitPeriod_real, limitCutoff, ← Real.rpow_neg_eq_inv_rpow] at h
    simpa only [Real.norm_eq_abs, limitCutoff] using h
  constructor
  · intro j hj
    exact measurable_of_tendsto_metrizable
      (fun i => hAm (limitCutoff i) (limitCutoff_mem i) (limitPeriod i)
        (limitPeriod_ge i) (limitPeriod_lt i) j hj)
      (tendsto_pi_nhds.mpr fun z => hconv j hj z.1 z.1.property z.2)
  · intro q D hA j hj t ht y
    apply le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hconv j hj t ht y))
    filter_upwards [eventual_lift_eq y] with i hi
    simpa only [Function.comp_apply, hi.2] using
      hA j hj t ht y (limitCutoff i) (limitCutoff_mem i) (limitPeriod i)
        (limitPeriod_ge i) (limitPeriod_lt i)

/-- Set a coefficient to zero outside the time strip to obtain a function
measurable on the ambient product space. -/
public theorem measurable_time_indicator (f : ℝ × Plane → ℝ)
    (hf : Measurable (fun z : Icc (0 : ℝ) 1 × Plane => f (z.1, z.2))) :
    Measurable ((Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)).indicator f) := by
  let S := Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  apply measurable_of_restrict_of_restrict_compl hS
  · change Measurable (S.domRestrict (S.indicator f))
    let e (z : S) : Icc (0 : ℝ) 1 × Plane := (⟨z.1.1, z.2.1⟩, z.1.2)
    have he : Measurable e :=
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have hh : S.domRestrict (S.indicator f) = (fun z : Icc (0 : ℝ) 1 × Plane => f (z.1, z.2)) ∘ e := by
      funext z
      exact indicator_of_mem z.property _
    rw [hh]
    exact hf.comp he
  · change Measurable (Sᶜ.domRestrict (S.indicator f))
    have hh : Sᶜ.domRestrict (S.indicator f) = fun _ => 0 := by
      funext z
      exact indicator_of_notMem z.property _
    rw [hh]
    exact measurable_const

end KPZ.CovarianceExpansion
