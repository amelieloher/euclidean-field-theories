module

public import SigmaModel.Defs.FieldLimit.Samples
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability of the spin and Gaussian samples for FieldFDD (L8170–L8176). -/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel.FieldFDDProof

private theorem measurable_site (R : ℕ) (r : ℝ) : Measurable (rescaledSite R r) := by
  have hf (i : Fin 2) : Measurable fun x : E2 => ((⌊r * x i⌋ : ℤ) : ZMod R) :=
    (measurable_of_countable fun k : ℤ => (k : ZMod R)).comp
      (Int.measurable_floor.comp (by fun_prop))
  exact (hf 0).prodMk (hf 1)

/-- The rescaled spin read is jointly measurable in the sample and spatial variables. -/
theorem measurable_rescaledField {n R : ℕ} [NeZero R]
    {Ω : Type*} [MeasurableSpace Ω] (β r B t : ℝ)
    (q : ℝ≥0 → Ω → Config (Site R R) n)
    (hq : Measurable (q (t * r ^ 2 / β).toNNReal)) :
    Measurable (fun p : Ω × E2 => rescaledField β r B (fun u => q u p.1) t p.2) := by
  have he : Measurable (fun p : Ω × Site R R =>
      (q (t * r ^ 2 / β).toNNReal p.1 p.2 : Amb n)) :=
    measurable_from_prod_countable_left fun s =>
      measurable_subtype_coe.comp ((measurable_pi_apply s).comp hq)
  have hp : Measurable (fun p : Ω × E2 => (p.1, rescaledSite R r p.2)) :=
    measurable_fst.prodMk ((measurable_site R r).comp measurable_snd)
  exact (he.comp hp).const_smul (Real.sqrt (β / mobilityScale n β B))

/-- The anchor integral of a measurable profile is a measurable random variable. -/
theorem measurable_anchor {n R : ℕ} [NeZero R]
    {Ω : Type*} [MeasurableSpace Ω] (β r B : ℝ) {h : E2 → ℝ} (hh : Measurable h)
    (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : ∀ t, Measurable (q t)) :
    Measurable (fun o => anchor β r B h (fun u => q u o)) := by
  have hm := (hh.comp measurable_snd).smul (measurable_rescaledField β r B 0 q (hq _))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The two components of the microscopic finite-dimensional observable are measurable. -/
theorem measurable_spin_pair {n R J : ℕ} [NeZero R]
    {Ω : Type*} [MeasurableSpace Ω] (β r B : ℝ) {h : E2 → ℝ}
    {f : Fin J → E2 → ℝ} (τ : Fin J → ℝ) (hh : Measurable h)
    (hf : ∀ i, Measurable (f i)) (q : ℝ≥0 → Ω → Config (Site R R) n)
    (hq : ∀ t, Measurable (q t)) :
    Measurable (fun o => (anchorDir β r B h (fun u => q u o),
      fieldSpinSamples β r B h f τ (fun u => q u o))) := by
  have ha := measurable_anchor β r B hh q hq
  have hd : Measurable (fun o => anchorDir β r B h (fun u => q u o)) := ha.norm.inv.smul ha
  refine hd.prodMk ((WithLp.measurable_toLp 2 (Fin J × Fin n → ℝ)).comp ?_)
  apply measurable_pi_iff.mpr
  intro ij
  have hm := (measurable_rescaledField β r B (τ ij.1) q (hq _)).sub
    (ha.comp (measurable_fst : Measurable (Prod.fst : Ω × E2 → Ω)))
  have hv := ((hf ij.1).comp measurable_snd).smul hm
  have hi : Measurable (fun o => fieldAnchoredValue β r B h (f ij.1)
      (fun u => q u o) (τ ij.1)) := hv.stronglyMeasurable.integral_prod_right'.measurable
  exact (PiLp.continuous_apply 2 _ ij.2).measurable.comp hi

/-- The Gaussian sample pair is measurable whenever every noise test is square integrable. -/
theorem measurable_limit_pair {n J : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    (hd : IsLimitData P E W) (h : E2 → ℝ) (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ)
    (hk : ∀ i, MemLp (limitKernel h (τ i) (f i)) 2 volume) :
    Measurable (fun o => (E o, fieldLimitSamples E W h f τ o)) := by
  refine hd.measurable_dir.prodMk
    ((WithLp.measurable_toLp 2 (Fin J × Fin n → ℝ)).comp ?_)
  apply measurable_pi_iff.mpr
  intro ij
  have hw := hd.measurable_noise _ (hk ij.1)
  have he := hd.measurable_dir
  have hv : Measurable (limitField E W h (τ ij.1) (f ij.1)) := by
    unfold limitField
    have hi : Measurable (fun o => inner ℝ (E o) (W (limitKernel h (τ ij.1) (f ij.1)) o)) :=
      (continuous_inner : Continuous (fun p : Amb n × Amb n => inner ℝ p.1 p.2)).measurable.comp
        (he.prodMk hw)
    exact (hw.sub (hi.smul he)).const_smul (Real.sqrt 2)
  exact (PiLp.continuous_apply 2 _ ij.2).measurable.comp hv

end SigmaModel.FieldFDDProof
