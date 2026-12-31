module

public import KPZ.Defs.Products
public import KPZ.Proofs.Foundations.Law.Approx
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity

/-!
# The bridge integral of the weight is a function of countably many values of the noise

For a measurable bounded active set `J` the mass `∫ 𝒲_J(X) bridge(dX)` equals, almost surely,
`massFun (ξ(h n))ₙ`, where `h` is a fixed dense sequence of `H` and `massFun` is a measurable
functional on `ℝ^ℕ` that does not involve the noise (it is built with a `limsup`). Hence the law of
the mass is determined by the law of the sequence `(ξ(h n))ₙ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Foundations.Law

/-- The functional of the values `z n = ξ(h n)` that represents the bridge mass. -/
noncomputable def massFun (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (J : Set ℝ) (s t : ℝ) (x y : Plane)
    (z : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, limsup (fun k => ENNReal.ofReal (Real.exp (z (sel (pathProfile η d v l J) k X) -
    pairPotential η d v 0 * (volume J).toReal / 2))) atTop ∂bridge s t x y

theorem measurable_massFun (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {J : Set ℝ} (hJ : MeasurableSet J) (hb : volume J < ⊤) (s t : ℝ) (x y : Plane) :
    Measurable (massFun η d v l J s t x y) := by
  have hc : Measurable (pathProfile η d v l J) :=
    (Profile.continuous_profile η hd hv hl hJ hb).measurable
  have hev : Measurable fun q : (ℕ → ℝ) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have hf : Measurable fun p : (ℕ → ℝ) × Path => limsup (fun k => ENNReal.ofReal
      (Real.exp (p.1 (sel (pathProfile η d v l J) k p.2) -
        pairPotential η d v 0 * (volume J).toReal / 2))) atTop := by
    refine Measurable.limsup fun k => ENNReal.measurable_ofReal.comp (Measurable.exp ?_)
    exact (hev.comp (measurable_fst.prodMk
      ((measurable_sel hc k).comp measurable_snd))).sub_const _
  exact hf.lintegral_prod_right' (ν := bridge s t x y)

/-- **The mass is a function of the values at the dense sequence.** -/
theorem ae_mass_eq_massFun (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {J : Set ℝ} (hJ : MeasurableSet J) (hb : volume J < ⊤) (s t : ℝ) (x y : Plane)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) :
    ∀ᵐ ω ∂P, ∫⁻ X, ENNReal.ofReal (weight η d v ξ J X ω) ∂bridge s t x y =
      massFun η d v l J s t x y (fun n => ξ (dense l n) ω) := by
  have hc : Measurable (pathProfile η d v l J) :=
    (Profile.continuous_profile η hd hv hl hJ hb).measurable
  filter_upwards [ae_tendsto_sel hξ (bridge s t x y) hc] with ω hω
  unfold massFun
  refine lintegral_congr_ae ?_
  filter_upwards [hω] with X hX
  have h1 : Tendsto (fun k => ENNReal.ofReal (Real.exp (ξ (dense l (sel (pathProfile η d v l J) k X)) ω -
      pairPotential η d v 0 * (volume J).toReal / 2))) atTop
      (nhds (ENNReal.ofReal (weight η d v ξ J X ω))) := by
    unfold weight
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (hX.sub_const _))
  exact h1.limsup_eq.symm

end KPZ.Foundations.Law
