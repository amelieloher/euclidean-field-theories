module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Brillouin zone and the unit torus

The bridge between `brillouinZone = [-π,π]³ ⊂ ℝ³` with Lebesgue measure and Mathlib's `UnitAddTorus (Fin 3) = (ℝ/ℤ)³` with Haar measure (a probability measure):

* `momentumQuotient p = p/(2π) mod 1`, which identifies the functions on `ℝ³` with the period `2π` in every coordinate with the functions on the unit torus;
* `map_momentumQuotient`: it sends Lebesgue measure on the zone to `(2π)³` times Haar measure;
* `setIntegral_brillouinZone_comp`, `integrableOn_brillouinZone_comp_iff`: integrals and integrability;
* `mFourier_momentumQuotient`: Mathlib's monomials are the functions `e^{ip·x}`;
* `pi_haarAddCircle_eq_volume`, `mFourierCoeff_eq_setIntegral`: the file `Mathlib/Analysis/Fourier/AddCircleMulti.lean` integrates against the product of the
  normalised Haar measures (declared in that file only); this is the global `volume` of the unit torus, and its Fourier coefficients are integrals over the zone;
* `momentumQuotient_surjective`, `momentumQuotient_eq_iff`, `isOpenQuotientMap_momentumQuotient`, `exists_continuous_lift`: continuous periodic functions descend to continuous functions on the torus;
* elementary facts: the zone is compact, measurable, symmetric, of volume `(2π)³`.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Fourier

/-! ### The quotient map -/

/-- The point `p/(2π) mod 1` of the unit torus. -/
@[expose] noncomputable def momentumQuotient (p : Space) : UnitAddTorus (Fin 3) :=
  fun i => ((p i / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem continuous_momentumQuotient : Continuous momentumQuotient :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp ((PiLp.continuous_apply 2 _ i).div_const _)

theorem measurable_momentumQuotient : Measurable momentumQuotient := continuous_momentumQuotient.measurable

/-- Mathlib's monomial of index `x` is `e^{ip·x}`. -/
theorem mFourier_momentumQuotient (x : Site) (p : Space) :
    mFourier x (momentumQuotient p) = Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
  simp only [mFourier, ContinuousMap.coe_mk, momentumQuotient, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [momentumDot]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The multiples of `2π` are invisible on the torus. -/
theorem momentumQuotient_add_period (p : Space) (z : Site) :
    momentumQuotient (p + (2 * Real.pi) • siteToSpace z) = momentumQuotient p := by
  funext i
  have h : (p + (2 * Real.pi) • siteToSpace z) i / (2 * Real.pi) = p i / (2 * Real.pi) + z i := by
    have : (p + (2 * Real.pi) • siteToSpace z) i = p i + 2 * Real.pi * z i := by simp [siteToSpace]
    rw [this]
    field_simp
  simp only [momentumQuotient, h, AddCircle.coe_add]
  have hz : (((z i : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨z i, by simp⟩
  rw [hz, add_zero]

/-- Two momenta have the same image if and only if they differ by a multiple of `2π` in every coordinate. -/
theorem momentumQuotient_eq_iff (p q : Space) :
    momentumQuotient p = momentumQuotient q ↔ ∃ z : Site, p = q + (2 * Real.pi) • siteToSpace z := by
  constructor
  · intro h
    have hi (i : Fin 3) : ∃ n : ℤ, p i = q i + 2 * Real.pi * n := by
      have h1 := congrFun h i
      simp only [momentumQuotient] at h1
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
      obtain ⟨n, hn⟩ := h1
      refine ⟨n, ?_⟩
      have hn' : (n : ℝ) = p i / (2 * Real.pi) - q i / (2 * Real.pi) := by simpa using hn
      rw [hn']
      field_simp
      ring
    choose z hz using hi
    refine ⟨z, ?_⟩
    ext i
    simpa [siteToSpace] using hz i
  · rintro ⟨z, rfl⟩
    exact momentumQuotient_add_period q z

/-- The quotient map from the momenta to the unit torus is open. -/
theorem isOpenQuotientMap_momentumQuotient : IsOpenQuotientMap momentumQuotient := by
  have h1 : IsOpenQuotientMap (fun (x : Fin 3 → ℝ) i => ((x i : ℝ) : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  let e : Space ≃ₜ (Fin 3 → ℝ) := (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).trans
    (Homeomorph.piCongrRight fun _ => Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  exact h1.comp e.isOpenQuotientMap

theorem momentumQuotient_surjective : Function.Surjective momentumQuotient :=
  isOpenQuotientMap_momentumQuotient.surjective

/-- A continuous function with the period `2π` in every coordinate is a continuous function on the unit torus. -/
theorem exists_continuous_lift {E : Type*} [TopologicalSpace E] {f : Space → E} (hf : Continuous f)
    (hper : ∀ (p : Space) (z : Site), f (p + (2 * Real.pi) • siteToSpace z) = f p) :
    ∃ g : C(UnitAddTorus (Fin 3), E), ∀ p, g (momentumQuotient p) = f p := by
  have hq := isOpenQuotientMap_momentumQuotient.isQuotientMap
  have hfac : Function.FactorsThrough f momentumQuotient := by
    intro p q h
    obtain ⟨z, rfl⟩ := (momentumQuotient_eq_iff p q).mp h
    exact hper q z
  let q : C(Space, UnitAddTorus (Fin 3)) := ⟨momentumQuotient, continuous_momentumQuotient⟩
  have hq' : Topology.IsQuotientMap q := hq
  exact ⟨hq'.lift ⟨f, hf⟩ hfac, fun p => ContinuousMap.congr_fun (hq'.lift_comp ⟨f, hf⟩ hfac) p⟩

/-! ### The zone -/

theorem brillouinZone_eq_preimage :
    brillouinZone = WithLp.ofLp ⁻¹' Icc (fun _ : Fin 3 => -Real.pi) (fun _ => Real.pi) := by
  ext p
  simp only [brillouinZone, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and]

theorem isCompact_brillouinZone : IsCompact brillouinZone := by
  rw [brillouinZone_eq_preimage]
  exact (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).isCompact_preimage.mpr isCompact_Icc

theorem measurableSet_brillouinZone : MeasurableSet brillouinZone := isCompact_brillouinZone.measurableSet

theorem neg_mem_brillouinZone {p : Space} : -p ∈ brillouinZone ↔ p ∈ brillouinZone := by
  simp only [brillouinZone, mem_ofPred_eq, mem_Icc, PiLp.neg_apply, neg_le_neg_iff]
  exact forall_congr' fun k => ⟨fun h => ⟨by linarith [h.2], h.1⟩, fun h => ⟨h.2, by linarith [h.1]⟩⟩

/-! ### The measures -/

private def halfCube : Set (Fin 3 → ℝ) := Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2)

private theorem halfCube_rescale_preimage :
    (fun p : Fin 3 → ℝ => (2 * Real.pi)⁻¹ • p) ⁻¹' halfCube = Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
  ext p
  have hp := Real.pi_pos
  change ((∀ i, -(1 / 2 : ℝ) ≤ (2 * Real.pi)⁻¹ * p i) ∧ (∀ i, (2 * Real.pi)⁻¹ * p i ≤ 1 / 2)) ↔
      ((∀ i, -Real.pi ≤ p i) ∧ (∀ i, p i ≤ Real.pi))
  simp_rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2 * Real.pi),
    div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
  have he : -(1 / 2 : ℝ) * (2 * Real.pi) = -Real.pi := by ring
  have he' : (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi := by ring
  rw [he, he']

private theorem subCube_map :
    ((volume : Measure (Fin 3 → ℝ)).restrict (Icc (fun _ => -Real.pi) (fun _ => Real.pi))).map
      (fun p => (2 * Real.pi)⁻¹ • p) = ENNReal.ofReal ((2 * Real.pi) ^ 3) • volume.restrict halfCube := by
  let a := (2 * Real.pi)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hm : Measurable (fun p : Fin 3 → ℝ => a • p) := measurable_const_smul a
  ext S hS
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), Measure.smul_apply,
    Measure.restrict_apply hS, smul_eq_mul, ← halfCube_rescale_preimage, ← preimage_inter]
  have h := Measure.addHaar_preimage_smul (volume : Measure (Fin 3 → ℝ)) ha.ne' (S ∩ halfCube)
  simpa only [a, Module.finrank_fin_fun, inv_pow, inv_inv,
    abs_of_pos (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) 3)] using h

private theorem unitCube_map :
    ((volume : Measure (Fin 3 → ℝ)).restrict halfCube).map (fun p => fun i => (p i : UnitAddCircle)) =
      (volume : Measure (UnitAddTorus (Fin 3))) := by
  let c : Fin 3 → ℝ := fun _ => -(1 / 2 : ℝ)
  let d : Fin 3 → ℝ := fun _ => 1 / 2
  have hcd (i : Fin 3) : c i + 1 = d i := by norm_num [c, d]
  have hbox : volume.restrict halfCube = Measure.pi (fun i => (volume : Measure ℝ).restrict
      (Ioc (c i) (c i + 1))) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi]
    apply Measure.restrict_congr_set
    simp_rw [hcd]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc (f := c) (g := d) (μ := fun _ => volume)).symm
  rw [hbox]
  exact (measurePreserving_pi _ _ (fun i => AddCircle.measurePreserving_mk 1 (c i))).map_eq

/-- **The bridge.** The quotient map sends Lebesgue measure on the Brillouin zone to `(2π)³` times the Haar probability measure of the unit torus. -/
theorem map_momentumQuotient :
    (volume.restrict brillouinZone).map momentumQuotient =
      ENNReal.ofReal ((2 * Real.pi) ^ 3) • (volume : Measure (UnitAddTorus (Fin 3))) := by
  let f (p : Fin 3 → ℝ) := (2 * Real.pi)⁻¹ • p
  let h (p : Fin 3 → ℝ) : UnitAddTorus (Fin 3) := fun i => p i
  have hf : Measurable f := measurable_const_smul _
  have hh : Measurable h := Measurable.of_eval fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have he : momentumQuotient = h ∘ f ∘ WithLp.ofLp := by
    funext p i
    change ((p i / (2 * Real.pi) : ℝ) : UnitAddCircle) = (((2 * Real.pi)⁻¹ * p i : ℝ) : UnitAddCircle)
    rw [div_eq_inv_mul]
  have hlp := (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage
    (measurableSet_Icc (a := fun _ : Fin 3 => -Real.pi) (b := fun _ => Real.pi))
  rw [he, brillouinZone_eq_preimage, ← Function.comp_assoc, ← Measure.map_map (hh.comp hf) hlp.measurable, hlp.map_eq,
    ← Measure.map_map hh hf, subCube_map, Measure.map_smul _ hh.aemeasurable, unitCube_map]

/-- The product of the normalised Haar measures, the measure in Mathlib's `mFourierCoeff`, is the global `volume` of the unit torus. -/
theorem pi_haarAddCircle_eq_volume :
    Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle)) = (volume : Measure (UnitAddTorus (Fin 3))) := by
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  rw [volume_pi, h]

/-- The volume of the unit torus is `1`. -/
theorem isProbabilityMeasure_unitTorus : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 3))) := by
  rw [← pi_haarAddCircle_eq_volume]; infer_instance

/-- The volume of the Brillouin zone is `(2π)³`. -/
theorem volume_brillouinZone : volume brillouinZone = ENNReal.ofReal ((2 * Real.pi) ^ 3) := by
  have := isProbabilityMeasure_unitTorus
  have h := congrArg (fun μ => μ univ) map_momentumQuotient
  simpa [Measure.map_apply measurable_momentumQuotient MeasurableSet.univ] using h

/-- Integrals over the zone of functions on the unit torus. No integrability is needed. -/
theorem setIntegral_brillouinZone_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : UnitAddTorus (Fin 3) → E}
    (hg : AEStronglyMeasurable g volume) :
    ∫ p in brillouinZone, g (momentumQuotient p) = (2 * Real.pi) ^ 3 • ∫ t, g t := by
  have hg' : AEStronglyMeasurable g ((volume.restrict brillouinZone).map momentumQuotient) := by
    rw [map_momentumQuotient]; exact hg.smul_measure _
  rw [← integral_map measurable_momentumQuotient.aemeasurable hg', map_momentumQuotient, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

/-- Integrability over the zone of functions on the unit torus. -/
theorem integrableOn_brillouinZone_comp_iff {E : Type*} [NormedAddCommGroup E] {g : UnitAddTorus (Fin 3) → E}
    (hg : AEStronglyMeasurable g volume) :
    IntegrableOn (fun p => g (momentumQuotient p)) brillouinZone ↔ Integrable g := by
  have hg' : AEStronglyMeasurable g ((volume.restrict brillouinZone).map momentumQuotient) := by
    rw [map_momentumQuotient]; exact hg.smul_measure _
  have h := integrable_map_measure hg' measurable_momentumQuotient.aemeasurable
  rw [map_momentumQuotient, integrable_smul_measure (by simp; positivity) ENNReal.ofReal_ne_top] at h
  exact h.symm

/-- The reflection `p ↦ -p` preserves integrals over the zone. -/
theorem setIntegral_brillouinZone_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space → E) :
    ∫ p in brillouinZone, f (-p) = ∫ p in brillouinZone, f p := by
  rw [← integral_indicator measurableSet_brillouinZone, ← integral_indicator measurableSet_brillouinZone,
    ← integral_neg_eq_self (brillouinZone.indicator f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change _ = brillouinZone.indicator f (-p)
  by_cases hp : p ∈ brillouinZone
  · rw [indicator_of_mem hp, indicator_of_mem (neg_mem_brillouinZone.mpr hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (mt neg_mem_brillouinZone.mp hp)]

/-- Orthogonality of the characters: `∫_{[-π,π]³} e^{ip·x} dp = (2π)³` for `x = 0`, and `0` otherwise. -/
theorem setIntegral_brillouinZone_exp (x : Site) :
    ∫ p in brillouinZone, Complex.exp ((momentumDot p x : ℂ) * Complex.I) = if x = 0 then (2 * Real.pi : ℂ) ^ 3 else 0 := by
  simp_rw [← mFourier_momentumQuotient]
  rw [setIntegral_brillouinZone_comp (mFourier x).continuous.aestronglyMeasurable]
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 3)) 0 x
  simp only [ContinuousMap.inner_toLp, ← mFourier_neg, ← mFourier_add, neg_zero, add_zero] at h
  rw [← pi_haarAddCircle_eq_volume]
  refine (congrArg (fun w : ℂ => (2 * Real.pi) ^ 3 • w) h).trans ?_
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, Ne.symm hx]

/-- Mathlib's Fourier coefficient of index `x` is `(2π)⁻³ ∫_{[-π,π]³} f(p) e^{-ip·x} dp`. -/
theorem mFourierCoeff_eq_setIntegral {f : UnitAddTorus (Fin 3) → ℂ} (hf : AEStronglyMeasurable f volume) (x : Site) :
    mFourierCoeff f x = ((2 * Real.pi : ℂ)⁻¹) ^ 3 *
      ∫ p in brillouinZone, f (momentumQuotient p) * Complex.exp ((momentumDot p (-x) : ℂ) * Complex.I) := by
  have h : mFourierCoeff f x = ∫ t, f t * mFourier (-x) t := by
    rw [← pi_haarAddCircle_eq_volume]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm _ _)
  simp_rw [← mFourier_momentumQuotient]
  rw [h, setIntegral_brillouinZone_comp (g := fun t => f t * mFourier (-x) t)
    (hf.mul (mFourier (-x)).continuous.aestronglyMeasurable), Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

end Phi44Eps.Proofs.Fourier
