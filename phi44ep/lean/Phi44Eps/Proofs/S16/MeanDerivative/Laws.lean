module

public import Phi44Eps.Statements.S16.DiffusionFacts
public import Mathlib.MeasureTheory.Measure.Tilted
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Density
import Phi44Eps.Proofs.S16.Laws.Joint
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# The laws at two observations

Paper `paper/phi44eps.tex`, e.obs.law (line 6030) and e.obs.deriv (line 6225). For a finite length `R > s₀` the law of `(φ,η)` at the observation `h + k` has, with respect to the law at `h`, a density proportional to
`exp⟨(θΣ_R)⁻¹k, η⟩` (`fieldEtaLaw_add`): this holds for the law of `η` by its density, and the law of `φ` given `η` does not depend on `h`. The law of the spins at `h + k` has a density proportional to `e^{⟨k,φ⟩}`
(`spinLaw_add`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.MeanDeriv

/-- A probability law with a density `c e^f` is a tilted law. -/
private theorem eq_tilted {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} (hν : IsProbabilityMeasure ν) {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (h : ν = μ.withDensity fun x => .ofReal (c * Real.exp (f x))) : ν = μ.tilted f := by
  have hm : Measurable fun x => c * Real.exp (f x) := hf.exp.const_mul c
  have h0 (x : Ω) : 0 ≤ c * Real.exp (f x) := mul_nonneg hc.le (Real.exp_pos _).le
  have h1 : ∫⁻ x, .ofReal (c * Real.exp (f x)) ∂μ = 1 := by
    have h2 := hν.measure_univ
    rwa [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  have h3 : c * ∫ x, Real.exp (f x) ∂μ = 1 := by
    rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm.aestronglyMeasurable, h1, ENNReal.toReal_one]
  rw [h, Measure.tilted]
  congr 1
  funext x
  rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left h3, mul_comm]

variable {M : ObsModel}

theorem isBase_ofReal (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) (h : M.Fld) : M.IsBase (.ofReal s) h := by
  have h0 := hM.s₀_pos.trans hs
  exact ⟨⟨ENNReal.ofReal_pos.2 h0, fun h1 => absurd h1 ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff h0).2 hs⟩

theorem posDef_mobility (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) : (M.θ • M.mobility R).PosDef :=
  (ObsForm.mobility_posDef hM hb).smul (ObsForm.θ_pos hM)

/-- The law of the spins at `h + k`. -/
theorem spinLaw_add (hM : M.IsAdmissible) (R : ℝ≥0∞) (h k : M.Fld) : M.spinLaw R (h + k) = (M.spinLaw R h).tilted fun φ => ((1 : M.Mat) *ᵥ k) ⬝ᵥ φ := by
  rw [Matrix.one_mulVec]
  exact Sources.ferroLaw_add_source hM.param.1 _ _ h k

/-- The law of `η` at `h + k` has an exponential density with respect to the law at `h`. -/
private theorem etaLaw_add (hM : M.IsAdmissible) {R : ℝ≥0∞} {h k : M.Fld} (hb : M.IsBase R h) (hb' : M.IsBase R (h + k)) :
    ∃ c : ℝ, 0 < c ∧ M.etaLaw R (h + k) = (M.etaLaw R h).withDensity fun η => .ofReal (c * Real.exp (((M.θ • M.mobility R)⁻¹ *ᵥ k) ⬝ᵥ η)) := by
  obtain ⟨hZ, hZ₀, c, hc, e⟩ := obsEtaDensity M hM R h hb
  obtain ⟨-, -, c', hc', e'⟩ := obsEtaDensity M hM R (h + k) hb'
  set A : M.Mat := (M.θ • M.mobility R)⁻¹ with hA
  have hAt : Aᵀ = A := by simpa using (posDef_mobility hM hb).inv.isHermitian.eq
  have hs (v w : M.Fld) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt, dotProduct_comm]
  have hZm := hZ.continuous.measurable
  refine ⟨c' / c * Real.exp (-(h ⬝ᵥ (A *ᵥ k)) - 1 / 2 * (k ⬝ᵥ (A *ᵥ k))), mul_pos (div_pos hc' hc) (Real.exp_pos _), ?_⟩
  rw [e', e, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext η
  have h1 : 0 ≤ c * (torusZ M.N M.ε M.g M.lam M.s₀ η * Real.exp (-(1 / 2 * ((η - h) ⬝ᵥ (A *ᵥ (η - h)))))) := (mul_pos hc (mul_pos (hZ₀ η) (Real.exp_pos _))).le
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul h1]
  congr 1
  have h2 : -(1 / 2 * ((η - (h + k)) ⬝ᵥ (A *ᵥ (η - (h + k))))) =
      -(1 / 2 * ((η - h) ⬝ᵥ (A *ᵥ (η - h)))) + (-(h ⬝ᵥ (A *ᵥ k)) - 1 / 2 * (k ⬝ᵥ (A *ᵥ k))) + (A *ᵥ k) ⬝ᵥ η := by
    rw [← sub_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs k (η - h), dotProduct_comm (A *ᵥ k) η, sub_dotProduct η h (A *ᵥ k)]
    ring
  rw [h2, Real.exp_add, Real.exp_add]
  field_simp

/-- The mean of a function of `(φ,η)`: first the law of `η`, then the law `E_{s₀,η}` of the spins. -/
private theorem pairLaw_swap (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) :
    (M.fieldEtaLaw R h).map Prod.swap = M.etaLaw R h ⊗ₘ Chain.fieldKernel M.N M.ε M.g M.lam M.s₀ :=
  Chain.pairLaw_swap hM.ε_nonneg hM.ε_le hM.param.1 M.lam ⟨hM.s₀_pos, hb.lt.le⟩ h

theorem isProbabilityMeasure_fieldEtaLaw (hM : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) : IsProbabilityMeasure (M.fieldEtaLaw R h) :=
  ObsLaws.isProbabilityMeasure_pairLaw hM.param.1 M.s₀ R h

theorem isProbabilityMeasure_spinLaw (hM : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) : IsProbabilityMeasure (M.spinLaw R h) :=
  ObsLaws.isProbabilityMeasure_cutLawTop hM.param.1 R h

/-- **The law of `(φ,η)` at `h + k`.** -/
theorem fieldEtaLaw_add (hM : M.IsAdmissible) {R : ℝ≥0∞} {h k : M.Fld} (hb : M.IsBase R h) (hb' : M.IsBase R (h + k)) :
    M.fieldEtaLaw R (h + k) = (M.fieldEtaLaw R h).tilted fun p => ((M.θ • M.mobility R)⁻¹ *ᵥ k) ⬝ᵥ p.2 := by
  obtain ⟨c, hc, e⟩ := etaLaw_add hM hb hb'
  have hK := Chain.isMarkovKernel_fieldKernel (N := M.N) M.ε hM.param.1 M.lam M.s₀
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM R h
  have hd : Measurable fun η : M.Fld => ENNReal.ofReal (c * Real.exp (((M.θ • M.mobility R)⁻¹ *ᵥ k) ⬝ᵥ η)) := by fun_prop
  refine eq_tilted (isProbabilityMeasure_fieldEtaLaw hM R _) (by fun_prop) hc (Measure.ext_of_lintegral _ fun f hf => ?_)
  have hs (μ : Measure (M.Fld × M.Fld)) {u : M.Fld × M.Fld → ℝ≥0∞} (hu : Measurable u) : ∫⁻ p, u p ∂μ = ∫⁻ p, u p.swap ∂μ.map Prod.swap :=
    (lintegral_map (hu.comp measurable_swap) measurable_swap).symm
  have hd' : Measurable fun p : M.Fld × M.Fld => ENNReal.ofReal (c * Real.exp (((M.θ • M.mobility R)⁻¹ *ᵥ k) ⬝ᵥ p.2)) := hd.comp measurable_snd
  rw [lintegral_withDensity_eq_lintegral_mul _ hd' hf, hs _ hf, hs _ (hd'.mul hf), pairLaw_swap hM hb, pairLaw_swap hM hb', e, Measure.withDensity_compProd hd]
  exact lintegral_withDensity_eq_lintegral_mul _ (hd.comp measurable_fst) (hf.comp measurable_swap)

/-- The mean of an integrable function of `(φ,η)` as an iterated integral. -/
theorem integral_fieldEtaLaw (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {f : M.Fld × M.Fld → ℝ} (hf : Integrable f (M.fieldEtaLaw R h)) :
    ∫ p, f p ∂M.fieldEtaLaw R h = ∫ η, ∫ φ, f (φ, η) ∂torusCutLaw M.N M.ε M.g M.lam M.s₀ η ∂M.etaLaw R h := by
  have hK := Chain.isMarkovKernel_fieldKernel (N := M.N) M.ε hM.param.1 M.lam M.s₀
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM R h
  let e : M.Fld × M.Fld ≃ᵐ M.Fld × M.Fld := MeasurableEquiv.prodComm
  have h1 : ∫ p, f p.swap ∂(M.fieldEtaLaw R h).map Prod.swap = ∫ p, f p ∂M.fieldEtaLaw R h := integral_map_equiv e fun p => f p.swap
  have h2 : Integrable (fun p : M.Fld × M.Fld => f p.swap) ((M.fieldEtaLaw R h).map Prod.swap) := (integrable_map_equiv e fun p => f p.swap).2 hf
  rw [← h1]
  rw [pairLaw_swap hM hb] at h2 ⊢
  exact Measure.integral_compProd h2

theorem map_snd_fieldEtaLaw (M : ObsModel) (R : ℝ≥0∞) (h : M.Fld) : (M.fieldEtaLaw R h).map Prod.snd = M.etaLaw R h := rfl

theorem map_fst_fieldEtaLaw (hM : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) : (M.fieldEtaLaw R h).map Prod.fst = M.spinLaw R h := by
  have h1 := isProbabilityMeasure_spinLaw hM R h
  have h2 := ObsEnergy.isGaussian_centredGaussian (torusWindowMatrix M.N M.ε M.s₀ R)
  change (((M.spinLaw R h).prod (centredGaussian (torusWindowMatrix M.N M.ε M.s₀ R))).map _).map Prod.fst = _
  rw [Measure.map_map measurable_fst (by fun_prop)]
  change ((M.spinLaw R h).prod (centredGaussian (torusWindowMatrix M.N M.ε M.s₀ R))).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

end Phi44Eps.Proofs.MeanDeriv
