module

public import Phi44Eps.Defs.Core.Ferromagnet
public import Mathlib.MeasureTheory.Measure.Tilted
import Phi44Eps.Proofs.Foundations.FerroContinuity.DoubleWell
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The law of one spin is continuous in its parameters, up to the Ising model

Paper `paper/phi44eps.tex`, lines 1041–1043. `oneSpin g b a` is the probability measure proportional to `exp(as²/2) singleSpin g b (ds)`. For `g = ∞` it is the uniform law on `±√b`, for every `a`.

* `integral_singleSpin`: the integral as one over the Lebesgue measure, for `g < ∞`;
* `tendsto_oneSpin_finite`: the limit `g < ∞`, by dominated convergence at a point of `ℝ × ℝ`;
* `tendsto_oneSpin_top`: the limit `g = ∞`, by `tendsto_wellWeight` along the indices with `g_i < ∞` and directly along those with `g_i = ∞`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FerroContinuity

/-- The law of one spin with the diagonal entry `a`. -/
@[expose] noncomputable def oneSpin (g : ℝ≥0∞) (b a : ℝ) : Measure ℝ := (singleSpin g b).tilted fun s => a / 2 * s ^ 2

variable {F : ℝ → ℝ} {C : ℝ}

theorem integrable_exp_sq {g : ℝ≥0∞} (hg : 0 < g) (b K : ℝ) : Integrable (fun s => Real.exp (K * s ^ 2)) (singleSpin g b) := by
  refine ((integrable_exp_singleSpin hg b K).const_mul (Real.exp (-K))).congr (ae_of_all _ fun s => ?_)
  simp only [← Real.exp_add]
  ring_nf

theorem integrable_mul_exp_sq (hF : Continuous F) (hC : ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) {g : ℝ≥0∞} (hg : 0 < g) (b K : ℝ) :
    Integrable (fun s => F s * Real.exp (K * s ^ 2)) (singleSpin g b) := by
  refine ((integrable_exp_sq hg b (C + K)).const_mul C).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC s) (Real.exp_pos _).le

theorem isProbabilityMeasure_oneSpin {g : ℝ≥0∞} (hg : 0 < g) (b a : ℝ) : IsProbabilityMeasure (oneSpin g b a) := by
  have : NeZero (singleSpin g b) := ⟨singleSpin_ne_zero g b⟩
  exact isProbabilityMeasure_tilted (integrable_exp_sq hg b (a / 2))

theorem integrable_oneSpin (hF : Continuous F) (hC : ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) {g : ℝ≥0∞} (hg : 0 < g) (b a : ℝ) :
    Integrable F (oneSpin g b a) := by
  rw [oneSpin, integrable_tilted_iff (integrable_exp_sq hg b (a / 2))]
  refine (integrable_mul_exp_sq hF hC hg b (a / 2)).congr (ae_of_all _ fun s => ?_)
  simp only [smul_eq_mul, mul_comm]

theorem integral_oneSpin (F : ℝ → ℝ) (g : ℝ≥0∞) (b a : ℝ) :
    ∫ s, F s ∂oneSpin g b a = (∫ s, F s * Real.exp (a / 2 * s ^ 2) ∂singleSpin g b) / ∫ s, Real.exp (a / 2 * s ^ 2) ∂singleSpin g b := by
  rw [oneSpin, integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [smul_eq_mul]
  ring

/-- For `g < ∞` the single-spin measure has the density `exp(-gs⁴/4)`. -/
theorem integral_singleSpin {g : ℝ≥0∞} (hg : g ≠ ⊤) (b K : ℝ) (F : ℝ → ℝ) :
    ∫ s, F s * Real.exp (K * s ^ 2) ∂singleSpin g b = ∫ s, F s * Real.exp (K * s ^ 2 - g.toReal / 4 * s ^ 4) := by
  rw [singleSpin, ite_eq_right hg, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, sub_eq_add_neg, Real.exp_add]
  ring

theorem integral_oneSpin_of_ne_top (F : ℝ → ℝ) {g : ℝ≥0∞} (hg : g ≠ ⊤) (b a : ℝ) :
    ∫ s, F s ∂oneSpin g b a =
      (∫ s, F s * Real.exp (a / 2 * s ^ 2 - g.toReal / 4 * s ^ 4)) / ∫ s, Real.exp (a / 2 * s ^ 2 - g.toReal / 4 * s ^ 4) := by
  have h := integral_singleSpin hg b (a / 2) fun _ => 1
  simp only [one_mul] at h
  rw [integral_oneSpin, integral_singleSpin hg, h]

/-- For `g = ∞` the law is uniform on `±√b`. -/
theorem integral_oneSpin_top (F : ℝ → ℝ) (b a : ℝ) : ∫ s, F s ∂oneSpin ⊤ b a = (F (√b) + F (-√b)) / 2 := by
  have h : ∀ G : ℝ → ℝ, ∫ s, G s ∂singleSpin ⊤ b = G (√b) + G (-√b) := fun G => by
    rw [singleSpin_top, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  rw [integral_oneSpin, h, h, neg_sq, ← add_mul, ← two_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- The integrals against `exp(as²/2 - γs⁴/4)` are continuous in `(γ, a)` where `γ > 0`. -/
private theorem continuousAt_integral (hF : Continuous F) (hC : ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) {γ₀ : ℝ} (hγ : 0 < γ₀) (a₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ s, F s * Real.exp (p.2 / 2 * s ^ 2 - p.1 / 4 * s ^ 4)) (γ₀, a₀) := by
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (γ₀, a₀), γ₀ / 2 ≤ p.1 ∧ p.2 ≤ a₀ + 1 :=
    ((continuous_fst.tendsto (γ₀, a₀)).eventually_const_le (show γ₀ / 2 < γ₀ by linarith)).and
      ((continuous_snd.tendsto (γ₀, a₀)).eventually_le_const (show a₀ < a₀ + 1 by linarith))
  have hFa : ∀ s, |(|F s|)| ≤ C * Real.exp (C * s ^ 2) := fun s => by rw [abs_abs]; exact hC s
  refine continuousAt_of_dominated (bound := fun s => |F s| * Real.exp ((a₀ + 1) / 2 * s ^ 2 - γ₀ / 8 * s ^ 4))
    (Eventually.of_forall fun p => (by fun_prop : Continuous _).aestronglyMeasurable) ?_
    (integrable_mul_exp_quartic hF.abs hFa (by positivity) _) (ae_of_all _ fun s => by fun_prop)
  filter_upwards [h1] with p ⟨hp1, hp2⟩
  refine ae_of_all _ fun s => ?_
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg s)
  have h3 := mul_le_mul_of_nonneg_right hp1 (by positivity : 0 ≤ s ^ 4)
  linarith

variable {ι : Type*} {l : Filter ι} {gs : ι → ℝ≥0∞} {bs as : ι → ℝ}

/-- The law of one spin is continuous in `(g, a)` at `0 < g < ∞`. -/
theorem tendsto_oneSpin_finite {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {a : ℝ} (hgs : Tendsto gs l (𝓝 g)) (has : Tendsto as l (𝓝 a))
    (hF : Continuous F) (hC : ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) :
    Tendsto (fun i => ∫ s, F s ∂oneSpin (gs i) (bs i) (as i)) l (𝓝 (∫ s, F s ∂oneSpin g b a)) := by
  have hγ : 0 < g.toReal := ENNReal.toReal_pos hg.ne' ht.ne
  have hp : Tendsto (fun i => ((gs i).toReal, as i)) l (𝓝 (g.toReal, a)) := ((ENNReal.tendsto_toReal ht.ne).comp hgs).prodMk_nhds has
  have h1 := (continuousAt_integral hF hC hγ a).tendsto.comp hp
  have h2 := (continuousAt_integral (F := fun _ => 1) (C := 1) continuous_const (fun s => by simpa using sq_nonneg s) hγ a).tendsto.comp hp
  simp only [one_mul] at h2
  have h0 : 0 < ∫ s, Real.exp (a / 2 * s ^ 2 - g.toReal / 4 * s ^ 4) := integral_exp_pos (integrable_exp_quartic (by positivity) _)
  rw [integral_oneSpin_of_ne_top F ht.ne]
  refine (h1.div h2 h0.ne').congr' ?_
  filter_upwards [hgs.eventually_lt_const ht] with i hi
  simp only [integral_oneSpin_of_ne_top F hi.ne, Function.comp_apply, Pi.div_apply]

/-- In terms of `β = a/γ` the law of one spin is the normalised weight `exp(-γ(s² - β)²/4)` (line 1043). -/
private theorem integral_oneSpin_eq_well (F : ℝ → ℝ) {g : ℝ≥0∞} (hg : 0 < g) (ht : g ≠ ⊤) (b a : ℝ) :
    ∫ s, F s ∂oneSpin g b a = (∫ s, F s * wellWeight g.toReal (a / g.toReal) s) / ∫ s, wellWeight g.toReal (a / g.toReal) s := by
  have hγ : g.toReal ≠ 0 := (ENNReal.toReal_pos hg.ne' ht).ne'
  have h : ∀ s, wellWeight g.toReal (a / g.toReal) s =
      Real.exp (-(g.toReal / 4 * (a / g.toReal) ^ 2)) * Real.exp (a / 2 * s ^ 2 - g.toReal / 4 * s ^ 4) := fun s => by
    rw [wellWeight_eq, mul_div_cancel₀ a hγ]
  simp_rw [h, mul_left_comm (F _), integral_const_mul]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne', integral_oneSpin_of_ne_top F ht]

/-- The law of one spin converges to the uniform law on `±√b` as `g_i → ∞` and `a_i/g_i → b > 0` (line 1043). Indices with `g_i = ∞` are allowed; there `b_i → b`. -/
theorem tendsto_oneSpin_top {b : ℝ} (hb : 0 < b) (a : ℝ) (hgs : Tendsto gs l (𝓝 ⊤))
    (hbs : Tendsto (fun i => if gs i = ⊤ then bs i else as i / (gs i).toReal) l (𝓝 b))
    (hF : Continuous F) (hC : ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) :
    Tendsto (fun i => ∫ s, F s ∂oneSpin (gs i) (bs i) (as i)) l (𝓝 (∫ s, F s ∂oneSpin ⊤ b a)) := by
  rw [integral_oneSpin_top]
  have hsplit : l = l ⊓ 𝓟 {i | gs i = ⊤} ⊔ l ⊓ 𝓟 {i | gs i ≠ ⊤} := by
    have h : {i | gs i = ⊤} ∪ {i | gs i ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun i => em (gs i = ⊤)
    rw [← inf_sup_left, sup_principal, h, principal_univ, inf_top_eq]
  rw [hsplit]
  refine Tendsto.sup ?_ ?_
  · have he : ∀ᶠ i in l ⊓ 𝓟 {i | gs i = ⊤}, gs i = ⊤ := mem_inf_of_right (mem_principal_self _)
    have h1 : Tendsto bs (l ⊓ 𝓟 {i | gs i = ⊤}) (𝓝 b) :=
      (hbs.mono_left inf_le_left).congr' (he.mono fun i hi => ite_eq_left hi)
    have h2 : Continuous fun t : ℝ => (F (√t) + F (-√t)) / 2 := by fun_prop
    refine ((h2.tendsto b).comp h1).congr' (he.mono fun i hi => ?_)
    simp only [Function.comp_apply]
    rw [hi, integral_oneSpin_top]
  · have he : ∀ᶠ i in l ⊓ 𝓟 {i | gs i ≠ ⊤}, gs i ≠ ⊤ := mem_inf_of_right (mem_principal_self _)
    have h1 : Tendsto (fun i => as i / (gs i).toReal) (l ⊓ 𝓟 {i | gs i ≠ ⊤}) (𝓝 b) :=
      (hbs.mono_left inf_le_left).congr' (he.mono fun i hi => ite_eq_right hi)
    have hgs' := hgs.mono_left (inf_le_left : l ⊓ 𝓟 {i | gs i ≠ ⊤} ≤ l)
    have h2 : Tendsto (fun i => (gs i).toReal) (l ⊓ 𝓟 {i | gs i ≠ ⊤}) atTop := by
      refine tendsto_atTop.2 fun M => ?_
      filter_upwards [he, hgs'.eventually_const_lt (ENNReal.ofReal_lt_top (r := M))] with i hi hM
      exact (ENNReal.ofReal_le_iff_le_toReal hi).1 hM.le
    refine ((tendsto_wellWeight hF hC hb).comp (h2.prodMk h1)).congr' ?_
    filter_upwards [he, hgs'.eventually_const_lt ENNReal.zero_lt_top] with i hi h0
    rw [integral_oneSpin_eq_well F h0 hi]
    rfl

end Phi44Eps.Proofs.FerroContinuity
