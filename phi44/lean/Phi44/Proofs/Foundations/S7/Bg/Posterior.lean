module

public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.Foundations.S7.Bg.Gaussian
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.Convex.Laplacian
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-! The first-observation disintegration from the completed square at paper lines 910–914. -/

open MeasureTheory Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs

private theorem gibbs_integrable (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g) :
    Integrable (fun s : TorusField L => Real.exp (-gibbsEnergy L mass g s)) := by
  let c := (1 - mass / 2) ^ 2 / g
  let f (z : ℝ) := Real.exp (c - z ^ 2)
  have hf : Integrable f := by
    simpa only [f, sub_eq_add_neg, Real.exp_add, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp c)
  have hprod : Integrable (fun s : TorusField L => ∏ i, f (s i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ => f) (fun _ => hf)
  apply hprod.mono'
  · unfold gibbsEnergy torusGrad
    fun_prop
  · filter_upwards [] with s
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [gibbsEnergy, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hq : 0 ≤ g / 4 * (s i ^ 2 - 2 * (1 - mass / 2) / g) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hgrad : 0 ≤ ∑ j, torusGrad L s i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hquart : -mass / 2 * s i ^ 2 - g / 4 * s i ^ 4 ≤ c - s i ^ 2 := by
      dsimp [c]
      field_simp [hg.ne'] at hq ⊢
      nlinarith only [hq]
    nlinarith only [hquart, hgrad]

private theorem posterior_integrable (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g) (u : TorusField L) :
    Integrable (fun s : TorusField L =>
      Real.exp (∑ x, (-32 * (s x - u x) ^ 2 - mass / 2 * s x ^ 2 - g / 4 * s x ^ 4))) := by
  simp_rw [Real.exp_sum]
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun i s =>
    Real.exp (-32 * (s - u i) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4))
    (fun i => firstPosteriorSite_integrable mass g (u i) hg)

private theorem noise_density (L : ℕ) [NeZero L] :
    ∃ c : ℝ, 0 < c ∧ noiseLaw L =
      (volume : Measure (TorusField L)).withDensity (fun x =>
        ENNReal.ofReal (c * Real.exp (-32 * (x ⬝ᵥ ((smoothing L)⁻¹ *ᵥ x))))) := by
  have hB := (referenceMatricesPosDef L).1
  obtain ⟨c, hc, h⟩ := firstNoise_gaussian_density (hB.smul (by norm_num : 0 < (64 : ℝ)⁻¹))
  refine ⟨c, hc, h.trans ?_⟩
  have hinv : (((64 : ℝ)⁻¹) • smoothing L)⁻¹ = (64 : ℝ) • (smoothing L)⁻¹ := by
    let : Invertible ((64 : ℝ)⁻¹) := invertibleOfNonzero (by norm_num)
    rw [Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), invOf_eq_inv]
    norm_num
  rw [hinv]
  congr 1
  funext x
  rw [smul_mulVec, dotProduct_smul]
  congr 3
  ring

private theorem completed_square (L : ℕ) [NeZero L] (mass g : ℝ) (s u : TorusField L) :
    -gibbsEnergy L mass g s - 32 * ((u - smoothing L *ᵥ s) ⬝ᵥ
      ((smoothing L)⁻¹ *ᵥ (u - smoothing L *ᵥ s))) =
      -32 * (u ⬝ᵥ (((smoothing L)⁻¹ - 1) *ᵥ u)) +
        ∑ x, (-32 * (s x - u x) ^ 2 - mass / 2 * s x ^ 2 - g / 4 * s x ^ 4) := by
  let B := smoothing L
  have hB := (referenceMatricesPosDef L).1
  have hsym : Bᵀ = B := isHermitian_iff_isSymm.mp hB.isHermitian
  have hi : B⁻¹ *ᵥ (B *ᵥ s) = s := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), one_mulVec]
  have hcross : (B *ᵥ s) ⬝ᵥ (B⁻¹ *ᵥ u) = s ⬝ᵥ u := by
    rw [← dotProduct_transpose_mulVec, transpose_nonsing_inv, hsym, hi, dotProduct_comm]
  have hself : s ⬝ᵥ (B *ᵥ s) = s ⬝ᵥ s - (64 : ℝ)⁻¹ * (s ⬝ᵥ (-laplacian L *ᵥ s)) := by
    unfold B smoothing
    rw [add_mulVec, one_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      neg_mulVec, dotProduct_neg]
    ring
  have he : gibbsEnergy L mass g s =
      (s ⬝ᵥ (-laplacian L *ᵥ s)) / 2 + ∑ x, (mass / 2 * s x ^ 2 + g / 4 * s x ^ 4) := by
    rw [gibbsEnergy, convex_laplacian_energy, Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, torusGrad]
    ring
  have hs : (∑ x, (-32 * (s x - u x) ^ 2 - mass / 2 * s x ^ 2 - g / 4 * s x ^ 4)) =
      -32 * (s ⬝ᵥ s - 2 * (s ⬝ᵥ u) + u ⬝ᵥ u) -
        ∑ x, (mass / 2 * s x ^ 2 + g / 4 * s x ^ 4) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  change -gibbsEnergy L mass g s - 32 * ((u - B *ᵥ s) ⬝ᵥ (B⁻¹ *ᵥ (u - B *ᵥ s))) = _
  rw [he, hs, mulVec_sub, hi, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross,
    dotProduct_comm (B *ᵥ s) s, hself, sub_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_comm u s]
  ring

private theorem shear_density {X : Type*} [MeasurableSpace X] [AddCommGroup X] [MeasurableAdd₂ X]
    [MeasurableNeg X] (μ : Measure X) [SigmaFinite μ] [Measure.IsAddLeftInvariant μ]
    {B : X → X} (hB : Measurable B) {d : X × X → ℝ≥0∞} (hd : Measurable d) :
    ((μ.prod μ).withDensity d).map (fun p => (p.1, B p.1 + p.2)) =
      (μ.prod μ).withDensity (fun p => d (p.1, p.2 - B p.1)) := by
  let e : (X × X) ≃ᵐ (X × X) :=
    { toFun := fun p => (p.1, B p.1 + p.2)
      invFun := fun p => (p.1, p.2 - B p.1)
      left_inv := fun p => Prod.ext rfl (by simp [sub_eq_add_neg, add_comm])
      right_inv := fun p => Prod.ext rfl (by simp [sub_eq_add_neg, add_left_comm])
      measurable_toFun := measurable_fst.prodMk ((hB.comp measurable_fst).add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hB.comp measurable_fst)) }
  have he : (μ.prod μ).map e = μ.prod μ := by
    ext t ht
    rw [e.map_apply, Measure.prod_apply (e.measurable ht), Measure.prod_apply ht]
    apply lintegral_congr
    intro x
    change μ ((fun y => B x + y) ⁻¹' (Prod.mk x ⁻¹' t)) = μ (Prod.mk x ⁻¹' t)
    rw [← Measure.map_apply (f := fun y => B x + y) (measurable_const.add measurable_id)
      (measurable_prodMk_left ht)]
    rw [(measurePreserving_add_left μ (B x)).map_eq]
  change ((μ.prod μ).withDensity d).map e = (μ.prod μ).withDensity (d ∘ e.symm)
  ext t ht
  rw [e.map_apply, withDensity_apply _ (e.measurable ht), withDensity_apply _ ht]
  conv_rhs => rw [← he]
  rw [setLIntegral_map (μ := μ.prod μ) ht (hd.comp e.symm.measurable) e.measurable]
  simp only [Function.comp_apply, e.symm_apply_apply]

private theorem integrate_posterior {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] [NeZero μ] (q : X → ℝ) (P : X × X → ℝ)
    (hq : Measurable q) (hq₀ : ∀ u, 0 ≤ q u) (hP : Measurable P)
    (hi : ∀ u, Integrable (fun s => Real.exp (P (s, u))) μ)
    (J : Measure (X × X)) [IsFiniteMeasure J]
    (hJ : J = (μ.prod μ).withDensity (fun p => ENNReal.ofReal (q p.2 * Real.exp (P p))))
    (F : X × X → ℝ) (hF : Measurable F) (c : ℝ) (hc : ∀ p, |F p| ≤ c) :
    (∫ p, F p ∂J) =
      ∫ u, (∫ s, F (s, u) ∂μ.tilted (fun s => P (s, u))) ∂J.map Prod.snd := by
  let W (p : X × X) := q p.2 * Real.exp (P p)
  have hW : Measurable W := (hq.comp measurable_snd).mul (hP.exp)
  have hW₀ (p : X × X) : 0 ≤ W p := mul_nonneg (hq₀ _) (Real.exp_nonneg _)
  let Z (u : X) := ∫ s, Real.exp (P (s, u)) ∂μ
  have hZ : Measurable Z := hP.exp.stronglyMeasurable.integral_prod_left'.measurable
  let T (u : X) := ∫ s, (Real.exp (P (s, u)) / Z u) * F (s, u) ∂μ
  have hT : Measurable T :=
    (((hP.exp.div (hZ.comp measurable_snd)).mul hF).stronglyMeasurable.integral_prod_left').measurable
  have ht (u : X) : T u = ∫ s, F (s, u) ∂μ.tilted (fun s => P (s, u)) :=
    (integral_tilted _ _).symm
  have hTc (u : X) : ‖T u‖ ≤ c := by
    rw [ht]
    have := isProbabilityMeasure_tilted (hi u)
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ.tilted (fun s => P (s, u)))
        (Filter.Eventually.of_forall fun s => hc (s,u)))
  have hbounded {G : X × X → ℝ} (hG : Measurable G) (hg : ∀ p, ‖G p‖ ≤ c) :
      Integrable (fun p => W p * G p) (μ.prod μ) := by
    have hgJ := (integrable_const (μ := J) c).mono' hG.aestronglyMeasurable
      (Filter.Eventually.of_forall hg)
    rw [hJ, integrable_withDensity_iff_integrable_smul' hW.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hgJ
    simpa only [W, ENNReal.toReal_ofReal (hW₀ _), smul_eq_mul] using hgJ
  have hcalc {G : X × X → ℝ} (hG : Measurable G) (hg : ∀ p, ‖G p‖ ≤ c) :
      (∫ p, G p ∂J) = ∫ u, ∫ s, W (s,u) * G (s,u) ∂μ ∂μ := by
    rw [hJ, integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [show ∀ p, ENNReal.toReal (ENNReal.ofReal (W p)) = W p from
      fun p => ENNReal.toReal_ofReal (hW₀ p), smul_eq_mul]
    exact integral_prod_symm _ (hbounded hG hg)
  simp_rw [← ht]
  rw [integral_map measurable_snd.aemeasurable hT.aestronglyMeasurable,
    hcalc hF hc, hcalc (G := fun p => T p.2) (hT.comp measurable_snd) (fun p => hTc p.2)]
  apply integral_congr_ae
  filter_upwards [] with u
  have hz : 0 < Z u := integral_exp_pos (hi u)
  have ht' : T u = (∫ s, Real.exp (P (s,u)) * F (s,u) ∂μ) / Z u := by
    unfold T
    simp_rw [div_mul_eq_mul_div, integral_div]
  simp only [W, mul_assoc, integral_const_mul, integral_mul_const, ht']
  field_simp [hz.ne']
  rfl

public theorem firstObservationPosterior : FirstObservationPosterior.Stmt := by
  intro L _ mass g hg
  have hgibbs := gibbs_integrable L mass g hg
  have hpost := posterior_integrable L mass g hg
  refine ⟨hgibbs, hpost, ?_⟩
  intro F hF ⟨c, hc⟩
  let V := TorusField L
  let B := smoothing L
  let μ : Measure V := volume
  let E (s : V) := gibbsEnergy L mass g s
  let P (p : V × V) := ∑ x, (-32 * (p.1 x - p.2 x) ^ 2 - mass / 2 * p.1 x ^ 2 - g / 4 * p.1 x ^ 4)
  have hP : Measurable P := by unfold P; fun_prop
  let Z := ∫ s, Real.exp (-E s) ∂μ
  have hZ : 0 < Z := integral_exp_pos hgibbs
  let G := (torusGibbs L mass g).prod (noiseLaw L)
  let J := G.map fun p => (p.1, B *ᵥ p.1 + p.2)
  have hshift : Measurable (fun p : V × V => (p.1, B *ᵥ p.1 + p.2)) := by
    unfold mulVec dotProduct
    fun_prop
  have : IsProbabilityMeasure (torusGibbs L mass g) := isProbabilityMeasure_tilted hgibbs
  have : IsFiniteMeasure (noiseLaw L) := by unfold noiseLaw; infer_instance
  have : IsFiniteMeasure G := by unfold G; infer_instance
  have : IsFiniteMeasure J := Measure.isFiniteMeasure_map G _
  obtain ⟨a, ha, hnoise⟩ := noise_density L
  let q (u : V) := a / Z * Real.exp (-32 * (u ⬝ᵥ ((B⁻¹ - 1) *ᵥ u)))
  have hq : Measurable q := by unfold q dotProduct mulVec; fun_prop
  have hq₀ (u : V) : 0 ≤ q u := mul_nonneg (div_nonneg ha.le hZ.le) (Real.exp_nonneg _)
  have hJ : J = (μ.prod μ).withDensity (fun p => ENNReal.ofReal (q p.2 * Real.exp (P p))) := by
    have h₁ : Measurable (fun s => ENNReal.ofReal (Real.exp (-E s) / Z)) := by
      unfold E gibbsEnergy torusGrad
      fun_prop
    have h₂ : Measurable (fun x => ENNReal.ofReal (a * Real.exp (-32 * (x ⬝ᵥ (B⁻¹ *ᵥ x))))) := by
      unfold mulVec dotProduct
      fun_prop
    have hG : G = (μ.prod μ).withDensity (fun p => ENNReal.ofReal (Real.exp (-E p.1) / Z) *
        ENNReal.ofReal (a * Real.exp (-32 * (p.2 ⬝ᵥ (B⁻¹ *ᵥ p.2))))) := by
      unfold G
      rw [hnoise, torusGibbs, Measure.tilted, prod_withDensity h₁ h₂]
    unfold J
    have hB : Measurable (fun x : V => B *ᵥ x) := by unfold mulVec dotProduct; fun_prop
    have hd : Measurable (fun p : V × V => ENNReal.ofReal (Real.exp (-E p.1) / Z) *
        ENNReal.ofReal (a * Real.exp (-32 * (p.2 ⬝ᵥ (B⁻¹ *ᵥ p.2))))) :=
      (h₁.comp measurable_fst).mul (h₂.comp measurable_snd)
    rw [hG, shear_density μ hB hd]
    congr 1
    funext p
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hZ.le)]
    congr 1
    dsimp only [P, q, E, B]
    have hs := completed_square L mass g p.1 p.2
    calc
      _ = a / Z * Real.exp (-gibbsEnergy L mass g p.1 - 32 * ((p.2 - smoothing L *ᵥ p.1) ⬝ᵥ
          ((smoothing L)⁻¹ *ᵥ (p.2 - smoothing L *ᵥ p.1)))) := by
        simp only [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
        ring
      _ = _ := by rw [hs, Real.exp_add, mul_assoc]
  have hobs : firstObservationLaw L mass g = J.map Prod.snd := by
    unfold J
    rw [firstObservationLaw, Measure.map_map measurable_snd hshift]
    rfl
  rw [← integral_map hshift.aemeasurable hF.aestronglyMeasurable, hobs]
  exact integrate_posterior μ q P hq hq₀ hP hpost J hJ F hF c hc

end Phi44.Proofs
