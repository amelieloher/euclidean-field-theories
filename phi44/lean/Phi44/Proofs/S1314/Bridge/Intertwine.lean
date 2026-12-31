module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.P1.Chi.LevelLaw
import Phi44.Proofs.S1314.TwoGrad.ChainLaw
import Phi44.Proofs.S1314.TwoGrad.DivergenceBound
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.WeakAdjoint
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Exist.Symmetry
import Phi44.Proofs.S12.Locality.ResponseDomain
import Phi44.Proofs.S12.Locality.TensorForm
import Phi44.Proofs.S12.Locality.Weak
import Phi44.Proofs.S12.Testing.Calculus

/-! The weak scalar-to-vector resolvent identity (paper lines 5084–5090). -/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.Bridge

open TwoGrad S12Exist S12Testing

variable {L : ℕ} [NeZero L]

public theorem torus_density (mass g : ℝ) (hg : 0 < g) :
    HasGibbsDensity (gibbsEnergy L mass g) :=
  torusDensity (flowDomain_from_levelLaw chi_levelLawChain) mass g hg

public theorem wave_memLp (mass g : ℝ) (hg : 0 < g) (j : TorusSite L) :
    MemLp (wave j) 2 (torusGibbs L mass g) := by
  unfold wave
  exact memLp_finsetSum _ fun i _ =>
    ((by simpa only [pow_one] using
      torusPower_memLp mass g hg (torus_density mass g hg) i 1 :
        MemLp (fun φ : TorusField L => φ i) 2 (torusGibbs L mass g)).ofReal).const_mul _

private theorem gradient_domain (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {G : TorusField L → TorusSite L → ℂ}
    {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hG : ∀ i, IsWeakGrad (torusGibbs L mass g) (fun φ => G φ i) (U i)) :
    HVecDomain (torusGibbs L mass g) G U := by
  intro i
  refine ⟨hG i, ?_⟩
  let c := -laplacian L i i + mass
  have hdiag (φ : TorusField L) : gibbsHessian L mass g φ i i = c + 3 * g * φ i ^ 2 := by
    simp only [gibbsHessian, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, c]
    ring
  have hH := locality_hessian_integrable hOne mass g hg (G := fun φ x y => U x φ y) hG i i
  have hconst := (OneForm.integrableInner (hG i).1 (hG i).1).const_mul (c : ℂ)
  have he (φ : TorusField L) :
      conj (G φ i) * (gibbsHessian L mass g φ i i : ℂ) * G φ i - (c : ℂ) * (conj (G φ i) * G φ i) =
      (3 * g : ℝ) * (conj ((φ i : ℂ) * G φ i) * ((φ i : ℂ) * G φ i)) := by
    rw [hdiag]
    push_cast
    rw [map_mul, Complex.conj_ofReal]
    ring
  have hm : AEStronglyMeasurable (fun φ => (φ i : ℂ) * G φ i) (torusGibbs L mass g) :=
    (Complex.continuous_ofReal.comp (continuous_apply i)).aestronglyMeasurable.mul
    (hG i).1.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hi := (hH.sub hconst).congr (ae_of_all _ he)
  have hs : (3 * (g : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hg.ne')
  have hnorm := (hi.const_mul (3 * (g : ℂ))⁻¹).re
  refine hnorm.congr (ae_of_all _ fun φ => ?_)
  change (((3 * (g : ℂ))⁻¹) * ((3 * g : ℝ) *
    (conj ((φ i : ℂ) * G φ i) * ((φ i : ℂ) * G φ i)))).re = _
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.sq_norm]

/-- The (L^2) divergence of a spin vector field, with the sign
convention of the adjoint `∂*`. -/
private noncomputable def divergence (mass g : ℝ) (u : TorusField L → TorusSite L → ℂ)
    (U : TorusSite L → TorusField L → TorusSite L → ℂ) (φ : TorusField L) : ℂ :=
  ∑ x, (-U x φ x + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x)

private theorem div_column_memLp (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {u : TorusField L → TorusSite L → ℂ} {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : ∀ i, IsWeakGrad (torusGibbs L mass g) (fun φ => u φ i) (U i)) :
    ∀ x, MemLp (fun φ => (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x)
      2 (torusGibbs L mass g) :=
  (hOne L mass g hg Finset.univ u (fun φ x y => U x φ y)
    (fun _ _ h => (h (Finset.mem_univ _)).elim) hu).1

/-- The identity used at line 5304, including the square-integrability
of the divergence. -/
private theorem divergence_pairing (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    (hD : HasGibbsDensity (gibbsEnergy L mass g))
    (u : TorusField L → TorusSite L → ℂ) (U : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : ∀ i, IsWeakGrad (torusGibbs L mass g) (fun φ => u φ i) (U i)) :
    let μ := torusGibbs L mass g
    MemLp (divergence mass g u U) 2 μ ∧
      ∀ (f : TorusField L → ℂ) (F : TorusField L → TorusSite L → ℂ),
        IsWeakGrad μ f F → l2InnerField μ u F = l2Inner μ (divergence mass g u U) f := by
  let μ := torusGibbs L mass g
  let D (x : TorusSite L) (φ : TorusField L) :=
    -U x φ x + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x
  have hd := div_column_memLp hOne mass g hg hu
  have hDₓ (x) : MemLp (D x) 2 μ := ((hu x).2.1 x).neg.add (hd x)
  refine ⟨memLp_finsetSum _ (fun x _ => hDₓ x), ?_⟩
  intro f F hf
  unfold l2InnerField l2Inner
  change (∫ φ, ∑ x, conj (u φ x) * F φ x ∂μ) =
    ∫ φ, conj (∑ x, D x φ) * f φ ∂μ
  simp only [map_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => OneForm.integrableInner (hu i).1 (hf.2.1 i)),
    integral_finsetSum _ (fun i _ => OneForm.integrableInner (hDₓ i) hf.1)]
  apply Finset.sum_congr rfl
  intro i _
  have hx : MemLp (fun φ => (sitePartial i (gibbsEnergy L mass g) φ : ℂ) * conj (u φ i)) 2 μ := by
    have h := (hd i).star
    change MemLp (fun φ => conj ((sitePartial i (gibbsEnergy L mass g) φ : ℂ) * u φ i)) 2 μ at h
    simpa only [map_mul, Complex.conj_ofReal] using h
  have he := weak_adjoint (smoothGibbsEnergy mass g) hD (weakGrad_conj (hu i)) i hx hf
  change (∫ φ, conj (u φ i) * F φ i ∂μ) =
    ∫ φ, (-conj (U i φ i) + (sitePartial i (gibbsEnergy L mass g) φ : ℂ) * conj (u φ i)) * f φ ∂μ at he
  simpa only [D, map_add, map_neg, map_mul, Complex.conj_ofReal] using he

private theorem energy_div_curl (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {v : TorusField L → TorusSite L → ℂ} {V : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hv : HVecDomain (torusGibbs L mass g) v V) :
    (hForm (torusGibbs L mass g) mass g v V v V).re =
      (l2Inner (torusGibbs L mass g) (divergence mass g v V) (divergence mass g v V)).re +
      (1 / 2) * ∑ i, ∑ j, (∫⁻ φ, ‖V i φ j - V j φ i‖ₑ ^ 2 ∂torusGibbs L mass g).toReal := by
  let μ := torusGibbs L mass g
  obtain ⟨_, hInt, hId⟩ := hOne L mass g hg Finset.univ v (fun φ i j => V i φ j)
    (fun _ _ h => (h (Finset.mem_univ _)).elim) (fun i => (hv i).1)
  have hD := (divergence_pairing hOne mass g hg (torus_density mass g hg)
    v V (fun i => (hv i).1)).1
  have hG (i : TorusSite L) : (l2InnerField μ (V i) (V i)).re =
      ∑ j, (∫⁻ φ, ‖V i φ j‖ₑ ^ 2 ∂μ).toReal :=
    l2InnerField_self_re μ (V i) (hv i).1.2.1
  unfold hForm
  simp only [Complex.add_re, Complex.re_sum, scalar_self hD, Complex.ofReal_re]
  have hsum : (∑ i, (l2InnerField (torusGibbs L mass g) (V i) (V i)).re) =
      ∑ i, ∑ j, (∫⁻ φ, ‖V i φ j‖ₑ ^ 2 ∂μ).toReal := Finset.sum_congr rfl fun i _ => hG i
  rw [hsum]
  let q (φ : TorusField L) :=
    ∑ i, ∑ j, conj (v φ i) * (hessian (gibbsEnergy L mass g) φ i j : ℂ) * v φ j
  have hh : (fun φ => ∑ i, ∑ j, conj (v φ i) * (gibbsHessian L mass g φ i j : ℂ) * v φ j) = q := by
    funext φ
    rw [gibbsHessian_eq]
  have hRe : (∫ φ, q φ ∂μ).re = ∫ φ, (q φ).re ∂μ := (integral_re hInt).symm
  rw [hh, hRe]
  exact hId

private theorem div_lincomb (mass g : ℝ)
    (v w : TorusField L → TorusSite L → ℂ) (V W : TorusSite L → TorusField L → TorusSite L → ℂ)
    (a b : ℂ) :
    divergence mass g (fun φ i => a * v φ i + b * w φ i)
      (fun i φ j => a * V i φ j + b * W i φ j) =
    fun φ => a * divergence mass g v V φ + b * divergence mass g w W φ := by
  funext φ
  unfold divergence
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [NeZero L] in
private theorem scalar_symm {μ : Measure (TorusField L)} (v w : TorusField L → ℂ) :
    l2Inner μ v w = conj (l2Inner μ w v) := by
  unfold l2Inner
  rw [← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun φ => by simp [mul_comm])

omit [NeZero L] in
private theorem pair_add_mul {μ : Measure (TorusField L)}
    {u v w : TorusField L → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (c : ℂ) :
    l2Inner μ u (fun φ => v φ + c * w φ) = l2Inner μ u v + c * l2Inner μ u w := by
  unfold l2Inner
  simp_rw [mul_add, mul_left_comm (conj (u _)) c]
  rw [integral_add (OneForm.integrableInner hu hv) ((OneForm.integrableInner hu hw).const_mul c),
    integral_const_mul]

private theorem polar_div (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {v w : TorusField L → TorusSite L → ℂ} {V W : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hv : HVecDomain (torusGibbs L mass g) v V) (hw : HVecDomain (torusGibbs L mass g) w W)
    (hcurl : ∀ i j, (fun φ => W i φ j) =ᵐ[torusGibbs L mass g] fun φ => W j φ i) :
    hForm (torusGibbs L mass g) mass g v V w W =
      l2Inner (torusGibbs L mass g) (divergence mass g v V) (divergence mass g w W) := by
  let μ := torusGibbs L mass g
  let d := divergence mass g v V
  let e := divergence mass g w W
  have hd := (divergence_pairing hOne mass g hg (torus_density mass g hg)
    v V (fun i => (hv i).1)).1
  have he := (divergence_pairing hOne mass g hg (torus_density mass g hg)
    w W (fun i => (hw i).1)).1
  have hww : (hForm μ mass g w W w W).re =
      (l2Inner μ e e).re + (1 / 2) * ∑ i, ∑ j, (∫⁻ φ, ‖W i φ j - W j φ i‖ₑ ^ 2 ∂μ).toReal :=
    energy_div_curl hOne mass g hg hw
  have hzero (i j : TorusSite L) : (∫⁻ φ, ‖W i φ j - W j φ i‖ₑ ^ 2 ∂μ) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [hcurl i j] with φ hφ
    simp only [hφ, sub_self, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simp only [hzero, ENNReal.toReal_zero, Finset.sum_const_zero, mul_zero, add_zero] at hww
  have hvv : (hForm μ mass g v V v V).re =
      (l2Inner μ d d).re + (1 / 2) * ∑ i, ∑ j, (∫⁻ φ, ‖V i φ j - V j φ i‖ₑ ^ 2 ∂μ).toReal :=
    energy_div_curl hOne mass g hg hv
  have hp (c : ℂ) :
      (c * hForm μ mass g v V w W).re = (c * l2Inner μ d e).re := by
    let a (φ : TorusField L) i := v φ i + c * w φ i
    let B i (φ : TorusField L) j := V i φ j + c * W i φ j
    have ha : HVecDomain μ a B := by
      simpa only [one_mul] using hVecDomain_lincomb hv hw 1 c
    have h : (hForm μ mass g a B a B).re =
        (l2Inner μ (divergence mass g a B) (divergence mass g a B)).re +
          (1 / 2) * ∑ i, ∑ j, (∫⁻ φ, ‖B i φ j - B j φ i‖ₑ ^ 2 ∂μ).toReal :=
      energy_div_curl hOne mass g hg ha
    have hC (i j : TorusSite L) :
        (∫⁻ φ, ‖B i φ j - B j φ i‖ₑ ^ 2 ∂μ) =
          ∫⁻ φ, ‖V i φ j - V j φ i‖ₑ ^ 2 ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hcurl i j] with φ hφ
      simp only [B, hφ, add_sub_add_right_eq_sub]
    have hF {u U} (hu : HVecDomain μ u U) :
        hForm μ mass g u U a B =
          hForm μ mass g u U v V + c * hForm μ mass g u U w W := by
      simpa only [one_mul] using hForm_lincomb mass g hu hv hw 1 c
    have hleft : hForm μ mass g a B a B =
        hForm μ mass g v V a B + conj c * hForm μ mass g w W a B := by
      calc
        _ = conj (hForm μ mass g a B v V + c * hForm μ mass g a B w W) :=
          (hForm_swap mass g).trans (congrArg conj (hF ha))
        _ = _ := by
          rw [hForm_swap (u := a) (v := v), hForm_swap (u := a) (v := w)]
          simp only [map_add, map_mul, Complex.conj_conj]
    have hD : divergence mass g a B = fun φ => d φ + c * e φ := by
      simpa only [one_mul, d, e] using div_lincomb mass g v w V W 1 c
    let f := fun φ => d φ + c * e φ
    have hf : MemLp f 2 μ := hd.add (he.const_mul c)
    have hright : l2Inner μ f f = l2Inner μ d f + conj c * l2Inner μ e f := by
      calc
        _ = conj (l2Inner μ f d + c * l2Inner μ f e) :=
          (scalar_symm f f).trans (congrArg conj (pair_add_mul hf hd he c))
        _ = _ := by
          rw [scalar_symm f d, scalar_symm f e]
          simp only [map_add, map_mul, Complex.conj_conj]
    rw [hleft, hF hv, hF hw, hD, hright, pair_add_mul hd hd he, pair_add_mul he hd he] at h
    rw [hForm_swap (u := w) (v := v), scalar_symm e d] at h
    have hre (z : ℂ) : (conj c * conj z).re = (c * z).re := by
      rw [← map_mul, Complex.conj_re]
    have hc (z : ℂ) : (conj c * (c * z)).re = (conj c * c).re * z.re := by
      rw [← mul_assoc, Complex.mul_re]
      rw [Complex.mul_im]
      simp only [Complex.conj_re, Complex.conj_im]
      ring
    simp only [hC, mul_add, Complex.add_re, hre, hc] at h
    change (hForm μ mass g v V v V).re + (c * hForm μ mass g v V w W).re +
        ((c * hForm μ mass g v V w W).re + (conj c * c).re * (hForm μ mass g w W w W).re) =
      (l2Inner μ d d).re + (c * l2Inner μ d e).re +
        ((c * l2Inner μ d e).re + (conj c * c).re * (l2Inner μ e e).re) +
        (1 / 2) * ∑ i, ∑ j, (∫⁻ φ, ‖V i φ j - V j φ i‖ₑ ^ 2 ∂μ).toReal at h
    rw [hww, hvv] at h
    linarith only [h]
  apply Complex.ext
  · simpa only [one_mul] using hp 1
  · simpa only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      neg_inj] using hp Complex.I

/-- On exact one-forms, the polarized Witten form is the divergence pairing.
The scalar weak equation identifies the divergence and its gradient. -/
public theorem response_gradient_equation (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    (j : TorusSite L) {R A : ℝ} {Z : TorusField L → ℂ}
    {G : TorusField L → TorusSite L → ℂ}
    (hZ : IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R A Z G) :
    let μ := torusGibbs L mass g
    ∃ U, HVecDomain μ G U ∧ ∀ v V, HVecDomain μ v V →
      hForm μ mass g v V G U + ((R ^ 2)⁻¹ : ℝ) * l2InnerField μ v G =
        (A : ℂ) * l2InnerField μ v (fun _ x => waveCoeff j x) := by
  intro μ
  let s : ℂ := ((R ^ 2)⁻¹ : ℝ)
  let H := gibbsEnergy L mass g
  let d (φ : TorusField L) := (A : ℂ) * wave j φ - s * Z φ
  let D (φ : TorusField L) (x : TorusSite L) := (A : ℂ) * waveCoeff j x - s * G φ x
  have hH := TwoGrad.smoothGibbsEnergy (L := L) mass g
  have hd := torus_density (L := L) mass g hg
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hW := weakGrad_wave j (wave_memLp mass g hg j)
  obtain ⟨U, hU, _, _, _⟩ :=
    locality_response_form_domain (flowDomain_from_levelLaw chi_levelLawChain) mass g hg j hZ
  let B i φ x := U φ i x
  have hB : HVecDomain μ G B := gradient_domain hOne mass g hg hU
  have hcurl i x := locality_weak_hessian_symm hH.continuous hd hZ.2.1 hU i x
  have hdD : IsWeakGrad μ d D :=
    weakGrad_sub_smul (locality_weakGrad_mul hW (A : ℂ)) hZ.2.1 s
  have hgen : IsWeakGenerator μ Z G (fun φ => -d φ) := by
    refine ⟨hZ.2.1, hdD.1.neg, fun f F hf => ?_⟩
    have h := hZ.2.2.2 f F hf
    have hpair : l2Inner μ f d =
        (A : ℂ) * l2Inner μ f (wave j) - s * l2Inner μ f Z := by
      change l2Inner μ f ((A : ℂ) • wave j - s • Z) = _
      rw [scalar_sub hf.1 (hW.1.const_smul _) (hZ.2.1.1.const_smul _), scalar_scale, scalar_scale]
    have hn : l2Inner μ f (fun φ => -d φ) = -l2Inner μ f d := by
      simp only [l2Inner, mul_neg, integral_neg]
    rw [hn, neg_neg, hpair, ← h]
    ring
  have hscore := (hOne L mass g hg Finset.univ G U (fun _ _ h => (h (Finset.mem_univ _)).elim) hU).1
  have hdiv : divergence mass g G B =ᵐ[μ] d := by
    have hh := locality_weak_divergence hH hd hgen hU hscore
    filter_upwards [hh] with φ hφ
    change (∑ i, (-U φ i i + (sitePartial i H φ : ℂ) * G φ i)) = d φ
    exact hφ.trans (neg_neg _)
  refine ⟨B, hB, fun v V hv => ?_⟩
  rw [polar_div hOne mass g hg hv hB hcurl]
  have hp : l2Inner μ (divergence mass g v V) (divergence mass g G B) =
      l2Inner μ (divergence mass g v V) d := by
    apply integral_congr_ae
    filter_upwards [hdiv] with φ hφ using by rw [hφ]
  rw [hp, ← (divergence_pairing hOne mass g hg hd v V (fun i => (hv i).1)).2 d D hdD]
  change l2InnerField μ v ((A : ℂ) • (fun _ x => waveCoeff j x) - s • G) +
    s * l2InnerField μ v G = _
  have h1 (i : TorusSite L) : MemLp (fun _ : TorusField L => (A : ℂ) * waveCoeff j i) 2 μ :=
    memLp_const _
  have h2 (i : TorusSite L) : MemLp (fun φ => s * G φ i) 2 μ := (hZ.2.1.2.1 i).const_mul s
  rw [field_sub (W := s • G) (V := (A : ℂ) • (fun _ x => waveCoeff j x))
    (fun i => (hv i).1.1) h1 h2, field_scale, field_scale]
  exact sub_add_cancel _ _

end Phi44.Proofs.Bridge
