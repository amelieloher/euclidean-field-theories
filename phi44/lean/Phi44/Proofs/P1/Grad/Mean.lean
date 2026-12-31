module

public import Phi44.Proofs.P1.Grad.Moments
public import Phi44.Proofs.P1.Grad.Adjoint
public import Phi44.Defs.S9.FiniteVolume
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The second integration by parts of line 5019. Scores supported on distinct
sites of the same parity are orthogonal. Bessel's inequality on each parity
bounds the mean gradient in scalar L² norm.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.Grad

private def parity (x : Site) : ℤ := (∑ k, x k) % 2

private theorem sum_unitVec (k : Fin 4) : (∑ j, unitVec k j) = 1 := by
  classical
  unfold unitVec
  rw [Finset.sum_eq_single k (fun j _ hj => Pi.single_eq_of_ne hj _) (fun hk => (hk (Finset.mem_univ k)).elim)]
  exact Pi.single_eq_same _ _

private theorem parity_plus_ne (x : Site) (k : Fin 4) :
    parity (x + unitVec k) ≠ parity x := by
  unfold parity
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_unitVec]
  omega

private theorem parity_minus_ne (x : Site) (k : Fin 4) :
    parity (x - unitVec k) ≠ parity x := by
  unfold parity
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_unitVec]
  omega

private theorem score_update {g mass : ℝ} (x y : Site) (hxy : x ≠ y)
    (hpar : parity x = parity y) (η : Field) (t : ℝ) :
    singletonForce g mass 0 y (Function.update η x t) = singletonForce g mass 0 y η := by
  have hp (k : Fin 4) : y + unitVec k ≠ x := fun h =>
    parity_plus_ne y k ((congrArg parity h).trans hpar)
  have hm (k : Fin 4) : y - unitVec k ≠ x := fun h =>
    parity_minus_ne y k ((congrArg parity h).trans hpar)
  rw [singletonForce_eq, singletonForce_eq, latticeLaplacian, latticeLaplacian]
  simp only [Function.update_of_ne hxy.symm, Function.update_of_ne (hp _), Function.update_of_ne (hm _)]

private def score {g mass : ℝ} {μ : Measure Field} (hfree : IsFreeState g mass μ) (x : Site) : L2 μ :=
  (singletonForce_memLp hfree 0 x).toLp (singletonForce g mass 0 x)

private theorem score_norm_eq {g mass : ℝ} {μ : Measure Field} (hfree : IsFreeState g mass μ)
    (hshift : IsTranslationInvariant μ) (x : Site) : ‖score hfree x‖ = ‖score hfree 0‖ := by
  have hs : MeasurePreserving (shiftField x) μ μ :=
    ⟨Measurable.of_eval fun y => measurable_pi_apply (y + x), hshift x⟩
  have he (φ : Field) :
      singletonForce g mass 0 x φ = singletonForce g mass 0 0 (shiftField x φ) := by
    rw [singletonForce_eq, singletonForce_eq, latticeLaplacian, latticeLaplacian]
    simp only [shiftField, zero_add, add_comm (unitVec _) x, sub_eq_add_neg, add_comm (-unitVec _) x]
  have hrep : score hfree x = Lp.compMeasurePreserving _ hs (score hfree 0) := by
    apply Lp.ext
    have H := (Lp.coeFn_compMeasurePreserving (score hfree 0) hs).trans
      (hs.quasiMeasurePreserving.ae_eq_comp (singletonForce_memLp hfree 0 0).coeFn_toLp)
    have he' : singletonForce g mass 0 x =ᵐ[μ] singletonForce g mass 0 0 ∘ shiftField x :=
      Filter.Eventually.of_forall he
    exact (singletonForce_memLp hfree 0 x).coeFn_toLp.trans (he'.trans H.symm)
  rw [hrep, Lp.norm_compMeasurePreserving]

private theorem scores_orthogonal {g mass : ℝ} {μ : Measure Field}
    (hGibbs : IsGibbs g mass 0 μ) (hfree : IsFreeState g mass μ)
    (hprob : ∀ (x : Site) η, IsProbabilityMeasure (specification g mass 0 {x} η))
    (x y : Site) (hxy : x ≠ y) (hpar : parity x = parity y) :
    ⟪score hfree y, score hfree x⟫_ℝ = 0 := by
  let : IsProbabilityMeasure μ := hGibbs.1
  let f := singletonForce g mass 0 y
  let d := singletonForce g mass 0 x
  have hmf : Measurable f := (singletonForce_continuous g mass 0 y).measurable
  have hmd : Measurable d := (singletonForce_continuous g mass 0 x).measurable
  have hflp := singletonForce_memLp hfree 0 y
  have hdlp := singletonForce_memLp hfree 0 x
  have hder (η : Field) (t : ℝ) : HasDerivAt (fun r => f (Function.update η x r)) 0 t := by
    have H : (fun r => f (Function.update η x r)) = fun _ => f η :=
      funext (score_update x y hxy hpar η)
    rw [H]
    exact hasDerivAt_const _ _
  have hi := singleton_integration_by_parts hGibbs x (hprob x) f (fun _ => 0) (fun φ => f φ * d φ)
    hmf measurable_const (hmf.mul hmd) hder (fun _ => rfl)
    (hflp.integrable (by norm_num)) (integrable_const 0)
    ((hflp.mul hdlp).integrable (by norm_num : (1 : ENNReal) ≤ 1))
  have hz : (∫ φ, f φ * d φ ∂μ) = 0 := by
    rw [← hi, integral_zero]
  rw [← hz, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hflp.coeFn_toLp, hdlp.coeFn_toLp] with φ h1 h2
  change ⟪(hflp.toLp f) φ, (hdlp.toLp d) φ⟫_ℝ = _
  rw [h1, h2, RCLike.inner_apply', RCLike.conj_to_real]

private theorem mean_coord {g mass : ℝ} {μ : Measure Field} [IsProbabilityMeasure μ]
    (hGibbs : IsGibbs g mass 0 μ) (hfree : IsFreeState g mass μ)
    (hprob : ∀ (x : Site) η, IsProbabilityMeasure (specification g mass 0 {x} η))
    (F : L2 μ) (V : VecL2 μ) (hFV : (F, V) ∈ gradGraph μ) (x : Site) :
    (meanGrad μ V : Site → ℝ) x = ⟪score hfree x, F⟫_ℝ := by
  have hflp := singletonForce_memLp hfree 0 x
  have hi := graph_adjoint hGibbs x (hprob x) (singletonForce_continuous g mass 0 x).measurable
    (fun _ => 1) (fun _ => 0) measurable_const measurable_const (fun η t => hasDerivAt_const t 1)
    (memLp_const 1) (memLp_const 0) (by simpa only [one_mul] using hflp) F V hFV
  simp only [mul_one, one_mul, sub_zero] at hi
  let ev : Ell2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : Site => ℝ) 2 x
  change ev (∫ φ, V φ ∂μ) = _
  rw [← ev.integral_comp_comm ((Lp.memLp V).integrable (by norm_num)), L2.inner_def]
  change (∫ φ, (V φ : Site → ℝ) x ∂μ) = _
  rw [hi]
  apply integral_congr_ae
  filter_upwards [hflp.coeFn_toLp] with φ hφ
  change _ = ⟪(hflp.toLp (singletonForce g mass 0 x)) φ, F φ⟫_ℝ
  rw [hφ, RCLike.inner_apply, RCLike.conj_to_real]

private theorem norm_sq_sum (v : Ell2) :
    HasSum (fun x => ‖(v : Site → ℝ) x‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) v
  have htwo : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [htwo, Real.rpow_natCast] using h

/-- Two integrations by parts give boundedness of the mean gradient. -/
public theorem mean_gradient_bound {g mass : ℝ} {μ : Measure Field} [IsProbabilityMeasure μ]
    (hGibbs : IsGibbs g mass 0 μ) (hfree : IsFreeState g mass μ)
    (hshift : IsTranslationInvariant μ)
    (hprob : ∀ (x : Site) η, IsProbabilityMeasure (specification g mass 0 {x} η)) :
    ∃ C : ℝ, ∀ (F : L2 μ) (V : VecL2 μ), (F, V) ∈ gradGraph μ →
      ‖meanGrad μ V‖ ≤ C * ‖F‖ := by
  let K := ‖score hfree 0‖
  have hKx (x : Site) : ‖score hfree x‖ = K := score_norm_eq hfree hshift x
  refine ⟨2 * K, fun F V hFV => ?_⟩
  let v := meanGrad μ V
  have hv (x : Site) : (v : Site → ℝ) x = ⟪score hfree x, F⟫_ℝ :=
    mean_coord hGibbs hfree hprob F V hFV x
  rcases eq_or_lt_of_le (norm_nonneg (score hfree 0)) with h0 | hK
  · have hzero (x : Site) : score hfree x = 0 := norm_eq_zero.mp ((hKx x).trans h0.symm)
    have hv0 : v = 0 := by
      ext x
      rw [hv, hzero, inner_zero_left]
      rfl
    change ‖v‖ ≤ 2 * K * ‖F‖
    rw [hv0, norm_zero, show K = 0 from h0.symm, mul_zero, zero_mul]
  change 0 < K at hK
  have bs (S : Set Site) (hS : ∀ x y : S, parity x = parity y) :
      (∑' x : S, ‖(v : Site → ℝ) x‖ ^ 2) ≤ K ^ 2 * ‖F‖ ^ 2 := by
    classical
    let a : S → L2 μ := fun x => K⁻¹ • score hfree x
    have ha : Orthonormal ℝ a := by
      rw [orthonormal_iff_ite]
      intro x y
      by_cases hxy : x = y
      · subst y
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
        change ‖K⁻¹ • score hfree (x : Site)‖ ^ 2 = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK), hKx (x : Site), inv_mul_cancel₀ hK.ne']
        norm_num
      · rw [ite_eq_right hxy]
        change ⟪K⁻¹ • score hfree (x : Site), K⁻¹ • score hfree (y : Site)⟫_ℝ = 0
        rw [real_inner_smul_left, real_inner_smul_right,
          scores_orthogonal hGibbs hfree hprob _ _ (Ne.symm (fun he => hxy (Subtype.ext he))) (hS y x),
          mul_zero, mul_zero]
    have he (x : S) : ‖(v : Site → ℝ) x‖ ^ 2 = K ^ 2 * ‖⟪a x, F⟫_ℝ‖ ^ 2 := by
      rw [hv]
      change ‖⟪score hfree (x : Site), F⟫_ℝ‖ ^ 2 =
        K ^ 2 * ‖⟪K⁻¹ • score hfree (x : Site), F⟫_ℝ‖ ^ 2
      rw [real_inner_smul_left, norm_mul, Real.norm_eq_abs (K⁻¹), abs_of_pos (inv_pos.mpr hK)]
      field_simp
    simp_rw [he, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (ha.tsum_inner_products_le F) (sq_nonneg _)
  let even : Set Site := {x | parity x = 0}
  have hev (x y : even) : parity x = parity y := x.property.trans y.property.symm
  have hodd (x y : (evenᶜ : Set Site)) : parity x = parity y := by
    have hh (z : (evenᶜ : Set Site)) : parity z = 1 := by
      have hne : parity z ≠ 0 := z.property
      unfold parity at *
      omega
    exact (hh x).trans (hh y).symm
  have ht := (norm_sq_sum v).summable.tsum_subtype_add_tsum_subtype_compl even
  have hs : ‖v‖ ^ 2 ≤ 2 * (K ^ 2 * ‖F‖ ^ 2) := by
    rw [← (norm_sq_sum v).tsum_eq, ← ht, two_mul]
    exact add_le_add (bs even hev) (bs evenᶜ hodd)
  change ‖v‖ ≤ 2 * K * ‖F‖
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  nlinarith only [hs, sq_nonneg (K * ‖F‖)]

end Phi44.Proofs.Grad
