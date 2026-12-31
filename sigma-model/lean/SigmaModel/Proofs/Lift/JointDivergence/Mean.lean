module

public import SigmaModel.Proofs.Lift.InverseError.ParamSeries
public import SigmaModel.Proofs.Lift.InverseError.ParamData

/-!
# Parameter jets of the Gaussian mean
For LiftJointDivergence, L4054–L4056. The closed parameter box is
handled by the within derivative of the dominated integral.
-/

public section

open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace SigmaModel.LiftJointDivergenceProof

open Bg LiftInverseError
open LiftGaussianCompareAnalysis (norm_iteratedFDeriv_le_within)
open LiftFlatScore (JetAt)

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem bound_on_closed {S : Set E} (hS : IsClosed S) (hc : Convex ℝ S)
    (hne : (interior S).Nonempty) {g : E → ℝ} (hg : ContinuousOn g S)
    {K : ℝ} (h : ∀ x ∈ interior S, g x ≤ K) :
    ∀ x ∈ S, g x ≤ K := by
  intro x hx
  have hcl : closure (interior S) = S :=
    (hc.closure_interior_eq_closure_of_nonempty_interior hne).trans hS.closure_eq
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hcl.symm ▸ hx)
  have hT : Tendsto (g ∘ v) atTop (𝓝 (g x)) :=
    (hg x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall fun n => interior_subset (hv n)⟩)
  exact le_of_tendsto' hT fun n => h _ (hv n)

omit [DecidableEq I] [FiniteDimensional ℝ E] in
private theorem sampled_mean_jet (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
    (f : E × (I → ℝ) → ℝ) {w : E} (ξ : EuclideanSpace ℝ I)
    {T B : ℝ} (hT : 1 ≤ T) (hw : ‖w‖ ≤ T)
    (hm : JetAt 1 m w T) (hR : JetAt 1 R w T)
    (hf : ∀ z, JetAt 1 f (w,z) B) :
    JetAt 1 (fun y => f (y, m y + R y ξ)) w (B * (2 * T * (1 + ‖ξ‖))) := by
  let L := ContinuousLinearMap.apply ℝ (I → ℝ) ξ
  have hL : ‖L‖ ≤ ‖ξ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro A
    change ‖A ξ‖ ≤ ‖ξ‖ * ‖A‖
    rw [mul_comm]
    exact A.le_opNorm ξ
  have hv : JetAt 1 (fun y => R y ξ) w (T * ‖ξ‖) :=
    (hR.map L).mono (by rw [mul_comm T]; gcongr)
  have hi : JetAt 1 (fun y : E => y) w T := by
    refine (JetAt.linear (ContinuousLinearMap.id ℝ E) w).mono ?_
    calc
      _ ≤ 1 * max 1 ‖w‖ := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ ≤ T := by simpa using max_le hT hw
  have harg := (hi.pair (hm.add hv)).mono
    (show max T (T + T * ‖ξ‖) ≤ 2 * T * (1 + ‖ξ‖) by
      apply max_le <;> nlinarith [norm_nonneg ξ])
  have h := harg.comp (hf (m w + R w ξ))
  rw [max_eq_right (by nlinarith [norm_nonneg ξ] : 1 ≤ 2 * T * (1 + ‖ξ‖))] at h
  simpa [Function.comp_def] using h

/-- A Gaussian average of a uniformly bounded joint first jet has a first jet
bounded by the sampled mean and covariance jets and the dimension. -/
theorem gaussian_mean_param_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ {I E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ)
      (T B : ℝ), 1 ≤ T → 0 ≤ B →
      IsClosed S → Convex ℝ S → (interior S).Nonempty →
      (∀ w ∈ S, ‖w‖ ≤ T) →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      ContDiffOn ℝ 1 m S → ContDiffOn ℝ 1 R S →
      (∀ w ∈ interior S, JetAt 1 m w T) → (∀ w ∈ interior S, JetAt 1 R w T) →
      ContDiffOn ℝ 1 f (S ×ˢ univ) →
      (∀ w ∈ interior S, ∀ z, JetAt 1 f (w,z) B) →
      LiftJetLe 1 S (K * B * T * (1 + (Fintype.card I : ℝ)))
        (fun w => ∫ z, f (w,z) ∂gaussianCoords (m w) (P w)) := by
  obtain ⟨K, hK, hmoment⟩ := GaussianPolynomialMoment.proof 1
  refine ⟨4 * K, by positivity, ?_⟩
  intro I E _ _ _ _ _ S P m R f T B hT hB hS hc hne hQ hLaw hm hR hmj hRj hf hfj
  let μ := stdGaussian (EuclideanSpace ℝ I)
  let g := fun (w : E) (ξ : EuclideanSpace ℝ I) => f (w, m w + R w ξ)
  let H := fun ξ : EuclideanSpace ℝ I => B * (2 * T * (1 + ‖ξ‖))
  have hM := hmoment (1 : Matrix I I ℝ) 1 Matrix.PosSemidef.one zero_le_one (by simp)
  rw [multivariateGaussian_zero_one] at hM
  have hMi : Integrable (fun ξ : EuclideanSpace ℝ I => 1 + ‖ξ‖) μ := by
    simpa [μ] using hM.1
  have hHi : Integrable H μ := by
    simpa [H, mul_assoc] using hMi.const_mul (B * (2*T))
  have hsm (ξ : EuclideanSpace ℝ I) : ContDiffOn ℝ 1 (g · ξ) S := by
    have hmap : ContDiffOn ℝ 1 (fun w => (w, m w + R w ξ)) S :=
      contDiff_id.contDiffOn.prodMk (hm.add (hR.clm_apply contDiffOn_const))
    exact hf.comp hmap (fun w hw => ⟨hw, mem_univ _⟩)
  have hmeas (w : E) (hw : w ∈ S) : AEStronglyMeasurable (g w) μ := by
    have hslice : Continuous (fun z => f (w,z)) :=
      (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z _ => ⟨hw, mem_univ z⟩) : ContinuousOn (fun z => f (w,z)) univ)
      |> continuousOn_univ.mp
    exact (hslice.comp (continuous_const.add (R w).continuous)).aestronglyMeasurable
  have hu := uniqueDiffOn_convex hc hne
  have hbd (w : E) (hw : w ∈ interior S) (ξ : EuclideanSpace ℝ I) :
      ‖g w ξ‖ ≤ H ξ ∧ ‖fderivWithin ℝ (g · ξ) S w‖ ≤ H ξ := by
    have hj := sampled_mean_jet m R f ξ hT (hQ _ (interior_subset hw))
      (hmj _ hw) (hRj _ hw) (hfj _ hw)
    refine ⟨by simpa [g,H] using hj.norm_le 0 (by decide), ?_⟩
    rw [fderivWithin_eq_fderiv (hu _ (interior_subset hw))
      (hj.smooth.differentiableAt one_ne_zero)]
    simpa [g,H] using hj.norm_le 1 le_rfl
  have hall (w : E) (hw : w ∈ S) (ξ : EuclideanSpace ℝ I) :
      ‖g w ξ‖ ≤ H ξ ∧ ‖fderivWithin ℝ (g · ξ) S w‖ ≤ H ξ :=
    ⟨bound_on_closed hS hc hne (hsm ξ).continuousOn.norm (fun x hx => (hbd x hx ξ).1) w hw,
      bound_on_closed hS hc hne
        ((hsm ξ).continuousOn_fderivWithin hu le_rfl).norm
        (fun x hx => (hbd x hx ξ).2) w hw⟩
  have hI := integral_contDiffOn_one μ hS hc hne g H hHi hsm hmeas hall
  have he (w : E) (hw : w ∈ S) :
      (∫ z, f (w,z) ∂gaussianCoords (m w) (P w)) = ∫ ξ, g w ξ ∂μ := by
    rw [← Bg.Homotopy.gaussian_coords_translate, ← hLaw w hw]
    have hslice : Continuous (fun z => f (w,z)) :=
      continuousOn_univ.mp (hf.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun z _ => ⟨hw, mem_univ z⟩))
    rw [integral_map (by fun_prop : Measurable (fun z : I → ℝ => m w + z)).aemeasurable
      hslice.aestronglyMeasurable]
    exact integral_map (R w).continuous.measurable.aemeasurable
      (hslice.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hbound : (∫ ξ, H ξ ∂μ) ≤ 4 * K * B * T * (1 + (Fintype.card I : ℝ)) := by
    have hh : (∫ ξ : EuclideanSpace ℝ I, 1 + ‖ξ‖ ∂μ) ≤
        K * (1 + (Fintype.card I : ℝ)) * 2 := by simpa [μ, one_add_one_eq_two] using hM.2
    simp only [H, ← mul_assoc, integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ B * 2 * T by positivity)]
  have hreg := hI.1.congr fun w hw => he w hw
  refine ⟨hreg, fun j hj w hw => ?_⟩
  refine (norm_iteratedFDeriv_le_within hS hc hne hreg hw hj).trans ?_
  rw [iteratedFDerivWithin_congr he hw j]
  interval_cases j
  · simpa using (hI.2 w hw).1.trans hbound
  · rw [norm_iteratedFDerivWithin_one _ (hu w hw)]
    exact (hI.2 w hw).2.trans hbound

private theorem iterate_slice {I : Type} {E : Type*} [Fintype I] [DecidableEq I]
    (P : E → Matrix I I ℝ) (m : E → I → ℝ) (W f : E × (I → ℝ) → ℝ)
    (J : ℕ) (w : E) :
    let T := fun (g : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) => -(∑ i,
      coordDeriv i (fun z => W (p.1,z)) p.2 *
      gaussianG0 (P p.1) (m p.1) (fun z => g (p.1,z)) p.2 i)
    (fun z => (T^[J] f) (w,z)) =
      (spinInverseStep (P w) (m w) (fun z => W (w,z)))^[J] (fun z => f (w,z)) := by
  intro T
  induction J with
  | zero => rfl
  | succ J ih =>
    funext z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change -(∑ i, coordDeriv i (fun z => W (w,z)) z *
      gaussianG0 (P w) (m w) (fun z => (T^[J] f) (w,z)) z i) = _
    rw [ih]
    rfl

/-- The mean of the finite scalar series has a first parameter jet whose
additional loss is only a logarithmic power. -/
theorem inverseMean_growth (c C B : ℝ) (D d J : ℕ) (hc : 0 < c) (hcC : c ≤ C)
    (hB : 1 ≤ B) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] [Nonempty I]
        [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (s F : ℝ) (S : Set E) (H : E → Matrix I I ℝ) (linear : E → I → ℝ)
        (W f : E × (I → ℝ) → ℝ),
        1 ≤ s → 0 ≤ F → IsClosed S → Convex ℝ S → (interior S).Nonempty →
        (∀ w ∈ S, ‖w‖ ≤ s ^ 45) → (Fintype.card I : ℝ) ≤ B * s ^ D →
        (∀ w ∈ S, MatrixInSpectralInterval c C (H w)) →
        (∀ w ∈ S, JetAt 2 H w (B * s ^ d)) →
        (∀ w ∈ S, JetAt 2 linear w (B * s ^ d)) →
        ContDiffOn ℝ 1 f (S ×ˢ univ) →
        (∀ w ∈ interior S, ∀ z, JetAt 2 f (w,z) F) →
        (∀ i, ContDiffOn ℝ 1 (fun p => coordDeriv i (fun z => W (p.1,z)) p.2)
          (S ×ˢ univ)) →
        (∀ i w, w ∈ interior S → ∀ z, JetAt 2
          (fun p => coordDeriv i (fun z => W (p.1,z)) p.2) (w,z) (s ^ d)) →
        LiftJetLe 1 S (K * F * s ^ e) (fun w =>
          let P := liftGaussianCov s C (H w)
          let m := liftGaussianMean P (linear w)
          liftInverseMean P m (fun z => W (w,z)) (fun z => f (w,z)) J) := by
  obtain ⟨A, a, hA, hBA, hdata⟩ := moderate_param_data c C B D d hc hcC (by linarith)
  choose K e hK hseries using fun j : ℕ => param_series_growth.{0,0} A D a d 0 j hA
  obtain ⟨M, hM, havg⟩ := gaussian_mean_param_uniform.{0,0}
  let E₀ := (Finset.range J).sup e
  let K₀ := 1 + ∑ k ∈ Finset.range J, K k
  have hK₀ : 0 < K₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ => (hK k).le)
  refine ⟨M * ((J+1 : ℕ) * K₀) * A * (1+B), E₀ + (a + 45) + D,
    by positivity, ?_⟩
  intro I E _ _ _ _ _ _ s F S H linear W f hs hF hS hcS hne hQ hcard hspec hH hlin
    hf hfj hW hWj
  let P := fun w => liftGaussianCov s C (H w)
  let m := fun w => liftGaussianMean (P w) (linear w)
  let R := fun w => polynomialSample s C (H w)
  have hLaw w hw := polynomialSample_law hc hcC s (H w) (hspec w hw)
  have hdata' w hw := hdata s H linear w hs hcard (hspec w hw) (hH w hw) (hlin w hw)
  have hm w hw : JetAt 2 m w (A * s ^ a) := (hdata' w hw).1
  have hR w hw : JetAt 2 R w (A * s ^ a) := (hdata' w hw).2.1
  let T := fun (g : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) => -(∑ i,
    coordDeriv i (fun z => W (p.1,z)) p.2 *
    gaussianG0 (P p.1) (m p.1) (fun z => g (p.1,z)) p.2 i)
  have hseries' (k : ℕ) :=
    hseries k s F 1 (s ^ 45) S P m R
      (fun p i => coordDeriv i (fun z => W (p.1,z)) p.2) f
      hs hF zero_le_one le_rfl hS hcS hne hQ
      (hcard.trans (mul_le_mul_of_nonneg_right hBA (by positivity))) hLaw
      (fun w hw => ((hm w hw).smooth.of_le (by norm_num)).contDiffWithinAt)
      (fun w hw => ((hR w hw).smooth.of_le (by norm_num)).contDiffWithinAt)
      (fun w hw => hm w (interior_subset hw)) (fun w hw => hR w (interior_subset hw))
      hW hf (by simpa using hWj) (by simpa using hfj)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (J+1)) :
      ∃ Bk : ℝ, 0 ≤ Bk ∧ Bk ≤ K₀ ∧
        ContDiffOn ℝ 1 (T^[k] f) (S ×ˢ univ) ∧
        ∀ w ∈ interior S, ∀ z, JetAt 1 (T^[k] f) (w,z) (Bk * F * s ^ E₀) := by
    cases k with
    | zero =>
      refine ⟨1, zero_le_one, le_add_of_nonneg_right
        (Finset.sum_nonneg fun k _ => (hK k).le), hf, ?_⟩
      intro w hw z
      have h := hfj w hw z
      refine ⟨h.smooth.of_le (by norm_num), fun j hj => ?_⟩
      simpa using (h.norm_le j (by omega)).trans
        (le_mul_of_one_le_right hF (one_le_pow₀ hs : 1 ≤ s ^ E₀))
    | succ k =>
      have hk' : k ∈ Finset.range J := Finset.mem_range.mpr (by
        have hh := Finset.mem_range.mp hk
        omega)
      have h := hseries' k
      have hK' : K k ≤ K₀ :=
        (Finset.single_le_sum (fun k _ => (hK k).le) hk').trans
          (le_add_of_nonneg_left zero_le_one)
      refine ⟨K k, (hK k).le, hK', h.1, ?_⟩
      intro w hw z
      have hh := (h.2.2 (w,z) hw).1
      refine ⟨hh.smooth.of_le (by norm_num), fun j hj => ?_⟩
      simpa only [pow_zero, mul_one] using
        (hh.norm_le j (by omega)).trans (show K k * F * s ^ e k * (1+‖z‖)^0 ≤
          K k * F * s ^ E₀ by
          rw [pow_zero, mul_one]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hs (Finset.le_sup (f := e) hk'))
            (mul_nonneg (hK k).le hF))
  -- Sum the separate iterates using the individual logarithmic budgets.
  let G := fun p => ∑ k ∈ Finset.range (J+1), (T^[k] f) p
  have hreg : ContDiffOn ℝ 1 G (S ×ˢ univ) :=
    ContDiffOn.sum fun k hk => (hterm k hk).choose_spec.2.2.1
  have hjets (w : E) (hw : w ∈ interior S) (z : I → ℝ) :
      JetAt 1 G (w,z) ((J+1 : ℕ) * K₀ * F * s ^ E₀) := by
    have hJ' (k : ℕ) (hk : k ∈ Finset.range (J+1)) :
        JetAt 1 (T^[k] f) (w,z) (K₀ * F * s ^ E₀) := by
      obtain ⟨Bk, hBk, hBk', _, h⟩ := hterm k hk
      exact (h w hw z).mono (by gcongr)
    refine (JetAt.sum (Finset.range (J+1)) hJ').mono ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring_nf
    exact le_rfl
  let T₀ := A * s ^ (a + 45)
  have hT₀ : 1 ≤ T₀ := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hs)
  have hTA : A * s ^ a ≤ T₀ := by dsimp [T₀]; gcongr; omega
  have hQ' (w : E) (hw : w ∈ S) : ‖w‖ ≤ T₀ := (hQ w hw).trans (by
    dsimp [T₀]
    calc
      _ ≤ s ^ (a+45) := pow_le_pow_right₀ hs (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hA)
  have h := havg S P m R G T₀ ((J+1 : ℕ) * K₀ * F * s ^ E₀)
    hT₀ (by positivity) hS hcS hne hQ' hLaw
    (fun w hw => ((hm w hw).smooth.of_le (by norm_num)).contDiffWithinAt)
    (fun w hw => ((hR w hw).smooth.of_le (by norm_num)).contDiffWithinAt)
    (fun w hw => ⟨((hm w (interior_subset hw)).smooth.of_le (by norm_num)),
      fun j hj => ((hm w (interior_subset hw)).norm_le j (by omega)).trans hTA⟩)
    (fun w hw => ⟨((hR w (interior_subset hw)).smooth.of_le (by norm_num)),
      fun j hj => ((hR w (interior_subset hw)).norm_le j (by omega)).trans hTA⟩)
    hreg hjets
  have he : (fun w => ∫ z, G (w,z) ∂gaussianCoords (m w) (P w)) =
      fun w => liftInverseMean (P w) (m w) (fun z => W (w,z)) (fun z => f (w,z)) J := by
    funext w
    unfold liftInverseMean G
    apply integral_congr_ae
    exact ae_of_all _ fun z => Finset.sum_congr rfl fun k _ =>
      congrFun (iterate_slice P m W f k w) z
  rw [he] at h
  refine ⟨h.1, fun j hj w hw => (h.2 j hj w hw).trans ?_⟩
  have hcard' : 1 + (Fintype.card I : ℝ) ≤ (1+B) * s ^ D := by
    rw [add_mul, one_mul]
    linarith [show 1 ≤ s ^ D from one_le_pow₀ hs]
  calc
    _ ≤ M * ((J+1 : ℕ) * K₀ * F * s ^ E₀) * T₀ * ((1+B) * s ^ D) := by gcongr
    _ = _ := by dsimp [T₀]; simp only [pow_add]; ring

end

end SigmaModel.LiftJointDivergenceProof
