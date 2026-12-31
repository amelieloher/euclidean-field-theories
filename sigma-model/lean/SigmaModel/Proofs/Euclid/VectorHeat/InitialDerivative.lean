module

public import SigmaModel.Proofs.Euclid.VectorHeat.Semigroup
public import SigmaModel.Proofs.Euclid.VectorHeat.FiniteResponse
public import SigmaModel.Proofs.Euclid.Flow.FlowPath
public import SigmaModel.Proofs.Euclid.Noise.Moments
public import SigmaModel.Proofs.Euclid.Inverse.Hessian
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Short-time derivative of vector heat
EuclidVectorHeatEquation, P2:L2581, L2616.
The scalar generator describes the diffusion part. The first-order propagator
increment contributes the Hessian term.
-/

public section

open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidVectorHeatTools

noncomputable section

/-- Differentiation at zero of a weighted expectation with a vanishing first
factor, using a uniform bound on its quotient. -/
theorem derivative_product_integral_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A B : Ω → ℝ → ℝ) (D : Ω → ℝ)
    (hA0 : ∀ ξ, A ξ 0 = 0) (hAd : ∀ ξ, HasDerivAt (A ξ) (D ξ) 0)
    (hBc : ∀ ξ, ContinuousAt (B ξ) 0)
    (hmA : ∀ t, Measurable (fun ξ => A ξ t))
    (hmB : ∀ t, Measurable (fun ξ => B ξ t))
    {K : ℝ} (hK : 0 ≤ K) (hAb : ∀ ξ t, t ∈ Set.Ioc 0 1 → ‖A ξ t‖ ≤ K*t)
    (M : Ω → ℝ) (hM : Integrable M μ)
    (hBb : ∀ ξ t, t ∈ Set.Icc 0 1 → ‖B ξ t‖ ≤ M ξ) :
    HasDerivWithinAt (fun t => ∫ ξ, A ξ t * B ξ t ∂μ)
      (∫ ξ, D ξ * B ξ 0 ∂μ) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs : (Set.Ici (0 : ℝ) \ {0}) = Set.Ioi 0 := by ext t; simp
  rw [hs]
  have hzero : (∫ ξ, A ξ 0 * B ξ 0 ∂μ) = 0 := by simp [hA0]
  have hq : slope (fun t => ∫ ξ, A ξ t * B ξ t ∂μ) 0 =
      (fun t => ∫ ξ, (t⁻¹ * A ξ t) * B ξ t ∂μ) := by
    funext t
    rw [slope_def_field, hzero, sub_zero, sub_zero, div_eq_mul_inv, mul_comm, ← integral_const_mul]
    congr 1
    funext ξ
    ring
  rw [hq]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun ξ => K*M ξ)
  · exact Eventually.of_forall fun t =>
      ((measurable_const.mul (hmA t)).mul (hmB t)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
    exact ae_of_all _ fun ξ => by
      have h := hAb ξ t ⟨ht,ht'.le⟩
      have hq : ‖t⁻¹ * A ξ t‖ ≤ K := by
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
        calc
          _ ≤ t⁻¹ * (K*t) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)
          _ = K := by field_simp [ht.ne']
      rw [norm_mul]
      exact mul_le_mul hq (hBb ξ t ⟨ht.le,ht'.le⟩) (norm_nonneg _) hK
  · exact hM.const_mul K
  · exact ae_of_all _ fun ξ => by
      have h := (hAd ξ).tendsto_slope_zero.mono_left
        (nhdsWithin_mono _ (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => by simpa using ht.ne'))
      simp only [zero_add, hA0 ξ, sub_zero, smul_eq_mul] at h
      exact h.mul ((hBc ξ).tendsto.mono_left nhdsWithin_le_nhds)

open EuclidFlowTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {γ b : ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N}
variable {W : EuclidCoords ι d → ℝ}

/-- A polynomial source along a trajectory over a compact interval has one
integrable pathwise majorant. -/
private theorem source_time_majorant (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f) (z : EuclidCoords ι d) :
    letI := N.space
    ∃ M : N.Ω → ℝ, Integrable M N.law ∧
      ∀ ξ t, t ∈ Set.Icc 0 1 → ‖f (X ξ z t)‖ ≤ M ξ := by
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  obtain ⟨S,hS,_,hSj⟩ := flowPath_representation hN hW hX (T := 1) zero_le_one
  obtain ⟨D,l,hD,hd⟩ := hSj 0
  simp only [norm_iteratedFDeriv_zero] at hd
  obtain ⟨C,k,hC,hf0⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hf0
  obtain ⟨m,hm,hmp,hmb⟩ := EuclidNoiseMoments.proof d b N hb hN 1 zero_le_one
  have hm0 (ξ : N.Ω) : 0 ≤ m ξ :=
    (norm_nonneg _).trans (hmb ξ 0 ⟨le_rfl,zero_le_one⟩)
  have hmp' (p : ℕ) : MemLp m (p : ℝ≥0∞) N.law := by simpa using hmp (p : ℝ≥0)
  let M ξ := C*(1+D)^k*(1+‖z‖+m ξ)^(l*k)
  refine ⟨M,(EuclidCovariance.integrable_shifted_power hmp' hm0
    (1+‖z‖) (by positivity) (l*k)).const_mul _,fun ξ t ht => ?_⟩
  have ha : ‖noisePath (T := 1) hN ξ‖ ≤ m ξ :=
    (ContinuousMap.norm_le _ (hm0 ξ)).mpr fun r => by
      rw [noisePath_apply]; exact hmb ξ r r.2
  have hL : ‖(constPathCLM z : C(Set.Icc (0 : ℝ) 1,EuclidCoords ι d))‖ ≤ ‖z‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun r => by rw [constPathCLM_apply]
  have hnorm : ‖X ξ z t‖ ≤ D*(1+‖z‖+m ξ)^l := by
    let s : Set.Icc (0 : ℝ) 1 := ⟨t,ht⟩
    have he : X ξ z t = S (constPathCLM z + noisePath hN ξ) s := by
      rw [← hS ξ z, flowPath_apply]
    rw [he]
    refine (ContinuousMap.norm_coe_le_norm _ _).trans ((hd _).trans ?_)
    have hb : 1+‖constPathCLM z + noisePath (T := 1) hN ξ‖ ≤ 1+‖z‖+m ξ :=
      by linarith [norm_add_le (constPathCLM z) (noisePath (T := 1) hN ξ), hL, ha]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hD
  have h1 : 1 ≤ (1+‖z‖+m ξ)^l := one_le_pow₀ (by linarith [norm_nonneg z, hm0 ξ])
  have h2 : 1+‖X ξ z t‖ ≤ (1+D)*(1+‖z‖+m ξ)^l := by
    linarith only [h1, hnorm, show (1+D)*(1+‖z‖+m ξ)^l =
      (1+‖z‖+m ξ)^l + D*(1+‖z‖+m ξ)^l by ring]
  refine (hf0 _).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h2 _) hC).trans_eq ?_)
  dsimp [M]
  rw [mul_pow, pow_mul]
  ring

/-- Bound the initial increment of any propagator entry by the Hessian bound
times time. -/
private theorem propagator_increment (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W) {K : ℝ}
    (hK : ∀ z e c, |euclidHess W z e c| ≤ K) (_hK0 : 0 ≤ K) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ ξ z e c t, 0 ≤ t →
        ‖G (ξ,z) t 0 e c - G (ξ,z) 0 0 e c‖ ≤
          (Fintype.card (EuclidCoord ι d) : ℝ)*K*t := by
  let _ := N.space
  intro G hG ξ z e c t ht
  have hd (r : ℝ) : HasDerivAt (fun r => G (ξ,z) r 0 e c)
      (-(∑ k, euclidHess W (X ξ z r) e k * G (ξ,z) r 0 k c)) r :=
    hG.2.2 (ξ,z) 0 r e c
  have hnorm (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      ‖deriv (fun r => G (ξ,z) r 0 e c) r‖ ≤ (Fintype.card (EuclidCoord ι d) : ℝ)*K := by
    rw [(hd r).deriv, norm_neg]
    calc
      _ ≤ ∑ k, ‖euclidHess W (X ξ z r) e k * G (ξ,z) r 0 k c‖ := norm_sum_le _ _
      _ ≤ ∑ _k : EuclidCoord ι d, K := by
        apply sum_le_sum
        intro k _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left
          (propagator_entry_le_one EuclidFlowRegularity.proof EuclidFlowJacobian.proof
            hb hN hW hX G hG ξ z r hr.1 k c) (norm_nonneg _)).trans
          (by simpa [Real.norm_eq_abs] using hK (X ξ z r) e k)
      _ = _ := by simp
  have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hd r).differentiableAt) hnorm
    (show (0 : ℝ) ∈ Set.Icc 0 t from ⟨le_rfl,ht⟩) ⟨ht,le_rfl⟩
  simpa [Real.norm_of_nonneg ht] using h

theorem vector_heat_initial_deriv (he : EuclidHeatEquation.Stmt)
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) {f : EuclidCoords ι d → EuclidCoords ι d}
    (hf : ∀ e, Bg.HasPolynomialJets (fun z => f z e)) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ z c, HasDerivWithinAt (fun t => euclidVectorHeat N X G f t z c)
        (-vectorAction b W f z c) (Set.Ici 0) 0 := by
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  intro G hG z c
  obtain ⟨K,hK⟩ := hW.2.2.2
  have hK' : ∀ z e c, |euclidHess W z e c| ≤ max K 0 :=
    fun z e c => (hK z e c).trans (le_max_left _ _)
  have hinc := propagator_increment hb hN hW hX hK' (le_max_right _ _) G hG
  have hx0 (ξ : N.Ω) : X ξ z 0 = z := by
    rw [(hX.2 ξ z).2 0 le_rfl, (hN.2.2.1 ξ).2]
    simp
  let A (e : EuclidCoord ι d) ξ t := G (ξ,z) t 0 e c - G (ξ,z) 0 0 e c
  let B (e : EuclidCoord ι d) ξ t := f (X ξ z t) e
  have hA (e : EuclidCoord ι d) (ξ : N.Ω) :
      HasDerivAt (A e ξ) (-euclidHess W z e c) 0 := by
    have h := (hG.2.2 (ξ,z) 0 0 e c).sub_const (G (ξ,z) 0 0 e c)
    simpa [A, hx0, hG.2.1, Matrix.one_apply, mul_ite] using h
  have hB (e : EuclidCoord ι d) (ξ : N.Ω) : ContinuousAt (B e ξ) 0 :=
    ((hf e).1.continuous.comp (hX.2 ξ z).1).continuousAt
  have hmA (e : EuclidCoord ι d) (t : ℝ) : Measurable (fun ξ => A e ξ t) :=
    ((propagator_eval_measurable G hG t e c).comp (measurable_id.prodMk measurable_const)).sub
      ((propagator_eval_measurable G hG 0 e c).comp (measurable_id.prodMk measurable_const))
  have hmB (e : EuclidCoord ι d) (t : ℝ) : Measurable (fun ξ => B e ξ t) :=
    (hf e).1.continuous.measurable.comp
      (hX.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
  have hcorr (e : EuclidCoord ι d) : HasDerivWithinAt
      (fun t => ∫ ξ, A e ξ t * B e ξ t ∂N.law)
      (-euclidHess W z e c * f z e) (Set.Ici 0) 0 := by
    obtain ⟨M,hM,hMb⟩ := source_time_majorant hb hN hW hX (hf e) z
    have h := derivative_product_integral_zero (A e) (B e) (fun _ => -euclidHess W z e c)
      (fun ξ => sub_self _) (hA e) (hB e) (hmA e) (hmB e)
      (K := Fintype.card (EuclidCoord ι d) * max K 0) (by positivity)
      (fun ξ t ht => hinc ξ z e c t ht.1.le) M hM hMb
    simpa [B, hx0] using h
  have hscalar := (he d γ b W (fun z => f z c) N X hb hN hW hX (hf c)).2.1 z 0 le_rfl
  have hzero : euclidHeat N X (fun z => f z c) 0 = (fun z => f z c) := by
    funext u
    have h0 (ξ : N.Ω) : X ξ u 0 = u := by
      rw [(hX.2 ξ u).2 0 le_rfl, (hN.2.2.1 ξ).2]
      simp
    unfold euclidHeat
    simp [h0]
  rw [hzero] at hscalar
  have hsum := HasDerivWithinAt.sum (u := univ) (fun e _ => hcorr e)
  have h := hscalar.add hsum
  have hsym (e : EuclidCoord ι d) : euclidHess W z e c = euclidHess W z c e :=
    EuclidInverse.hess_symm hW.2.1 z e c
  have hd : -euclidGenerator b W (fun z => f z c) z +
      ∑ e, -euclidHess W z e c * f z e = -vectorAction b W f z c := by
    simp_rw [hsym]
    simp [vectorAction, neg_mul, sum_neg_distrib]
    ring
  rw [hd] at h
  apply h.congr
  · intro t ht
    have hi (e : EuclidCoord ι d) : Integrable (fun ξ => B e ξ t) N.law :=
      EuclidHeatTools.flow_test_integrable EuclidFlowRegularity.proof hb hN hW hX (hf e) z t ht
    have hg (e : EuclidCoord ι d) : Integrable (fun ξ => G (ξ,z) t 0 e c * B e ξ t) N.law := by
      apply (hi e).norm.mono' (((propagator_eval_measurable G hG t e c).comp
        (measurable_id.prodMk measurable_const)).mul (hmB e t)).aestronglyMeasurable
      exact ae_of_all _ fun ξ => by
        change ‖G (ξ,z) t 0 e c * B e ξ t‖ ≤ ‖B e ξ t‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (propagator_entry_le_one EuclidFlowRegularity.proof EuclidFlowJacobian.proof
            hb hN hW hX G hG ξ z t ht e c)
    have h0i (e : EuclidCoord ι d) : Integrable (fun ξ => G (ξ,z) 0 0 e c * B e ξ t) N.law := by
      simpa only [hG.2.1] using (hi e).const_mul ((1 : Matrix _ _ ℝ) e c)
    have hai (e : EuclidCoord ι d) : Integrable (fun ξ => A e ξ t * B e ξ t) N.law := by
      simp_rw [A, sub_mul]
      exact (hg e).sub (h0i e)
    unfold euclidVectorHeat euclidHeat
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [← integral_finsetSum _ (fun e _ => hai e), ← integral_add (hi c)
      (integrable_finsetSum _ fun e _ => hai e)]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [A, B, sub_mul, sum_sub_distrib, hG.2.1, Matrix.one_apply, ite_mul]
    simp
  · simp [vector_heat_zero hN hX f G hG, hzero, A]

end
end SigmaModel.EuclidVectorHeatTools

