module

public import SigmaModel.Proofs.Euclid.ParamMoments.UniformMoments
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Convergence of finite-time means by synchronous contraction

P2:L2635, with fixed initial Gibbs law and stationary comparison law.
For EuclidParamMeanLimit.
-/

public section

open MeasureTheory Finset Filter Set
open scoped ENNReal NNReal Topology

namespace SigmaModel.ParamMoments

noncomputable section

private theorem uniformLp_comp {I Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} {f : I → S → ℝ} {g : I → Ω → S}
    (hf : UniformLp ν f) (hg : ∀ i, MeasurePreserving (g i) μ ν) :
    UniformLp μ (fun i => f i ∘ g i) := by
  refine ⟨fun i => (hf.measurable i).comp_measurePreserving (hg i), fun p hp => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.bound p hp
  refine ⟨C,hC,fun i => ?_⟩
  have h := eLpNorm_map_measure (p := (p : ℝ≥0∞))
    (μ := μ) (g := f i) (by rw [(hg i).map_eq]; exact hf.measurable i)
    (hg i).measurable.aemeasurable
  rw [(hg i).map_eq] at h
  rw [← h]
  exact hb i

private theorem uniformLp_fixed {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : ∀ p : ℝ≥0, 1 ≤ p → MemLp f p μ) :
    UniformLp μ (fun (_ : I) => f) :=
  ⟨fun _ => (hf 1 le_rfl).aestronglyMeasurable,
    fun p hp => ⟨eLpNorm f p μ, (hf p hp).eLpNorm_lt_top, fun _ => le_rfl⟩⟩

theorem uniformLp_integral_bound {I Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : I → Ω → E} (hf : UniformLp μ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (f i) μ ∧ ∫ q, ‖f i q‖ ∂μ ≤ C := by
  obtain ⟨C,hC,hb⟩ := hf.bound 1 le_rfl
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun i => ?_⟩
  have hm := hf.memLp 1 le_rfl i
  refine ⟨memLp_one_iff_integrable.mp hm, ?_⟩
  rw [← lpNorm_one_eq_integral_norm hm.aestronglyMeasurable]
  exact (ENNReal.toReal_le_toReal hm.eLpNorm_ne_top hC.ne).mpr (hb i)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] in
private theorem polynomial_lipschitz {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x y,
      ‖f x - f y‖ ≤ C * (1 + hilbertNorm x + hilbertNorm y) ^ k * hilbertNorm (x-y) := by
  obtain ⟨C,k,hC,hb⟩ := hf.2 1
  refine ⟨C,k,hC,fun x y => ?_⟩
  let R := hilbertNorm x + hilbertNorm y
  have hx : x ∈ Metric.closedBall (0 : EuclidCoords ι d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_hilbertNorm x).trans (le_add_of_nonneg_right (hilbertNorm_nonneg y))
  have hy : y ∈ Metric.closedBall (0 : EuclidCoords ι d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_hilbertNorm y).trans (le_add_of_nonneg_left (hilbertNorm_nonneg x))
  have hp : ∀ z ∈ Metric.closedBall (0 : EuclidCoords ι d) R,
      ‖fderiv ℝ f z‖ ≤ C * (1 + R) ^ k := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [← norm_iteratedFDeriv_one]
    exact (hb z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hz) _) hC)
  have h := (convex_closedBall (0 : EuclidCoords ι d) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.1.differentiable (by simp) z) hp hy hx
  have h' := h.trans (mul_le_mul_of_nonneg_left (norm_le_hilbertNorm _) (mul_nonneg hC (pow_nonneg
    (add_nonneg zero_le_one (add_nonneg (hilbertNorm_nonneg x) (hilbertNorm_nonneg y))) _)))
  simpa only [R, ← add_assoc] using h'

/-- Contraction towards an invariant path gives convergence of a polynomially
growing test, initialized at any fixed Gibbs law. -/
theorem stationary_mean_limit (inp : MomentInputs)
    {γ b : ℝ} {W W₀ f : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hW₀ : EuclidPotential W₀ γ) (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f) :
    letI := N.space
    Tendsto (fun t => ∫ q : EuclidCoords ι d × N.Ω, f (X q.2 q.1 t)
      ∂((euclidLaw b W₀).prod N.law)) atTop (𝓝 (∫ z, f z ∂euclidLaw b W)) := by
  let _ := N.space
  let μ := euclidLaw b W₀
  let ρ := euclidLaw b W
  have hμ := (inp.normalize d γ b W₀ hb hW₀).2.2.1
  have hρ := (inp.normalize d γ b W hb hW).2.2.1
  have hν := hN.1
  let joint := (μ.prod ρ).prod N.law
  let I := Set.Ici (0:ℝ)
  let Q := (EuclidCoords ι d × EuclidCoords ι d) × N.Ω
  let a : Q → EuclidCoords ι d × N.Ω := fun q => (q.1.1,q.2)
  let v : Q → EuclidCoords ι d × N.Ω := fun q => (q.1.2,q.2)
  have ha : MeasurePreserving a joint (μ.prod N.law) :=
    measurePreserving_fst.prod (MeasurePreserving.id _)
  have hv : MeasurePreserving v joint (ρ.prod N.law) :=
    measurePreserving_snd.prod (MeasurePreserving.id _)
  let Y (t : I) (q : EuclidCoords ι d × N.Ω) := X q.2 q.1 t.1
  have hY (t : I) : Measurable (Y t) := hX.1.comp
    (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
  have hYp (t : I) : MeasurePreserving (Y t) (ρ.prod N.law) ρ :=
    ⟨hY t, inp.invariant d γ b W N X hb hN hW hX t.1 t.2⟩
  have hU₀ : UniformLp joint (fun (_ : I) (q : Q) => hilbertNorm q.1.1) :=
    uniformLp_comp (g := fun _ q => (a q).1)
      (uniformLp_fixed fun p _ => lawNorm_memLp inp.normalize hb hW₀ p)
      (fun _ => measurePreserving_fst.comp ha)
  have hU₁ : UniformLp joint (fun (_ : I) (q : Q) => hilbertNorm q.1.2) :=
    uniformLp_comp (g := fun _ q => (v q).1)
      (uniformLp_fixed fun p _ => lawNorm_memLp inp.normalize hb hW p)
      (fun _ => measurePreserving_fst.comp hv)
  have hS : UniformLp joint (fun (t : I) (q : Q) => hilbertNorm (Y t (v q))) :=
    uniformLp_comp (g := fun t q => Y t (v q))
      (uniformLp_fixed fun p _ => lawNorm_memLp inp.normalize hb hW p)
      (fun t => (hYp t).comp hv)
  have hdiff (t : I) (q : Q) : hilbertNorm (Y t (a q) - Y t (v q)) ≤
      Real.exp (-γ*t.1) * (hilbertNorm q.1.1 + hilbertNorm q.1.2) :=
    (inp.contraction d γ b W N X hb hN hW hX q.2 q.1.1 q.1.2 t.1 t.2).trans
      (mul_le_mul_of_nonneg_left (hilbertNorm_sub_le _ _) (Real.exp_pos _).le)
  have hA : UniformLp joint (fun (t : I) (q : Q) => hilbertNorm (Y t (a q))) := by
    apply ((hU₀.add hU₁).add hS).mono
    · exact fun t => (continuous_hilbertNorm.measurable.comp
        ((hY t).comp ha.measurable)).aestronglyMeasurable
    · intro t
      filter_upwards [] with q
      have hE : Real.exp (-γ*t.1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hW.1.le) t.2)
      have htri := hilbertNorm_add_le (Y t (a q)-Y t (v q)) (Y t (v q))
      rw [sub_add_cancel] at htri
      have h := htri.trans (add_le_add ((hdiff t q).trans
        (mul_le_of_le_one_left
          (add_nonneg (hilbertNorm_nonneg _) (hilbertNorm_nonneg _)) hE)) le_rfl)
      exact (abs_of_nonneg (hilbertNorm_nonneg _)).le.trans (h.trans (le_abs_self _))
  obtain ⟨C,k,hC,hLip⟩ := polynomial_lipschitz hf
  let B (t : I) (q : Q) := C * (1 + hilbertNorm (Y t (a q)) + hilbertNorm (Y t (v q))) ^ k *
    (hilbertNorm q.1.1 + hilbertNorm q.1.2)
  have hB : UniformLp joint B :=
    ((UniformLp.const C).mul ((((UniformLp.const 1).add hA).add hS).pow k)).mul (hU₀.add hU₁)
  obtain ⟨D,hD,hDb⟩ := uniformLp_integral_bound hB
  have hbound (t : I) (q : Q) : ‖f (Y t (a q)) - f (Y t (v q))‖ ≤ Real.exp (-γ*t.1) * B t q := by
    refine (hLip _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left (hdiff t q)
      (mul_nonneg hC (pow_nonneg (add_nonneg (add_nonneg zero_le_one
        (hilbertNorm_nonneg (Y t (a q)))) (hilbertNorm_nonneg (Y t (v q)))) k))
    dsimp [B]
    convert h using 1
    ring
  have hmean (t : I) : ‖(∫ q, f (Y t q) ∂(μ.prod N.law)) - ∫ z, f z ∂ρ‖ ≤
      Real.exp (-γ*t.1) * D := by
    have hfm : Measurable f := hf.1.continuous.measurable
    have hinv := (hYp t).comp hv
    have h1 := integral_map (μ := joint) ha.measurable.aemeasurable
      (f := f ∘ Y t) (hfm.comp (hY t)).aestronglyMeasurable
    rw [ha.map_eq] at h1
    have h2 := integral_map (μ := joint) hinv.measurable.aemeasurable hfm.aestronglyMeasurable
    rw [hinv.map_eq] at h2
    change ‖(∫ q, (f ∘ Y t) q ∂(μ.prod N.law)) - ∫ z, f z ∂ρ‖ ≤ _
    rw [h1,h2]
    have hfb := ((inp.normalize d γ b W hb hW).2.2.2 f hf 1).integrable (by norm_num)
    have hfs : Integrable (f ∘ Y t ∘ v) joint := hinv.integrable_comp_of_integrable hfb
    have hdiffi : Integrable (fun q => f (Y t (a q)) - f (Y t (v q))) joint :=
      ((hDb t).1.const_mul (Real.exp (-γ*t.1))).mono
        (((hfm.comp ((hY t).comp ha.measurable)).sub
          (hfm.comp hinv.measurable)).aestronglyMeasurable)
        (.of_forall fun q => (hbound t q).trans (le_abs_self _))
    have hfa : Integrable (fun q => f (Y t (a q))) joint := by
      convert hdiffi.add hfs using 1
      funext q
      simp [Function.comp_def]
    change ‖(∫ q, f (Y t (a q)) ∂joint) - ∫ q, (f ∘ Y t ∘ v) q ∂joint‖ ≤ _
    rw [← integral_sub hfa hfs]
    apply (norm_integral_le_integral_norm _).trans
    have hi : Integrable (fun q => Real.exp (-γ*t.1) * ‖B t q‖) joint :=
      (hDb t).1.norm.const_mul _
    refine (integral_mono hdiffi.norm hi (fun q => (hbound t q).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hDb t).2 (Real.exp_pos _).le
  have hE : Tendsto (fun t : ℝ => Real.exp (-γ*t) * D) atTop (𝓝 0) := by
    have hdecay := (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hW.1)).mpr tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hdecay).mul_const D
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_nhds] at hE
  filter_upwards [eventually_ge_atTop (0:ℝ), hE ε hε] with t ht h
  rw [dist_eq_norm, sub_zero] at h
  exact (hmean ⟨t,ht⟩).trans_lt ((le_abs_self _).trans_lt h)

end

end SigmaModel.ParamMoments

