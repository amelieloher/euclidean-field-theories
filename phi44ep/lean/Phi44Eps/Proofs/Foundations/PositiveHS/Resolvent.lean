module

public import Phi44Eps.Proofs.Foundations.PositiveHS.Potential
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.PositiveHS.Drift
import Phi44Eps.Proofs.Foundations.PositiveHS.WeakGenerator
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# The resolvent equation for `𝒥 v`

Paper `paper/phi44eps.tex`, e.upper.resolvent, line 8121. Let `w = (𝒥 v)(x)` and `g = v(x) + (D G 𝒥 v)(x)`. From `E[𝒦(s+r)] v = E[𝒦(s) (E[𝒦(r)] v)(k(s))]` integrated over `r`,
`w(k) - E[w(k(s))] = ∫₀ˢ (E[𝒦(t)] v)(x) dt + E[((𝒦(s) - 1) (𝒥 v)(k(s)))(x)]`.
Divided by `s` this is bounded, and it converges at every point to `v(x) + ((D G - 1) 𝒥 v)(x) = g - w` as `s → 0+`. So `w = (1 - 𝓛)⁻¹ g` by `eq_resolvent_of_weak_derivative`. The paper obtains the
equation from Duhamel's formula and the Markov property instead (lines 8153–8159).
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Matrix Topology InnerProductSpace

namespace Phi44Eps.Proofs.PositiveHS

variable {X : Type} [Fintype X] [DecidableEq X]

namespace IsModel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B D Pbar : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {V : (X → ℝ) → ℝ}
  {W : X → ℝ≥0 → Ω → ℝ} {Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ} {K : Ω → (X → ℝ) → ℝ≥0 → Matrix X X ℝ}

public theorem continuous_potential (h : IsModel B D Pbar G V W P Φ K) : Continuous (potential P K) := h.mean.1.continuous_timeIntegral h.mean.2

public theorem potential_bounds (h : IsModel B D Pbar G V W P Φ K) (k : X → ℝ) (a b : X) : 0 ≤ potential P K k a b ∧ potential P K k a b ≤ (1 - Pbar)⁻¹ a b :=
  h.mean.1.timeIntegral_bounds h.mean.2 k a b

/-- `|(𝒥 v)(x)|` is bounded. -/
private theorem abs_potential_le (h : IsModel B D Pbar G V W P Φ K) (v k : X → ℝ) (x : X) : |(potential P K k *ᵥ v) x| ≤ ∑ a, ∑ b, (1 - Pbar)⁻¹ a b * |v b| := by
  have hn (a b : X) : 0 ≤ (1 - Pbar)⁻¹ a b := (h.potential_bounds 0 a b).1.trans (h.potential_bounds 0 a b).2
  rw [Matrix.mulVec_apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans
    (Finset.single_le_sum (f := fun a => ∑ b, (1 - Pbar)⁻¹ a b * |v b|) (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hn a b) (abs_nonneg _)) (Finset.mem_univ x)))
  rw [abs_mul, abs_of_nonneg (h.potential_bounds k x b).1]
  exact mul_le_mul_of_nonneg_right (h.potential_bounds k x b).2 (abs_nonneg _)

private theorem continuous_potential_mulVec (h : IsModel B D Pbar G V W P Φ K) (v : X → ℝ) : Continuous fun k => potential P K k *ᵥ v :=
  h.continuous_potential.matrix_mulVec continuous_const

/-- `∫₀^∞ E[𝒦(s+r)] v dr = E[𝒦(s) (𝒥 v)(k(s))]`. -/
private theorem integral_shift (h : IsModel B D Pbar G V W P Φ K) (v k : X → ℝ) (x : X) (s : ℝ≥0) :
    Integrable (fun ω => (K ω k s *ᵥ (potential P K (Φ ω k s) *ᵥ v)) x) P ∧
      ∫ r in Ioi (0 : ℝ), (meanTangent P K (s + r.toNNReal) k *ᵥ v) x = ∫ ω, (K ω k s *ᵥ (potential P K (Φ ω k s) *ᵥ v)) x ∂P := by
  obtain ⟨hdecay, hmean⟩ := h.mean
  obtain ⟨c, hc, hdec⟩ := hdecay.exists_rate
  let N : ℝ → Ω → ℝ := fun r ω => (K ω k s *ᵥ (meanTangent P K r.toNNReal (Φ ω k s) *ᵥ v)) x
  have hK (a : X) : AEStronglyMeasurable (fun ω => K ω k s x a) P := (h.integrable_tangent s k x a).aestronglyMeasurable
  have hNm : AEStronglyMeasurable (uncurry N) ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    have h1 (a b : X) : AEStronglyMeasurable (fun p : ℝ × Ω => meanTangent P K p.1.toNNReal (Φ p.2 k s) a b) ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
      have h2 : AEMeasurable (fun p : ℝ × Ω => (Φ p.2 k s, p.1.toNNReal)) ((volume.restrict (Ioi (0 : ℝ))).prod P) :=
        ((h.aemeasurable_flow k s).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).prodMk (measurable_real_toNNReal.comp measurable_fst).aemeasurable
      exact ((hmean.matrix_elem a b).measurable.comp_aemeasurable h2).aestronglyMeasurable
    change AEStronglyMeasurable (fun p : ℝ × Ω => ∑ a, K p.2 k s x a * ∑ b, meanTangent P K p.1.toNNReal (Φ p.2 k s) a b * v b) _
    refine Finset.aestronglyMeasurable_fun_sum _ fun a _ => ((hK a).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul ?_
    exact Finset.aestronglyMeasurable_fun_sum _ fun b _ => (h1 a b).mul aestronglyMeasurable_const
  have hNi : Integrable (uncurry N) ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    have h2 : Integrable (fun t : ℝ => Real.exp (-c * t)) (volume.restrict (Ioi 0)) := exp_neg_integrableOn_Ioi 0 hc
    refine ((h2.mul_prod (integrable_const (μ := P) (∑ _a : X, ∑ b, |v b|)))).mono' hNm ?_
    have h3 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < t := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h3] with p hp
    change |∑ a, K p.2 k s x a * ∑ b, meanTangent P K p.1.toNNReal (Φ p.2 k s) a b * v b| ≤ _
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ((h.isDecaying p.2).abs_le_one k s x a)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    have h4 := hdec (Φ p.2 k s) p.1.toNNReal a b
    rw [Real.coe_toNNReal p.1 (le_of_lt hp)] at h4
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  have hinner (ω : Ω) : ∫ r in Ioi (0 : ℝ), N r ω = (K ω k s *ᵥ (potential P K (Φ ω k s) *ᵥ v)) x := by
    have h1 (a : X) := timeIntegral_mulVec (M := fun k t => meanTangent P K t k) (hdecay.integrable hmean (Φ ω k s)) v a
    change ∫ r in Ioi (0 : ℝ), ∑ a, K ω k s x a * (meanTangent P K r.toNNReal (Φ ω k s) *ᵥ v) a = ∑ a, K ω k s x a * (potential P K (Φ ω k s) *ᵥ v) a
    rw [integral_finsetSum _ fun a _ => (h1 a).1.const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    exact congrArg _ (h1 a).2.symm
  refine ⟨hNi.integral_prod_right.congr (ae_of_all _ hinner), ?_⟩
  simp only [h.mean_add v s _ k x, ← hinner]
  exact integral_integral_swap hNi

/-- The difference of `w` and its mean at the time `s`. -/
private theorem potential_sub_average (h : IsModel B D Pbar G V W P Φ K) (v k : X → ℝ) (x : X) (s : ℝ≥0) :
    (potential P K k *ᵥ v) x - flowAverage Φ P s (fun k => (potential P K k *ᵥ v) x) k =
      (∫ t in (0 : ℝ)..s, (meanTangent P K t.toNNReal k *ᵥ v) x) + ∫ ω, ((K ω k s - 1) *ᵥ (potential P K (Φ ω k s) *ᵥ v)) x ∂P := by
  obtain ⟨hdecay, hmean⟩ := h.mean
  obtain ⟨h1, h2⟩ := h.integral_shift v k x s
  obtain ⟨h3, h4⟩ := timeIntegral_mulVec (M := fun k t => meanTangent P K t k) (hdecay.integrable hmean k) v x
  have hw : Integrable (fun ω => (potential P K (Φ ω k s) *ᵥ v) x) P := by
    refine (integrable_const (∑ a, ∑ b, (1 - Pbar)⁻¹ a b * |v b|)).mono' ?_ (ae_of_all _ fun ω => h.abs_potential_le v _ x)
    exact (((continuous_apply x).comp (h.continuous_potential_mulVec v)).measurable.comp_aemeasurable (h.aemeasurable_flow k s)).aestronglyMeasurable
  have h5 : (potential P K k *ᵥ v) x = (∫ t in (0 : ℝ)..s, (meanTangent P K t.toNNReal k *ᵥ v) x) + ∫ ω, (K ω k s *ᵥ (potential P K (Φ ω k s) *ᵥ v)) x ∂P := by
    rw [← h2]
    refine h4.trans ?_
    have h6 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := s) h3 (h3.mono_set (Ioi_subset_Ioi s.2))
    rw [← h6]
    congr 1
    have h7 := (measurePreserving_add_right volume (s : ℝ)).setIntegral_preimage_emb (measurableEmbedding_addRight _)
      (fun t : ℝ => (meanTangent P K t.toNNReal k *ᵥ v) x) (Ioi (s : ℝ))
    have h8 : (fun r : ℝ => r + s) ⁻¹' Ioi (s : ℝ) = Ioi 0 := by
      ext r
      simp
    rw [h8] at h7
    rw [← h7]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [Real.toNNReal_add (le_of_lt hr) (NNReal.coe_nonneg s), Real.toNNReal_coe, add_comm]
  rw [h5, flowAverage, add_sub_assoc, ← integral_sub h1 hw]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]

omit [IsProbabilityMeasure P] in
/-- `𝒦(s) - 1` is of the order `s`. -/
private theorem abs_tangent_sub_one_le (h : IsModel B D Pbar G V W P Φ K) (ω : Ω) (k : X → ℝ) (s : ℝ≥0) (a b : X) :
    |(K ω k s - 1) a b| ≤ (∑ z, (Pbar z b + 1)) * s := by
  rw [Matrix.sub_apply, h.equation ω k s a b, add_sub_cancel_left]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (s : ℝ)) (C := ∑ z, (Pbar z b + 1))
    (f := fun r => (K ω k r.toNNReal * (D * G (Φ ω k r.toNNReal) - 1)) a b) fun r _ => ?_
  · rwa [sub_zero, NNReal.abs_eq] at h1
  · rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((h.isDecaying ω).abs_le_one k _ a z)).trans (Perturbation.abs_entry_le h.energy _ z b)

private theorem tendsto_average {f : ℝ → ℝ} (hf : Continuous f) : Tendsto (fun s : ℝ => s⁻¹ * ∫ t in (0 : ℝ)..s, f t) (𝓝[>] 0) (𝓝 (f 0)) := by
  have h1 : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, f t) (f 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h2 := h1.tendsto_slope_zero_right
  simpa using h2

/-- The convergence of the quotient at one point. -/
private theorem tendsto_quotient (h : IsModel B D Pbar G V W P Φ K) (v k : X → ℝ) (x : X) :
    Tendsto (fun s : ℝ => s⁻¹ * ((potential P K k *ᵥ v) x - flowAverage Φ P s.toNNReal (fun k => (potential P K k *ᵥ v) x) k)) (𝓝[>] 0)
      (𝓝 (v x + ((D * G k * potential P K k) *ᵥ v) x - (potential P K k *ᵥ v) x)) := by
  obtain ⟨hdecay, hmean⟩ := h.mean
  have hcm : Continuous fun t : ℝ => (meanTangent P K t.toNNReal k *ᵥ v) x := by
    have h1 : Continuous fun t : ℝ => meanTangent P K t.toNNReal k := hmean.comp (continuous_const.prodMk continuous_real_toNNReal)
    exact (continuous_apply x).comp (h1.matrix_mulVec continuous_const)
  have hK0 (ω : Ω) : K ω k 0 = 1 := by
    ext a b
    rw [h.equation ω k 0 a b, NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
  have hm0 : (meanTangent P K (0 : ℝ).toNNReal k *ᵥ v) x = v x := by
    have h1 : meanTangent P K (0 : ℝ).toNNReal k = 1 := by
      ext a b
      simp only [meanTangent, Real.toNNReal_zero, hK0, integral_const, probReal_univ, one_smul]
    rw [h1, Matrix.one_mulVec]
  have hlim1 := tendsto_average hcm
  rw [hm0] at hlim1
  have hΦ (ω : Ω) : Continuous fun s : ℝ => Φ ω k s.toNNReal := (h.continuous ω).comp (continuous_const.prodMk continuous_real_toNNReal)
  have hKs (ω : Ω) : Continuous fun s : ℝ => K ω k s.toNNReal := (h.continuous_tangent ω).comp (continuous_const.prodMk continuous_real_toNNReal)
  have hGc := Perturbation.continuous_G h.energy
  let C := ∑ a, ∑ b, (1 - Pbar)⁻¹ a b * |v b|
  -- the second part, by dominated convergence
  have hlim2 : Tendsto (fun s : ℝ => ∫ ω, s⁻¹ * ((K ω k s.toNNReal - 1) *ᵥ (potential P K (Φ ω k s.toNNReal) *ᵥ v)) x ∂P) (𝓝[>] 0)
      (𝓝 (∫ _ω : Ω, ((D * G k - 1) *ᵥ (potential P K k *ᵥ v)) x ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∑ b, (∑ z, (Pbar z b + 1)) * C) (Eventually.of_forall fun s => ?_)
      (eventually_mem_nhdsWithin.mono fun s hs => ae_of_all _ fun ω => ?_) (integrable_const _) (ae_of_all _ fun ω => ?_)
    · refine AEStronglyMeasurable.const_mul ?_ _
      change AEStronglyMeasurable (fun ω => ∑ b, (K ω k s.toNNReal - 1) x b * (potential P K (Φ ω k s.toNNReal) *ᵥ v) b) P
      refine Finset.aestronglyMeasurable_fun_sum _ fun b _ => AEStronglyMeasurable.mul ?_ ?_
      · exact (h.integrable_tangent s.toNNReal k x b).aestronglyMeasurable.sub aestronglyMeasurable_const
      · exact (((continuous_apply b).comp (h.continuous_potential_mulVec v)).measurable.comp_aemeasurable (h.aemeasurable_flow k _)).aestronglyMeasurable
    · have hs0 : (0 : ℝ) < s := hs
      rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      have h1 := h.abs_tangent_sub_one_le ω k s.toNNReal x b
      rw [Real.coe_toNNReal s hs0.le] at h1
      have h2 := h.abs_potential_le v (Φ ω k s.toNNReal) b
      rw [← mul_assoc, norm_mul, norm_mul, Real.norm_of_nonneg (inv_pos.2 hs0).le]
      refine mul_le_mul ?_ h2 (norm_nonneg _) (Finset.sum_nonneg fun z _ => add_nonneg (Perturbation.Pbar_nonneg h.energy z b) zero_le_one)
      rw [inv_mul_le_iff₀ hs0, mul_comm s]
      exact h1
    · have h1 (b : X) : Tendsto (fun s : ℝ => s⁻¹ * (K ω k s.toNNReal - 1) x b) (𝓝[>] 0) (𝓝 ((D * G k - 1) x b)) := by
        have h2 : Continuous fun r : ℝ => (K ω k r.toNNReal * (D * G (Φ ω k r.toNNReal) - 1)) x b :=
          ((hKs ω).matrix_mul ((continuous_const.matrix_mul (hGc.comp (hΦ ω))).sub continuous_const)).matrix_elem x b
        have h3 := tendsto_average h2
        rw [Real.toNNReal_zero, hK0, h.start, one_mul] at h3
        refine h3.congr' (eventually_mem_nhdsWithin.mono fun s hs => ?_)
        have hs0 : (0 : ℝ) < s := hs
        beta_reduce
        rw [Matrix.sub_apply, h.equation ω k s.toNNReal x b, add_sub_cancel_left, Real.coe_toNNReal s hs0.le]
      have h4 (b : X) : Tendsto (fun s : ℝ => (potential P K (Φ ω k s.toNNReal) *ᵥ v) b) (𝓝[>] 0) (𝓝 ((potential P K k *ᵥ v) b)) := by
        have h5 := (((continuous_apply b).comp (h.continuous_potential_mulVec v)).comp (hΦ ω)).tendsto 0
        simp only [comp_apply, Real.toNNReal_zero, h.start] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      have h6 := tendsto_finsetSum Finset.univ fun b _ => (h1 b).mul (h4 b)
      refine h6.congr fun s => ?_
      rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  rw [integral_const, probReal_univ, one_smul] at hlim2
  have hlim := hlim1.add hlim2
  have e : v x + ((D * G k - 1) *ᵥ (potential P K k *ᵥ v)) x = v x + ((D * G k * potential P K k) *ᵥ v) x - (potential P K k *ᵥ v) x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply, add_sub_assoc]
  rw [e] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun s hs => ?_)
  have hs0 : (0 : ℝ) < s := hs
  beta_reduce
  rw [h.potential_sub_average v k x s.toNNReal, Real.coe_toNNReal s hs0.le, integral_const_mul, mul_add]

/-- The quotient is bounded. -/
private theorem exists_quotient_bound (h : IsModel B D Pbar G V W P Φ K) (v : X → ℝ) (x : X) : ∃ C : ℝ, ∀ (k : X → ℝ) (s : ℝ), 0 < s →
    |s⁻¹ * ((potential P K k *ᵥ v) x - flowAverage Φ P s.toNNReal (fun k => (potential P K k *ᵥ v) x) k)| ≤ C := by
  let C := ∑ a, ∑ b, (1 - Pbar)⁻¹ a b * |v b|
  let C₂ := ∑ b, (∑ z, (Pbar z b + 1)) * C
  refine ⟨(∑ b, |v b|) + C₂, fun k s hs => ?_⟩
  rw [h.potential_sub_average v k x s.toNNReal, Real.coe_toNNReal s hs.le, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs]
  have b1 : |∫ t in (0 : ℝ)..s, (meanTangent P K t.toNNReal k *ᵥ v) x| ≤ (∑ b, |v b|) * s := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := ∑ b, |v b|) (f := fun t => (meanTangent P K t.toNNReal k *ᵥ v) x) fun t _ => ?_
    · rwa [sub_zero, abs_of_pos hs] at h1
    · rw [Matrix.mulVec_apply_eq_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h.mean.1.abs_le_one k t.toNNReal x b)
  have b2 : |∫ ω, ((K ω k s.toNNReal - 1) *ᵥ (potential P K (Φ ω k s.toNNReal) *ᵥ v)) x ∂P| ≤ C₂ * s := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (C := C₂ * s) (f := fun ω => ((K ω k s.toNNReal - 1) *ᵥ (potential P K (Φ ω k s.toNNReal) *ᵥ v)) x) (ae_of_all _ fun ω => ?_)
    · rwa [probReal_univ, mul_one] at h1
    · rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      have h2 := h.abs_tangent_sub_one_le ω k s.toNNReal x b
      rw [Real.coe_toNNReal s hs.le] at h2
      rw [norm_mul, mul_right_comm]
      exact mul_le_mul h2 (h.abs_potential_le v _ b) (norm_nonneg _) ((abs_nonneg _).trans h2)
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
  ring

/-- **The resolvent equation.** -/
public theorem resolvent_equation (h : IsModel B D Pbar G V W P Φ K) (v : X → ℝ) (x : X) :
    ∃ (h₁ : MemLp (fun k => (potential P K k *ᵥ v) x) 2 (gibbsMeasure V)) (h₂ : MemLp (fun k => v x + ((D * G k * potential P K k) *ᵥ v) x) 2 (gibbsMeasure V)),
      h₁.toLp = diffusionResolvent B (gibbsMeasure V) 1 h₂.toLp := by
  have hprob := h.energy.energy.isProbabilityMeasure
  have hc1 : Continuous fun k => (potential P K k *ᵥ v) x := (continuous_apply x).comp (h.continuous_potential_mulVec v)
  have hc2 : Continuous fun k => v x + ((D * G k * potential P K k) *ᵥ v) x := by
    have h1 : Continuous fun k => D * G k * potential P K k := (continuous_const.matrix_mul (Perturbation.continuous_G h.energy)).matrix_mul h.continuous_potential
    exact continuous_const.add ((continuous_apply x).comp (h1.matrix_mulVec continuous_const))
  obtain ⟨C, hC⟩ := h.exists_quotient_bound v x
  let C₁ := ∑ a, ∑ b, (1 - Pbar)⁻¹ a b * |v b|
  have hw (k : X → ℝ) : |(potential P K k *ᵥ v) x| ≤ C₁ := h.abs_potential_le v k x
  have hg (k : X → ℝ) : |v x + ((D * G k * potential P K k) *ᵥ v) x| ≤ C + C₁ := by
    have h1 := le_of_tendsto (h.tendsto_quotient v k x).abs (eventually_mem_nhdsWithin.mono fun s hs => hC k s hs)
    have h2 := (abs_add_le (v x + ((D * G k * potential P K k) *ᵥ v) x - (potential P K k *ᵥ v) x) ((potential P K k *ᵥ v) x)).trans (add_le_add h1 (hw k))
    rwa [sub_add_cancel] at h2
  have h₁ : MemLp (fun k => (potential P K k *ᵥ v) x) 2 (gibbsMeasure V) := MemLp.of_bound hc1.aestronglyMeasurable C₁ (ae_of_all _ hw)
  have h₂ : MemLp (fun k => v x + ((D * G k * potential P K k) *ᵥ v) x) 2 (gibbsMeasure V) := MemLp.of_bound hc2.aestronglyMeasurable (C + C₁) (ae_of_all _ hg)
  refine ⟨h₁, h₂, ?_⟩
  have hprop := (diffusionSemigroupProperties X B V h.isUnit_det h.energy.energy.contDiff (gibbsMeasure V) rfl hprob).2
  rw [(hprop h₂.toLp).2.2.2.2.2.2 1 one_pos]
  refine eq_resolvent_of_weak_derivative (S := diffusionSemigroup B (gibbsMeasure V)) (fun f s t => (hprop f).2.2.1 s t) (fun f h t => (hprop f).2.2.2.1 t h)
    (fun f => (hprop f).2.2.2.2.1) (fun f => (hprop f).2.2.2.2.2.1) (fun f => by simp [diffusionSemigroup]) fun ζ => ?_
  -- the weak derivative at the time zero
  have hζ : Integrable ζ (gibbsMeasure V) := (Lp.memLp ζ).integrable one_le_two
  have hsd := (diffusionSemigroupOfDynamics X B V h.isUnit_det h.energy.energy Ω P W).2 Φ h.flow _ h₁
  let q : ℝ → (X → ℝ) → ℝ := fun s k => s⁻¹ * ((potential P K k *ᵥ v) x - flowAverage Φ P s.toNNReal (fun k => (potential P K k *ᵥ v) x) k)
  have hq (s : ℝ) (hs : 0 < s) : s⁻¹ * ⟪ζ, diffusionSemigroup B (gibbsMeasure V) s h₁.toLp - h₁.toLp⟫_ℝ = ∫ k, -(ζ k * q s k) ∂gibbsMeasure V := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    have h3 := hsd s.toNNReal
    rw [Real.coe_toNNReal s hs.le] at h3
    filter_upwards [h3, h₁.coeFn_toLp, Lp.coeFn_sub (diffusionSemigroup B (gibbsMeasure V) s h₁.toLp) h₁.toLp] with k h4 h5 h6
    rw [h6, Pi.sub_apply, h4.2, h5]
    simp only [q, RCLike.inner_apply, conj_trivial]
    ring
  have hlim : Tendsto (fun s : ℝ => ∫ k, -(ζ k * q s k) ∂gibbsMeasure V) (𝓝[>] 0)
      (𝓝 (∫ k, -(ζ k * (v x + ((D * G k * potential P K k) *ᵥ v) x - (potential P K k *ᵥ v) x)) ∂gibbsMeasure V)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => |ζ k| * C) (eventually_mem_nhdsWithin.mono fun s hs => ?_)
      (eventually_mem_nhdsWithin.mono fun s hs => ae_of_all _ fun k => ?_) (hζ.abs.mul_const C) (ae_of_all _ fun k => ((h.tendsto_quotient v k x).const_mul (ζ k)).neg)
    · have hs0 : (0 : ℝ) < s := hs
      have h3 : AEStronglyMeasurable (flowAverage Φ P s.toNNReal fun k => (potential P K k *ᵥ v) x) (gibbsMeasure V) :=
        (Lp.aestronglyMeasurable _).congr ((hsd s.toNNReal).mono fun k hk => hk.2)
      exact (hζ.aestronglyMeasurable.mul ((hc1.aestronglyMeasurable.sub h3).const_mul _)).neg
    · rw [norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hC k s hs) (abs_nonneg _)
  have hend : ⟪ζ, h₁.toLp - h₂.toLp⟫_ℝ = ∫ k, -(ζ k * (v x + ((D * G k * potential P K k) *ᵥ v) x - (potential P K k *ᵥ v) x)) ∂gibbsMeasure V := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp, Lp.coeFn_sub h₁.toLp h₂.toLp] with k h4 h5 h6
    rw [h6, Pi.sub_apply, h4, h5]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hend]
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun s hs => (hq s hs).symm)

end IsModel

end Phi44Eps.Proofs.PositiveHS
