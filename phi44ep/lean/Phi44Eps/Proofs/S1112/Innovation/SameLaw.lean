module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.Foundations.ItoMean.Gaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-!
# Two additive noises with the same covariance have the same law

Paper `paper/phi44eps.tex`, line 3936: "its increments are Gaussian and independent of the past. This proves the lemma." An additive noise is a Gaussian process, and its covariance is
determined by `S`. So the finite linear combinations of the values of two additive noises with the same `S` have the same laws, also if the noises belong to different filtrations. The proof
that an additive noise is a Gaussian process follows `S9/ChainEquation/SiteNoise.lean`, where `S = 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Phi44Eps.Proofs.ObsInnovation

variable {X Ω : Type} [Fintype X] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℝ m} {S : ℝ → Matrix X X ℝ} {T : ℝ}
  {B : ℝ → Ω → X → ℝ}

/-- The time `t`, stopped at `T`. -/
private noncomputable def stopAt (T : ℝ) (t : ℝ≥0) : ℝ := min t T

private theorem stopAt_mem (hT : 0 ≤ T) (t : ℝ≥0) : stopAt T t ∈ Icc 0 T := ⟨le_min t.coe_nonneg hT, min_le_right _ _⟩

private theorem stopAt_mono {s t : ℝ≥0} (h : s ≤ t) : stopAt T s ≤ stopAt T t := min_le_min_right _ (NNReal.coe_le_coe.2 h)

omit [IsProbabilityMeasure P] in
private theorem hasIndepIncrements [IsProbabilityMeasure P] (hT : 0 ≤ T) (hB : IsAdditiveNoise 𝓖 S T B P) : HasIndepIncrements (fun (t : ℝ≥0) ω => B (stopAt T t) ω) P := by
  intro n t ht
  rw [iIndepFun_iff]
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro f hf
    have hmem : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [Finset.set_biInter_insert, Finset.prod_insert hmem, ← ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    have h1 := hB.indep (stopAt T (t a.castSucc)) (stopAt T (t a.succ)) (stopAt_mem hT _).1 (stopAt_mono (ht (Fin.castSucc_lt_succ).le)) (stopAt_mem hT _).2
    refine (Indep_iff _ _ _).1 h1 _ _ (hf a (Finset.mem_insert_self _ _)) ?_
    refine Finset.measurableSet_biInter s fun i hi => ?_
    have h2 : t i.succ ≤ t a.castSucc := ht (Fin.succ_le_castSucc_iff.2 (ha i hi))
    have h3 : Measurable[𝓖 (stopAt T (t a.castSucc))] fun ω => B (stopAt T (t i.succ)) ω - B (stopAt T (t i.castSucc)) ω :=
      ((hB.measurable _ (stopAt_mem hT _)).mono (𝓖.mono (stopAt_mono h2)) le_rfl).sub
        ((hB.measurable _ (stopAt_mem hT _)).mono (𝓖.mono (stopAt_mono ((ht (Fin.castSucc_lt_succ).le).trans h2))) le_rfl)
    exact h3.comap_le _ (hf i (Finset.mem_insert_of_mem hi))

/-- The values of an additive noise are Gaussian. -/
private theorem hasGaussianLaw (hB : IsAdditiveNoise 𝓖 S T B P) {t : ℝ} (ht : t ∈ Icc 0 T) : HasGaussianLaw (B t) P := by
  classical
  have mB : Measurable (B t) := (hB.measurable t ht).mono (𝓖.le _) le_rfl
  refine ⟨mB.aemeasurable, isGaussian_of_isGaussian_map fun L => ?_⟩
  have hL (v : X → ℝ) : L v = ∑ x, L (Pi.single x 1) * v x := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  set l : X → ℝ := fun x => L (Pi.single x 1) with hl
  let v : ℝ := ∫ u in (0 : ℝ)..t, ∑ x, ∑ y, l x * S u x y * l y
  have h2 (θ : ℝ) : ∫ ω, Complex.exp (((θ * L (B t ω) : ℝ) : ℂ) * Complex.I) ∂P = Complex.exp ((-(1 / 2) * (θ ^ 2 * v) : ℝ) : ℂ) := by
    have h := hB.charFun 0 t le_rfl ht.1 ht.2 (θ • l)
    have e1 (ω : Ω) : (∑ x, (θ • l) x * (B t ω x - B 0 ω x) : ℝ) = θ * L (B t ω) := by
      rw [hB.zero ω, hL, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp [hl, mul_assoc]
    have e2 (u : ℝ) : (∑ x, ∑ y, (θ • l) x * S u x y * (θ • l) y : ℝ) = θ ^ 2 * ∑ x, ∑ y, l x * S u x y * l y := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [e1, e2, intervalIntegral.integral_const_mul] at h
    exact h
  have hv : 0 ≤ v := by
    have h3 := congrArg norm (h2 1)
    rw [Complex.norm_exp, Complex.ofReal_re] at h3
    have h4 : ‖∫ ω, Complex.exp (((1 * L (B t ω) : ℝ) : ℂ) * Complex.I) ∂P‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun ω => ?_)).trans (by simp)
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [h3, Real.exp_le_one_iff] at h4
    linarith
  have h : (P.map (B t)).map L = gaussianReal 0 v.toNNReal := by
    rw [Measure.map_map L.continuous.measurable mB]
    have mL : Measurable (L ∘ B t) := L.continuous.measurable.comp mB
    have : IsProbabilityMeasure (P.map (L ∘ B t)) := (Measure.isProbabilityMeasure_map_iff mL.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun θ => ?_)
    rw [charFun_apply_real, charFun_gaussianReal, integral_map mL.aemeasurable (by fun_prop)]
    have h3 := h2 θ
    simp only [Complex.ofReal_mul] at h3
    refine Eq.trans h3 ?_
    congr 1
    rw [Real.coe_toNNReal _ hv]
    push_cast
    ring
  rw [h]
  infer_instance

/-- An additive noise is a Gaussian process. -/
private theorem isGaussianProcess (hT : 0 ≤ T) (hB : IsAdditiveNoise 𝓖 S T B P) : IsGaussianProcess (fun (p : ℝ≥0 × X) ω => B (stopAt T p.1) ω p.2) P := by
  have h1 : IsGaussianProcess (fun (t : ℝ≥0) ω => B (stopAt T t) ω) P := by
    refine (hasIndepIncrements hT hB).isGaussianProcess (fun t => hasGaussianLaw hB (stopAt_mem hT t)) (ae_of_all _ fun ω => ?_)
    have h : stopAt T (⊥ : ℝ≥0) = 0 := by simp [stopAt, hT]
    simpa only [h] using hB.zero ω
  exact h1.of_isGaussianProcess fun p => ⟨{p.1}, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) p.2).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({p.1} : Finset ℝ≥0) => X → ℝ) ⟨p.1, Finset.mem_singleton_self _⟩), fun ω => rfl⟩

/-- The covariance `(∫₀^{min(s,t)} (S_u(x,y) + S_u(y,x)) du) / 2`. -/
private noncomputable def noiseCov (S : ℝ → Matrix X X ℝ) (s t : ℝ) (x y : X) : ℝ := ((∫ u in (0 : ℝ)..min s t, S u x y) + ∫ u in (0 : ℝ)..min s t, S u y x) / 2

/-- The means and the covariances. -/
private theorem moments (hS : ∀ x y, ContinuousOn (fun t => S t x y) (Icc 0 T)) (hB : IsAdditiveNoise 𝓖 S T B P) :
    (∀ t ∈ Icc 0 T, ∀ x, ∫ ω, B t ω x ∂P = 0 ∧ MemLp (fun ω => B t ω x) 2 P) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x y, cov[fun ω => B s ω x, fun ω => B t ω y; P] = noiseCov S s t x y := by
  have hL (t : ℝ) (ht : t ∈ Icc 0 T) (x : X) : MemLp (fun ω => B t ω x) 2 P := ((hasGaussianLaw hB ht).eval x).memLp_two
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) (x : X) : ∫ ω, B t ω x ∂P = 0 := by
    have h := MeanIto.noise_mean hS hB le_rfl ht.1 ht.2 x
    exact (integral_congr_ae (ae_of_all _ fun ω => by simp only [hB.zero ω, sub_zero])).trans h
  have key (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) (x y : X) : cov[fun ω => B s ω x, fun ω => B t ω y; P] = noiseCov S s t x y := by
    have h1 : cov[fun ω => B s ω x, fun ω => B s ω y; P] = noiseCov S s t x y := by
      have h := MeanIto.noise_cov hS hB le_rfl hs.1 hs.2 x y
      simp only [hB.zero, sub_zero] at h
      rw [covariance_eq_sub (hL s hs x) (hL s hs y), hm s hs, zero_mul, sub_zero, noiseCov, min_eq_left hst]
      exact h
    have h2 : IndepFun (fun ω => B s ω x) (fun ω => B t ω y - B s ω y) P := by
      have h3 : IndepFun (fun ω => B t ω - B s ω) (B s) P :=
        (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right (hB.indep s t hs.1 hst ht.2) (hB.measurable s hs).comap_le)
      exact (h3.comp (measurable_pi_apply y) (measurable_pi_apply x)).symm
    have h3 := h2.covariance_eq_zero (hL s hs x) ((hL t ht y).sub (hL s hs y))
    have h4 : (fun ω => B t ω y) = fun ω => B s ω y + (B t ω y - B s ω y) := funext fun ω => by ring
    rw [h4]
    exact (covariance_add_right (hL s hs x) (hL s hs y) ((hL t ht y).sub (hL s hs y))).trans (by rw [h1]; exact (add_eq_left).2 h3)
  refine ⟨fun t ht x => ⟨hm t ht x, hL t ht x⟩, fun s hs t ht x y => ?_⟩
  rcases le_total s t with h | h
  · exact key s t hs ht h x y
  · rw [covariance_comm, key t s ht hs h y x, noiseCov, noiseCov, min_comm, add_comm]

/-- The law of a linear combination of the values of an additive noise. -/
private theorem map_combination (hT : 0 ≤ T) (hS : ∀ x y, ContinuousOn (fun t => S t x y) (Icc 0 T)) (hB : IsAdditiveNoise 𝓖 S T B P) {ι : Type} (I : Finset ι) (t : ι → ℝ)
    (ht : ∀ i, t i ∈ Icc 0 T) (x : ι → X) (c : ι → ℝ) :
    P.map (fun ω => ∑ i ∈ I, c i * B (t i) ω (x i)) = gaussianReal 0 (∑ i ∈ I, ∑ j ∈ I, c i * c j * noiseCov S (t i) (t j) (x i) (x j)).toNNReal := by
  obtain ⟨h1, h2⟩ := moments hS hB
  have he (i : ι) : stopAt T ⟨t i, (ht i).1⟩ = t i := min_eq_left (ht i).2
  have hG : IsGaussianProcess (fun (i : ι) ω => c i * B (t i) ω (x i)) P := by
    have h := ((isGaussianProcess hT hB).comp_right fun i : ι => ((⟨t i, (ht i).1⟩ : ℝ≥0), x i)).smul c
    simpa only [Function.comp_def, he, smul_eq_mul] using h
  have hL (i : ι) : MemLp (fun ω => c i * B (t i) ω (x i)) 2 P := (h1 _ (ht i) (x i)).2.const_mul _
  have h3 := (hG.hasGaussianLaw_fun_sum (I := I)).map_eq_gaussianReal
  have h4 : P[fun ω => ∑ i ∈ I, c i * B (t i) ω (x i)] = 0 := by
    rw [integral_finsetSum _ fun i _ => (hL i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (h1 _ (ht i) (x i)).1, mul_zero]
  have h5 : Var[fun ω => ∑ i ∈ I, c i * B (t i) ω (x i); P] = ∑ i ∈ I, ∑ j ∈ I, c i * c j * noiseCov S (t i) (t j) (x i) (x j) := by
    rw [← covariance_self (hG.hasGaussianLaw_fun_sum (I := I)).aemeasurable, covariance_fun_sum_fun_sum' (fun i _ => hL i) fun i _ => hL i]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, h2 _ (ht i) _ (ht j)]
    ring
  rw [h3, h4, h5]

/-- **Two additive noises with the same covariance have the same law.** -/
theorem map_combination_eq (hT : 0 ≤ T) (hS : ∀ x y, ContinuousOn (fun t => S t x y) (Icc 0 T)) (hB : IsAdditiveNoise 𝓖 S T B P) {𝓕 : Filtration ℝ m} {M : ℝ → Ω → X → ℝ}
    (hM : IsAdditiveNoise 𝓕 S T M P) {ι : Type} (I : Finset ι) (t : ι → ℝ) (ht : ∀ i, t i ∈ Icc 0 T) (x : ι → X) (c : ι → ℝ) :
    P.map (fun ω => ∑ i ∈ I, c i * B (t i) ω (x i)) = P.map (fun ω => ∑ i ∈ I, c i * M (t i) ω (x i)) := by
  rw [map_combination hT hS hB I t ht x c, map_combination hT hS hM I t ht x c]

end Phi44Eps.Proofs.ObsInnovation
