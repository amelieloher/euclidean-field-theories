module

public import Phi44Eps.Proofs.S1112.Limit.Family
import Phi44Eps.Proofs.Foundations.LinearProcess.Targets
import Phi44Eps.Proofs.Foundations.RandomDistribution.Version
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The process with the limiting finite-dimensional laws has a version on
the space of distributions (paper line 3844). Continuous compactly supported
tests are recovered there as almost sure subsequential limits of smooth tests. -/

public section

open MeasureTheory Filter Finset TopologicalSpace Set Metric
open scoped ENNReal Topology Matrix Distributions

namespace Phi44Eps.Proofs.ScalingLimit

private theorem isCc_add_mul {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) (a b : ℝ) :
    IsCc (fun x => a * f x + b * q x) :=
  ⟨(continuous_const.mul hf.1).add (continuous_const.mul hq.1), hf.2.mul_left.add hq.2.mul_left⟩

private theorem law_linearity {ν : (k : ℕ) → (Fin k → Space → ℝ) → Measure (Fin k → ℝ)}
    (hν : IsLinearFamilyOfLaws ν) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : (Space → ℝ) → Ω → ℝ} (hm : ∀ f, IsCc f → Measurable (Φ f))
    (hLaw : ∀ k f, (∀ i, IsCc (f i)) → P.map (fun ω i => Φ (f i) ω) = ν k f) :
    ∀ f q, IsCc f → IsCc q → ∀ a b : ℝ,
      Φ (fun x => a * f x + b * q x) =ᵐ[P] fun ω => a * Φ f ω + b * Φ q ω := by
  intro f q hf hq a b
  let F : Fin 2 → Space → ℝ := ![f,q]
  let A : Matrix (Fin 3) (Fin 2) ℝ := ![![1,0],![0,1],![a,b]]
  let G : Fin 3 → Space → ℝ := ![f,q, fun x => a * f x + b * q x]
  have hF (i : Fin 2) : IsCc (F i) := by fin_cases i <;> assumption
  have hG (i : Fin 3) : IsCc (G i) := by
    fin_cases i
    · exact hf
    · exact hq
    · exact isCc_add_mul hf hq a b
  have e : (fun i x => ∑ j, A i j * F j x) = G := by
    funext i x
    fin_cases i <;> simp [A,F,G,Fin.sum_univ_two]
  have h := hν.linear 2 3 A F hF
  rw [e, ← hLaw 3 G hG, ← hLaw 2 F hF] at h
  have hA : Measurable (fun y : Fin 2 → ℝ => A *ᵥ y) := by
    change Measurable (fun (y : Fin 2 → ℝ) (i : Fin 3) => ∑ j, A i j * y j)
    fun_prop
  rw [Measure.map_map hA (Measurable.of_eval fun i => hm _ (hF i))] at h
  have hset : MeasurableSet {y : Fin 3 → ℝ | y 2 = a * y 0 + b * y 1} :=
    measurableSet_eq_fun (measurable_pi_apply _) (by fun_prop)
  have he : ∀ᵐ y ∂(P.map (fun ω => A *ᵥ (fun i => Φ (F i) ω))), y 2 = a * y 0 + b * y 1 := by
    apply (ae_map_iff (hA.comp (Measurable.of_eval fun i => hm _ (hF i))).aemeasurable hset).2
    exact ae_of_all _ fun ω => by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Function.comp_def] at h
  rw [← h] at he
  exact (ae_map_iff (Measurable.of_eval fun i => hm _ (hG i)).aemeasurable hset).1 he

private theorem law_second {ν : (k : ℕ) → (Fin k → Space → ℝ) → Measure (Fin k → ℝ)}
    (hν : IsLinearFamilyOfLaws ν) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : (Space → ℝ) → Ω → ℝ} (hm : ∀ f, IsCc f → Measurable (Φ f))
    (hLaw : ∀ k f, (∀ i, IsCc (f i)) → P.map (fun ω i => Φ (f i) ω) = ν k f) :
    ∀ a : ℝ, ∃ C : ℝ, ∀ (f : Space → ℝ) (b : ℝ), IsCc f →
      (∀ x, a < ‖x‖ → f x = 0) → (∀ x, |f x| ≤ b) →
      Integrable (fun ω => Φ f ω ^ 2) P ∧ ∫ ω, Φ f ω ^ 2 ∂P ≤ C * b ^ 2 := by
  intro a
  obtain ⟨C, hC⟩ := hν.second a
  refine ⟨C, fun f b hf ha hb => ?_⟩
  have h := hC f b hf ha hb
  rw [← hLaw 1 (fun _ => f) (fun _ => hf)] at h
  have hM : Measurable (fun (ω : Ω) (_ : Fin 1) => Φ f ω) := Measurable.of_eval fun _ => hm f hf
  have hSq : Continuous (fun y : Fin 1 → ℝ => y 0 ^ 2) := by fun_prop
  refine ⟨(integrable_map_measure hSq.aestronglyMeasurable hM.aemeasurable).1 h.1, ?_⟩
  rw [integral_map hM.aemeasurable hSq.aestronglyMeasurable] at h
  exact h.2

/-- Smooth compactly supported approximants with one common compact support. -/
private theorem smooth_approx {f : Space → ℝ} (hf : IsCc f) :
    ∃ (r : ℝ) (u : ℕ → 𝓓((⊤ : Opens Space), ℝ)),
      (∀ x, r < ‖x‖ → f x = 0) ∧ (∀ n x, r < ‖x‖ → u n x = 0) ∧
      ∀ n x, |u n x - f x| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨r, hr⟩ := hf.2.isCompact.isBounded.subset_closedBall (0 : Space)
  let a := max 1 r
  let χ : ContDiffBump (0 : Space) := ⟨a, a + 1, one_pos.trans_le (le_max_left _ _), lt_add_one _⟩
  have hc : ∀ x, χ x * f x = f x := by
    intro x
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · have hball := hr (subset_tsupport _ hx)
      have hball' : x ∈ closedBall (0 : Space) a :=
        closedBall_subset_closedBall (le_max_right _ _) hball
      rw [χ.one_of_mem_closedBall hball', one_mul]
  have hu (n : ℕ) : ∃ g : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x, |g x - f x| < 1 / ((n : ℝ) + 1) := by
    obtain ⟨g, hg, hdist⟩ := (hf.2.uniformContinuous_of_continuous hf.1).exists_contDiff_dist_le
      (show 0 < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨g, hg, fun x => by simpa only [Real.dist_eq] using hdist x⟩
  choose g hg hdiff using hu
  let K : Compacts Space := ⟨closedBall (0 : Space) (a + 1), isCompact_closedBall _ _⟩
  let v (n : ℕ) : 𝓓_{K}(Space, ℝ) := ContDiffMapSupportedIn.of_support_subset
    (χ.contDiff.mul (hg n)) (by
      intro x hx
      by_contra hn
      have hdist : a + 1 ≤ dist x 0 := le_of_lt (by simpa [K, Metric.mem_closedBall] using hn)
      exact hx (by simp [χ.zero_of_le_dist hdist]))
  let u (n : ℕ) := TestFunction.ofSupportedIn (K_sub_Ω := (show (K : Set Space) ⊆ (⊤ : Opens Space) from subset_univ _)) (v n)
  refine ⟨a + 1, u, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hn
    have hball := hr (subset_tsupport _ hn)
    have hnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have : r ≤ a := le_max_right _ _
    linarith
  · intro n x hx
    change χ x * g n x = 0
    rw [χ.zero_of_le_dist (by simpa only [dist_zero_right] using hx.le), zero_mul]
  · intro n x
    change |χ x * g n x - f x| ≤ _
    rw [← hc x, ← mul_sub, abs_mul, abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (hdiff n x).le

/-- A measurable variable on the distribution space agreeing almost surely with
a given continuous-test variable of the original process. -/
private theorem factor_test {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ : (Space → ℝ) → Ω → ℝ} (hm : ∀ f, IsCc f → Measurable (Φ f))
    (hl : ∀ f q, IsCc f → IsCc q → ∀ a b : ℝ,
      Φ (fun x => a * f x + b * q x) =ᵐ[P] fun ω => a * Φ f ω + b * Φ q ω)
    (hs : ∀ a : ℝ, ∃ C : ℝ, ∀ (f : Space → ℝ) (b : ℝ), IsCc f →
      (∀ x, a < ‖x‖ → f x = 0) → (∀ x, |f x| ≤ b) →
      Integrable (fun ω => Φ f ω ^ 2) P ∧ ∫ ω, Φ f ω ^ 2 ∂P ≤ C * b ^ 2)
    {T : Ω → DistributionSample}
    (hT : ∀ u : 𝓓((⊤ : Opens Space), ℝ), (fun ω => (T ω).eval u) =ᵐ[P] Φ u)
    {f : Space → ℝ} (hf : IsCc f) :
    ∃ F : DistributionSample → ℝ, Measurable F ∧ (fun ω => F (T ω)) =ᵐ[P] Φ f := by
  obtain ⟨r, u, hfr, hur, hu⟩ := smooth_approx hf
  obtain ⟨C, hC⟩ := hs r
  have huc (n : ℕ) : IsCc (u n) := ⟨(u n).continuous, (u n).hasCompactSupport⟩
  have diff (n : ℕ) :
      Integrable (fun ω => (Φ (u n) ω - Φ f ω) ^ 2) P ∧
      ∫ ω, (Φ (u n) ω - Φ f ω) ^ 2 ∂P ≤ C * (1 / ((n : ℝ) + 1)) ^ 2 := by
    have hfc : IsCc (fun x => u n x - f x) := ⟨(huc n).1.sub hf.1, (huc n).2.sub hf.2⟩
    have H := hC _ _ hfc (fun x hx => by rw [hur n x hx, hfr x hx, sub_zero]) (hu n)
    have he := hl _ _ (huc n) hf 1 (-1)
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at he
    have he2 : (fun ω => Φ (fun x => u n x - f x) ω ^ 2) =ᵐ[P]
        fun ω => (Φ (u n) ω - Φ f ω) ^ 2 := he.mono fun ω h => congrArg (· ^ 2) h
    exact ⟨H.1.congr he2, (integral_congr_ae he2) ▸ H.2⟩
  have hnorm (n : ℕ) : eLpNorm (Φ (u n) - Φ f) 2 P ≤
      ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      ((hm _ (huc n)).sub (hm f hf)).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    have h := (diff n).1
    have e : (fun ω => ‖(Φ (u n) - Φ f) ω‖ₑ ^ (2 : ℝ)) =
        fun ω => ENNReal.ofReal ((Φ (u n) ω - Φ f ω) ^ 2) := by
      funext ω
      rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (diff n).2
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ 2) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h' := ENNReal.tendsto_ofReal ((h.pow 2).const_mul C)
    simpa using h'.ennrpow_const (1 / 2 : ℝ)
  have hmeasure : TendstoInMeasure P (fun n => Φ (u n)) atTop (Φ f) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hnorm)
  obtain ⟨m, -, hAE⟩ := hmeasure.exists_seq_tendsto_ae
  let F : DistributionSample → ℝ := fun t => limsup (fun n => t.eval (u (m n))) atTop
  have hEval (v : 𝓓((⊤ : Opens Space), ℝ)) : Measurable fun t : DistributionSample => t.eval v := by
    exact (measurable_pi_apply v).comp (show Measurable (fun t : DistributionSample => fun v => t.eval v) from
      comap_measurable _)
  refine ⟨F, Measurable.limsup (fun n => hEval (u (m n))), ?_⟩
  filter_upwards [hAE, ae_all_iff.2 (fun n => hT (u (m n)))] with ω hω hEq
  change limsup (fun n => (T ω).eval (u (m n))) atTop = Φ f ω
  simp_rw [hEq]
  exact hω.limsup_eq

theorem distribution_of_family {ε : ℝ}
    (hν : IsLinearFamilyOfLaws (fun _ f => scalingLaw ε f)) :
    ∃ Q : Measure DistributionSample, IsScalingField ε Q := by
  classical
  obtain ⟨Ω, mΩ, P, Φ, hP, hm, hLaw⟩ := linearProcessExists _ hν
  have hl := law_linearity hν hm hLaw
  have hs := law_second hν hm hLaw
  obtain ⟨T, hTm, hT⟩ := randomDistributionVersion Ω P Φ hm hl hs
  have hf (f : Space → ℝ) : ∃ F : DistributionSample → ℝ, Measurable F ∧
      (IsCc f → (fun ω => F (T ω)) =ᵐ[P] Φ f) := by
    by_cases h : IsCc f
    · obtain ⟨F, hF, he⟩ := factor_test hm hl hs hT h
      exact ⟨F, hF, fun _ => he⟩
    · exact ⟨0, measurable_const, fun hh => (h hh).elim⟩
  choose F hF using hf
  refine ⟨P.map T, (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 hP, F,
    fun f _ => (hF f).1, ?_, ?_, ?_⟩
  · intro u
    have hc : IsCc u := ⟨u.continuous, u.hasCompactSupport⟩
    have hEval : Measurable (fun t : DistributionSample => t.eval u) := by
      exact (measurable_pi_apply u).comp (show Measurable (fun t : DistributionSample => fun v => t.eval v) from
        comap_measurable _)
    exact (ae_map_iff hTm.aemeasurable (measurableSet_eq_fun (hF u).1 hEval)).2
      (((hF u).2 hc).trans (hT u).symm)
  · intro f q hf hq a b
    have hc := isCc_add_mul hf hq a b
    apply (ae_map_iff hTm.aemeasurable (measurableSet_eq_fun (hF _).1
      ((measurable_const.mul (hF f).1).add (measurable_const.mul (hF q).1)))).2
    filter_upwards [(hF _).2 hc, (hF f).2 hf, (hF q).2 hq, hl f q hf hq a b] with ω h1 h2 h3 h4
    change F (fun x => a * f x + b * q x) (T ω) = a * F f (T ω) + b * F q (T ω)
    rw [h1, h2, h3, h4]
  · intro k f hf
    rw [Measure.map_map (Measurable.of_eval fun i => (hF (f i)).1) hTm, ← hLaw k f hf]
    apply Measure.map_congr
    filter_upwards [ae_all_iff.2 fun i => (hF (f i)).2 (hf i)] with ω hω
    exact funext hω

end Phi44Eps.Proofs.ScalingLimit
