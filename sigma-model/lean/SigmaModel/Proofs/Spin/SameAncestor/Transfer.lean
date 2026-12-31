module

public import SigmaModel.Proofs.Spin.Prediction.Transfer
public import SigmaModel.Proofs.Spin.SameAncestor.ConditionalL2

/-! L3673–L3676: the weak divergence identifies the auxiliary
expectations up to an integrated residual. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory ProbabilityTheory SpinPredictionBounds
open scoped ENNReal NNReal

/-- Transfer of an individual bounded scalar expectation under the
actual adjacent-level law. -/
theorem transfer_scalar_mean {n i : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular A ∧ 0 < b k)
    (f : Config (X.Grp i) n → ℝ) (Q : Config (X.Grp (i+1)) n → ℝ)
    (hf : StronglyMeasurable f) (_hQ : StronglyMeasurable Q)
    (B E : ℝ) (_hB : 0 ≤ B) (hE : 0 ≤ E) (hb : ∀ q, |f q| ≤ B)
    (err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ)
    (herr : SpinLpLe (X.spinJoint g b β i) 1 err E)
    (hweak : ∀ V, ∃ u : Config (X.Grp i) n → X.Grp i → Amb n,
      SpinWeakDivergence (X.locBelow g b β i V) u (fun q => f q-Q V-err (q,V))) :
    SpinLpLe (X.locMarginal g b β (i+1)) 1
      (fun V => (∫ q, f q ∂X.locBelow g b β i V)-Q V) E := by
  let ν := X.locMarginal (n := n) g b β (i+1)
  let K := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g A b β (i+1) X hcomp hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  let : IsMarkovKernel K :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof A (by omega) hr i (by omega)
  let E₀ := fun z : Config (X.Grp (i+1)) n × Config (X.Grp i) n => err (z.2,z.1)
  have hK (V : Config (X.Grp (i+1)) n) : K V = X.locBelow g b β i V :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i (by omega) V
  have hLp : SpinLpLe (ν ⊗ₘ K) 1 E₀ E := by
    have hswap := joint_swap (β := β) hn hcomp hr (n := n)
    exact ⟨herr.1.comp_measurable measurable_swap,
      (eLpNorm_comp_measurePreserving herr.1.aestronglyMeasurable hswap).le.trans herr.2⟩
  have hfi (V) : Integrable f (K V) :=
    (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun q =>
      by simpa [Real.norm_eq_abs] using hb q)
  have hw (V) : ∃ u : Config (X.Grp i) n → X.Grp i → Amb n,
      SpinWeakDivergence (K V) u (fun q => f q-Q V-E₀ (V,q)) := by
    rw [hK]
    exact hweak V
  have hei (V) : Integrable (fun q => E₀ (V,q)) (K V) := by
    obtain ⟨u,hu⟩ := hw V
    refine (((hfi V).sub (integrable_const (Q V))).sub hu.2.1).congr ?_
    exact ae_of_all _ fun q => by simp [Pi.sub_apply]
  have heq (V) : (∫ q, f q ∂K V)-Q V = ∫ q, E₀ (V,q) ∂K V := by
    obtain ⟨u,hu⟩ := hw V
    have h := conditional_difference (K V) f (fun q => E₀ (V,q)) (Q V) u (hfi V) (hei V) hu
    rw [integral_sub (hfi V) (integrable_const _),integral_const,probReal_univ,one_smul] at h
    exact h
  have H := conditional_lp ν K 1 le_rfl E₀ hLp.1 hei E hE hLp
  simp_rw [← heq,hK] at H
  exact H

/-- The covariance on a probability fibre is its second moment minus the
squared norm of its first moment. -/
theorem variance_as_moments {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → E) (hf : MemLp f 2 μ) :
    spinContractedCovariance μ f f =
      (∫ q, ‖f q‖^2 ∂μ) - ‖∫ q, f q ∂μ‖^2 := by
  let a := ∫ q, f q ∂μ
  have h₀ := (integral_inner_bound hf hf).1
  have h₁ := (integral_inner_bound hf (memLp_const a)).1
  have h₂ := (integral_inner_bound (memLp_const a) hf).1
  have h₃ : Integrable (fun q : X => inner ℝ a a) μ := integrable_const _
  have hL : Integrable (fun q => inner ℝ (f q) (f q)-inner ℝ (f q) a) μ := h₀.sub h₁
  have hR : Integrable (fun q => inner ℝ a (f q)-inner ℝ a a) μ := h₂.sub h₃
  unfold spinContractedCovariance
  change (∫ q, inner ℝ (f q-a) (f q-a) ∂μ) = _
  simp_rw [inner_sub_left,inner_sub_right]
  rw [integral_sub hL hR,integral_sub h₀ h₁,integral_sub h₂ h₃,
    integral_const,probReal_univ,one_smul]
  have h := (innerSL ℝ a).integral_comp_comm (hf.integrable (by norm_num))
  change (∫ q, inner ℝ a (f q) ∂μ) = inner ℝ a a at h
  have h' : (∫ q, inner ℝ (f q) a ∂μ) = inner ℝ a a := by
    simpa only [real_inner_comm a (f _)] using h
  rw [h,h']
  simp_rw [real_inner_self_eq_norm_sq]
  change _ = (∫ q, ‖f q‖^2 ∂μ) - ‖a‖^2
  ring

/-- Integrated absolute value is bounded by a first-moment budget. -/
theorem spinLpLe_one_integral {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {A : ℝ} (hA : 0 ≤ A) (h : SpinLpLe μ 1 f A) :
    Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ A := by
  have hLp : MemLp f 1 μ := by
    rw [memLp_iff]
    exact h.2.trans_lt ENNReal.ofReal_lt_top
  have hI := (memLp_one_iff_integrable).1 hLp
  refine ⟨hI,?_⟩
  have he := h.2
  change eLpNorm f 1 μ ≤ ENNReal.ofReal A at he
  rw [eLpNorm_one_eq_lintegral_enorm h.1.aestronglyMeasurable] at he
  rw [← ENNReal.ofReal_le_ofReal_iff hA,
    ofReal_integral_eq_lintegral_ofReal hI.norm (ae_of_all _ fun _ => norm_nonneg _)]
  simpa only [ofReal_norm] using he

/-- Errors in the two auxiliary moments control the error in the expected
conditional variance. The auxiliary moments may vanish on a bad event. -/
theorem covariance_moment_transfer {S T E : Type}
    [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure S) [IsProbabilityMeasure μ] (κ : Kernel S T) [IsMarkovKernel κ]
    (f : T → E) (hf : StronglyMeasurable f) (B ε₁ ε₂ : ℝ) (hB : 0 ≤ B)
    (he₁ : 0 ≤ ε₁) (he₂ : 0 ≤ ε₂) (hb : ∀ q, ‖f q‖ ≤ B)
    (Q : S → E) (H : S → ℝ) (hQ : StronglyMeasurable Q) (hH : StronglyMeasurable H)
    (hQB : ∀ v, ‖Q v‖ ≤ B) (hHB : ∀ v, |H v| ≤ B^2)
    (h₁ : SpinLpLe μ 1 (fun v => (∫ q, f q ∂κ v)-Q v) ε₁)
    (h₂ : SpinLpLe μ 1 (fun v => (∫ q, ‖f q‖^2 ∂κ v)-H v) ε₂) :
    |(∫ v, spinContractedCovariance (κ v) f f ∂μ) -
      (∫ v, H v-‖Q v‖^2 ∂μ)| ≤ ε₂+2*B*ε₁ := by
  let P := fun v => ∫ q, f q ∂κ v
  let J := fun v => ∫ q, ‖f q‖^2 ∂κ v
  have hLp (v) : MemLp f 2 (κ v) :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hPB (v) : ‖P v‖ ≤ B := by
    exact (norm_integral_le_of_norm_le_const (ae_of_all (κ v) hb)).trans_eq (by simp)
  have hJB (v) : |J v| ≤ B^2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := κ v) (C := B^2) ?_).trans_eq (by simp)
    exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb q) 2
  have h₁' := spinLpLe_one_integral he₁ h₁
  have h₂' := spinLpLe_one_integral he₂ h₂
  have hI (F : S → ℝ) (hF : StronglyMeasurable F) (hB' : ∀ v, |F v| ≤ B^2) :
      Integrable F μ := (integrable_const (B^2)).mono' hF.aestronglyMeasurable
        (ae_of_all _ fun v => by simpa [Real.norm_eq_abs] using hB' v)
  have hJi := hI J (hf.norm.pow 2).integral_kernel hJB
  have hHi := hI H hH hHB
  have hPi := hI (fun v => ‖P v‖^2) (hf.integral_kernel.norm.pow 2)
    (fun v => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hPB v) 2)
  have hQi := hI (fun v => ‖Q v‖^2) (hQ.norm.pow 2)
    (fun v => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hQB v) 2)
  have hdiff (v : S) : |‖P v‖^2-‖Q v‖^2| ≤ 2*B*‖P v-Q v‖ := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hsum : ‖P v‖+‖Q v‖ ≤ 2*B := by linarith [hPB v,hQB v]
    exact mul_le_mul hsum (abs_norm_sub_norm_le (P v) (Q v))
      (by positivity) (by positivity)
  simp_rw [fun v => variance_as_moments (κ v) f (hLp v)]
  change |(∫ v, J v-‖P v‖^2 ∂μ)-(∫ v,H v-‖Q v‖^2 ∂μ)| ≤ _
  rw [integral_sub hJi hPi,integral_sub hHi hQi,show (∫ v,J v ∂μ)-(∫ v,‖P v‖^2 ∂μ) -
      ((∫ v,H v ∂μ)-(∫ v,‖Q v‖^2 ∂μ)) =
      ((∫ v,J v ∂μ)-(∫ v,H v ∂μ)) - ((∫ v,‖P v‖^2 ∂μ)-(∫ v,‖Q v‖^2 ∂μ)) by ring,
    ← integral_sub hJi hHi,← integral_sub hPi hQi]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans h₂'.2
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hPi.sub hQi).norm (h₁'.1.norm.const_mul (2*B)) (fun v => ?_)).trans ?_
    · simpa [Real.norm_eq_abs] using hdiff v
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h₁'.2 (by positivity)

end SigmaModel.SpinSameAncestor
