module

public import SigmaModel.Proofs.Cal.PosteriorAgreement.Steps

/-!
# The iteration over depth
For `CalPosteriorAgreement`, P2:L4701–4705: the mean of a bounded test over the reverse run is
followed from the fine end. At each level it is replaced by a measurable function on a window, and
the errors of the replacements form a geometric series.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalPosteriorAgreement

open Compact Stiff Cal

variable {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}

/-- The mean of the observable `Φ` given the level `k`, and a version of it on a window. -/
@[expose] def Approx (r : Rules) (E : Reference D true) (i : Fin (s.J+1))
    (A : Finset (s.LevelSite true i)) (t : ℕ) (Q q : ℝ) (Φ : Run s true → ℝ)
    (k : Fin (s.J+1)) : Prop :=
  ∃ (F G : Level s true k → ℝ) (w : ℕ), Measurable F ∧ (∀ x, |F x| ≤ 1) ∧
    Measurable G ∧ (∀ x, |G x| ≤ 1) ∧
    (∀ x x', Set.EqOn x x' (window hs i k A w) → G x = G x') ∧
    w ≤ 2*t*((i.val-k.val)+1)+4 ∧
    (∀ V ∈ levelSupport D r.t true k, |F V - G V| ≤ 2*Q*q^((i.val-k.val)+1)) ∧
    ∀ V ∈ levelSupport D r.t true k, ∫ z, Φ z ∂E.givenV k V = F V

theorem abs_integral_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans_eq (by simp)
  exact hf x

private theorem integrable_of_abs_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hm : Measurable f) (hf : ∀ x, |f x| ≤ 1) :
    Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hf)

/-- Means of two close functions under a measure carried by the set of closeness. -/
private theorem abs_integral_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) {S : Set α} (hS : μ Sᶜ = 0) {e : ℝ}
    (h : ∀ x ∈ S, |f x - g x| ≤ e) : |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ e := by
  rw [← integral_sub (integrable_of_abs_le_one μ hf hf1) (integrable_of_abs_le_one μ hg hg1),
    ← Real.norm_eq_abs]
  have hae : ∀ᵐ x ∂μ, x ∈ S := hS
  refine (norm_integral_le_of_norm_le_const (C := e) (hae.mono fun x hx => ?_)).trans_eq
    (by simp)
  exact h x hx

/-- The comparison of the two ends: the version on a window, and twice its error. -/
theorem abs_sub_le_of_approx {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F G : α → ℝ} (hF : Measurable F)
    (hF1 : ∀ x, |F x| ≤ 1) (hG : Measurable G) (hG1 : ∀ x, |G x| ≤ 1) {S : Set α}
    (hμ : μ Sᶜ = 0) (hν : ν Sᶜ = 0) {e d : ℝ} (h : ∀ x ∈ S, |F x - G x| ≤ e)
    (hd : |(∫ x, G x ∂μ) - ∫ x, G x ∂ν| ≤ d) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤ d + 2*e := by
  have h1 := abs_le.mp (abs_integral_sub_le μ hF hF1 hG hG1 hμ h)
  have h2 := abs_le.mp (abs_integral_sub_le ν hF hF1 hG hG1 hν h)
  have h3 := abs_le.mp hd
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem measurable_prefix (k : Fin (s.J+1)) :
    Measurable (Run.prefix (s := s) (ref := true) k) := by
  unfold Run.prefix
  fun_prop

/-- The reverse step of one change of level, between the level types. -/
@[expose] def stepKernel (E : Reference D true) (k : Fin s.J) :
    Kernel (Level s true k.succ) (Level s true k.castSucc) := E.reverse.steps k

theorem isMarkov_stepKernel (hM : E.Markov) (k : Fin s.J) : IsMarkovKernel (stepKernel E k) :=
  isMarkov_step hM (.inl (some k))

/-- One change of level: the mean given the coarser level is the mean, over the reverse step, of
the mean given the finer level. -/
theorem integral_givenV_succ (hE : E.Valid r) (k : Fin s.J) {Φ : Run s true → ℝ}
    (φ : Prefix s true k.castSucc → ℝ) (hφ : Measurable φ) (hφ1 : ∀ p, |φ p| ≤ 1)
    (hΦ : ∀ z, Φ z = φ (Run.prefix k.castSucc z))
    {V : Level s true k.succ} (hV : V ∈ levelSupport D r.t true k.succ) :
    ∫ z, Φ z ∂E.givenV k.succ V =
      ∫ W, (∫ z, Φ z ∂E.givenV k.castSucc W) ∂stepKernel E k V := by
  have hM : E.Markov := hE.2.2.2.1
  have := isMarkov_stepKernel hM k
  obtain ⟨-, -, -, -, -, -, hgiven, -⟩ := hM
  have := hgiven k.castSucc
  have := hgiven k.succ
  have hlaw : E.LawEquations r.t := hE.2.2.2.2.2.1
  have hpre : (E.givenV k.succ V).map (Run.prefix k.castSucc) =
      ((E.givenV k.castSucc).map (Run.prefix k.castSucc)) ∘ₘ stepKernel E k V :=
    hlaw.2.2.2.2.2.1 k V hV
  have hp := measurable_prefix (s := s) k.castSucc
  have key : ∀ μ : Measure (Run s true), ∫ z, Φ z ∂μ = ∫ p, φ p ∂μ.map (Run.prefix k.castSucc) := by
    intro μ
    rw [integral_map hp.aemeasurable hφ.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hΦ)
  have : IsMarkovKernel ((E.givenV k.castSucc).map (Run.prefix k.castSucc)) :=
    Kernel.IsMarkovKernel.map _ hp
  rw [key, hpre]
  refine (congrArg (fun μ => ∫ p, φ p ∂μ) (Kernel.comp_apply _ _ V).symm).trans ?_
  have : IsMarkovKernel ((E.givenV k.castSucc).map (Run.prefix k.castSucc) ∘ₖ stepKernel E k) :=
    inferInstance
  refine (Kernel.integral_comp (integrable_of_abs_le_one _ hφ hφ1)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  change _ = ∫ z, Φ z ∂E.givenV k.castSucc W
  dsimp only
  rw [key, Kernel.map_apply _ hp]

variable {i : Fin (s.J+1)} {A : Finset (s.LevelSite true i)} {t : ℕ} {Q q : ℝ}
  {Φ : Run s true → ℝ}

/-- One change of level of the iteration. -/
theorem approx_succ (hE : E.Valid r) (hL : 10 ≤ s.L) (hstep : StepDecay r E i A t Q q)
    (hsupp : ∀ k : Fin s.J, ∀ V ∈ levelSupport D r.t true k.succ,
      stepKernel E k V (levelSupport D r.t true k.castSucc)ᶜ = 0)
    (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hq2 : q ≤ 1/2) (k : Fin s.J) (hk : k.succ ≤ i)
    (φ : Prefix s true k.castSucc → ℝ) (hφ : Measurable φ) (hφ1 : ∀ p, |φ p| ≤ 1)
    (hΦ : ∀ z, Φ z = φ (Run.prefix k.castSucc z))
    (h : Approx r E i A t Q q Φ k.castSucc) : Approx r E i A t Q q Φ k.succ := by
  obtain ⟨F, G, w, hF, hF1, hG, hG1, hloc, hw, herr, hrep⟩ := h
  have hM : E.Markov := hE.2.2.2.1
  have := isMarkov_stepKernel hM k
  have hki : k.succ.val ≤ i.val := hk
  rw [Fin.val_succ] at hki
  set m := i.val - (k.val+1) with hm
  have hm1 : i.val - k.castSucc.val = m+1 := by rw [Fin.val_castSucc]; omega
  have hm0 : i.val - k.succ.val = m := by rw [Fin.val_succ]
  rw [hm1] at hw herr
  have hsub : window hs i k.castSucc A w ⊆
      descendants s hs true k.castSucc k.succ (window hs i k.succ A (w / s.L + 2)) := by
    have h := window_subset_descendants hs (k := k.castSucc) (j := k.succ) (i := i)
      (Fin.castSucc_lt_succ.le) hk A w
    rwa [show k.succ.val - k.castSucc.val = 1 by simp, pow_one] at h
  have hw' : w / s.L + 2 ≤ t*(m+1)+4 := by
    have h1 : w / s.L ≤ w / 10 := Nat.div_le_div_left hL (by norm_num)
    have h2 : 2*t*(m+1+1)+4 = 2*(t*m) + 4*t + 4 := by ring
    have h3 : t*(m+1) = t*m + t := by ring
    omega
  have hmm : t*(m+1)+4 ≤ 2*t*(m+1)+4 := by
    rw [mul_assoc]; omega
  obtain ⟨G', hG', hG'1, hloc', herr'⟩ := exists_completion hM hstep (.inl (some k)) hk G hG
    hG1 w (w / s.L + 2) hloc hsub (by
      change _ ≤ 2*t*((i.val-k.succ.val)+1)+4
      rw [hm0]; exact hw'.trans hmm) (t*(m+1)) (by
      change t*((i.val-k.succ.val)+1) ≤ _
      rw [hm0])
  have hmeas : Measurable fun V => ∫ x, F x ∂stepKernel E k V :=
    (hF.stronglyMeasurable.integral_kernel (κ := stepKernel E k)).measurable
  refine ⟨fun V => ∫ x, F x ∂stepKernel E k V, G', w / s.L + 2 + t*(m+1), hmeas,
    fun V => abs_integral_le_one _ hF1, hG', hG'1, hloc', ?_, ?_, ?_⟩
  · rw [hm0, mul_assoc]; omega
  · intro V hV
    rw [hm0]
    have h1 : |(∫ x, F x ∂stepKernel E k V) - ∫ x, G x ∂stepKernel E k V| ≤
        2*Q*q^(m+1+1) :=
      abs_integral_sub_le _ hF hF1 hG hG1 (hsupp k V hV) herr
    have h2 : |(∫ x, G x ∂stepKernel E k V) - G' V| ≤ Q*q^((i.val-k.succ.val)+1) :=
      herr' V hV
    rw [hm0] at h2
    have h3 : 2*Q*q^(m+1+1) ≤ Q*q^(m+1) := by
      have h4 : 0 ≤ Q*q^(m+1) := mul_nonneg hQ (pow_nonneg hq _)
      rw [pow_succ q (m+1)]
      nlinarith [mul_le_mul_of_nonneg_left hq2 h4]
    calc _ ≤ |(∫ x, F x ∂stepKernel E k V) - ∫ x, G x ∂stepKernel E k V| +
          |(∫ x, G x ∂stepKernel E k V) - G' V| := abs_sub_le _ _ _
      _ ≤ 2*Q*q^(m+1) := by linarith
  · intro V hV
    rw [integral_givenV_succ hE k φ hφ hφ1 hΦ hV]
    have hae : ∀ᵐ W ∂stepKernel E k V, W ∈ levelSupport D r.t true k.castSucc := hsupp k V hV
    exact integral_congr_ae (hae.mono hrep)

end SigmaModel.CalPosteriorAgreement
