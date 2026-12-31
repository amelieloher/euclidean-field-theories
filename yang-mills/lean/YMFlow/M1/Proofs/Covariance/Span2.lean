module

public import YMFlow.M1.Proofs.Covariance.Span
public import YMFlow.M1.Proofs.Covariance.GSeries
public import YMFlow.Lib.Misc.Misc10

/-!
# Covariance: the Gaussian series lie in the span
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {j : ℕ}
  {Z : Fin j → Ω → Field ℤ (Lie N)}

theorem InSpan.of_tendsto (hZ : ∀ i, Measurable (Z i)) {X : ℕ → Ω → ℝ} {Xl : Ω → ℝ}
    (hl : Measurable Xl) (hX : ∀ n, InSpan P Z (X n))
    (ht : Tendsto (fun n => eLpNorm (fun ω => X n ω - Xl ω) 2 P) atTop (𝓝 0)) :
    InSpan P Z Xl := by
  have hex : ∀ n : ℕ, ∃ c : (Fin j × (Link ℤ × LieIdx N)) →₀ ℝ,
      eLpNorm (fun ω => combZ Z c ω - X n ω) 2 P < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨-, c, hc⟩ := hX n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal_pos]; positivity
    obtain ⟨k, hk⟩ := (hc.eventually (gt_mem_nhds hpos)).exists
    exact ⟨c k, hk⟩
  choose c hc using hex
  refine ⟨hl, c, ?_⟩
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  have hs := h1.add ht
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => bot_le) fun n => ?_
  have h3 : (fun ω => combZ Z (c n) ω - Xl ω) =
      (fun ω => combZ Z (c n) ω - X n ω) + (fun ω => X n ω - Xl ω) := by
    funext ω
    simp only [Pi.add_apply]
    ring
  rw [h3]
  refine (eLpNorm_add_le ((measurable_combZ hZ _).sub (hX n).1).aestronglyMeasurable
    ((hX n).1.sub hl).aestronglyMeasurable (by norm_num)).trans ?_
  exact add_le_add (hc n).le le_rfl

theorem abs_cov_le [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) {D : ℝ} (hD : ∀ e a, Γ (e, a) (e, a) ≤ D)
    (e e' : Link ℤ) (a : LieIdx N) : |Γ (e, a) (e', a)| ≤ D := by
  rw [← Lib.Misc.yc_second hY]
  exact (abs_integral_le_integral_abs).trans (integral_abs_mul_le hY hD e e' a a)

theorem tail_second [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) {D : ℝ} (hD : ∀ e a, Γ (e, a) (e, a) ≤ D) (a : LieIdx N)
    {u : Link ℤ → ℝ} (hu : Summable fun e => |u e|) (F : Finset (Link ℤ)) :
    ∫ ω, (∑' e, u e * Lib.Misc.yc Y e a ω - ∑ e ∈ F, u e * Lib.Misc.yc Y e a ω) ^ 2 ∂P ≤
      D * (∑' e, |if e ∈ F then 0 else u e|) ^ 2 := by
  classical
  set u' : Link ℤ → ℝ := fun e => if e ∈ F then 0 else u e with hu'
  have hsu' : Summable fun e => |u' e| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => ?_) hu
    simp only [hu']
    split_ifs <;> simp
  obtain ⟨-, -, -, -, hvar⟩ := gauss_series hY hD a hsu'
  obtain ⟨hae, -⟩ := gauss_series hY hD a hu
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (abs_cov_le hY hD 0 0 a)
  have heq : (fun ω => (∑' e, u e * Lib.Misc.yc Y e a ω - ∑ e ∈ F, u e * Lib.Misc.yc Y e a ω) ^ 2) =ᵐ[P]
      fun ω => (∑' e, u' e * Lib.Misc.yc Y e a ω) ^ 2 := by
    filter_upwards [hae] with ω hω
    have hs : Summable fun e => u e * Lib.Misc.yc Y e a ω := hω.of_abs
    have hf : Summable fun e => if e ∈ F then u e * Lib.Misc.yc Y e a ω else 0 :=
      summable_of_ne_finset_zero (s := F) fun e he => by simp [he]
    have h1 : ∀ e, u' e * Lib.Misc.yc Y e a ω = u e * Lib.Misc.yc Y e a ω - if e ∈ F then u e * Lib.Misc.yc Y e a ω else 0 := by
      intro e
      simp only [hu']
      split_ifs <;> simp
    have h2 : ∑' e, (if e ∈ F then u e * Lib.Misc.yc Y e a ω else 0) = ∑ e ∈ F, u e * Lib.Misc.yc Y e a ω := by
      rw [tsum_eq_sum (s := F) (fun e he => by simp [he])]
      exact Finset.sum_congr rfl fun e he => by simp [he]
    simp only [h1]
    rw [hs.tsum_sub hf, h2]
  rw [integral_congr_ae heq, hvar]
  have hsum : Summable fun z : Link ℤ × Link ℤ => |u' z.1| * |u' z.2| * D :=
    (Summable.mul_of_nonneg hsu' hsu' (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right D
  have hsum2 : Summable fun z : Link ℤ × Link ℤ => u' z.1 * u' z.2 * Γ (z.1, a) (z.2, a) := by
    refine Summable.of_norm_bounded hsum fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_cov_le hY hD _ _ a) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine (Summable.tsum_le_tsum (fun z => (le_abs_self _).trans ?_) hsum2 hsum).trans (le_of_eq ?_)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_cov_le hY hD _ _ a) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · have hn : Summable fun e => ‖|u' e|‖ := by simpa using hsu'
    have := tsum_mul_tsum_of_summable_norm (f := fun e => |u' e|) (g := fun e => |u' e|) hn hn
    rw [tsum_mul_right, ← this]
    simp only [hu']
    ring

theorem exists_tail (u : Link ℤ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Link ℤ), ∑' e, |if e ∈ F then 0 else u e| < δ := by
  classical
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun e => |u e|)).eventually
    (gt_mem_nhds hδ)).exists
  refine ⟨F, ?_⟩
  have h1 := tsum_subtype {x | x ∉ F} (fun e => |u e|)
  have h2 : ∑' e, |if e ∈ F then 0 else u e| = ∑' e, Set.indicator {x | x ∉ F} (fun e => |u e|) e := by
    refine tsum_congr fun e => ?_
    by_cases he : e ∈ F <;> simp [he]
  rw [h2, ← h1]
  exact hF

theorem inSpan_series [IsProbabilityMeasure P] {Γ : Fin j → Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (hZ : ∀ i, IsCentredGaussianField P (Z i) (Γ i)) (i : Fin j) {D : ℝ}
    (hD : ∀ e a, Γ i (e, a) (e, a) ≤ D) (a : LieIdx N) {u : Link ℤ → ℝ}
    (hu : Summable fun e => |u e|) :
    InSpan P Z (fun ω => ∑' f, u f * Lib.Misc.yc (Z i) f a ω) := by
  classical
  have hZm : ∀ i, Measurable (Z i) := fun i => (hZ i).1
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (abs_cov_le (hZ i) hD 0 0 a)
  obtain ⟨-, -, -, hG, -⟩ := gauss_series (hZ i) hD a hu
  have hGm : Measurable fun ω => ∑' f, u f * Lib.Misc.yc (Z i) f a ω :=
    Measurable.tsum fun f => (Lib.Misc.measurable_yc (hZm i) f a).const_mul _
  have hex : ∀ n : ℕ, ∃ F : Finset (Link ℤ),
      eLpNorm (fun ω => (∑ f ∈ F, u f * Lib.Misc.yc (Z i) f a ω) - ∑' f, u f * Lib.Misc.yc (Z i) f a ω) 2 P ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨F, hF⟩ := exists_tail u (δ := 1 / (((n : ℝ) + 1) * (Real.sqrt D + 1))) (by positivity)
    refine ⟨F, ?_⟩
    have hm : MemLp (fun ω => (∑' f, u f * Lib.Misc.yc (Z i) f a ω) - ∑ f ∈ F, u f * Lib.Misc.yc (Z i) f a ω) 2 P :=
      hG.sub (memLp_finsetSum _ fun f _ => (Lib.Misc.yc_memLp (hZ i) f a).const_mul _)
    have h1 := eLpNorm_toReal_sq hm
    have h2 := tail_second (hZ i) hD a hu F
    have hT : 0 ≤ ∑' e, |if e ∈ F then 0 else u e| := tsum_nonneg fun _ => abs_nonneg _
    have h3 : D * (∑' e, |if e ∈ F then 0 else u e|) ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
      have hs := Real.sqrt_nonneg D
      have hsq := Real.sq_sqrt hD0
      have h4 : (∑' e, |if e ∈ F then 0 else u e|) * (Real.sqrt D + 1) ≤ 1 / ((n : ℝ) + 1) := by
        rw [lt_div_iff₀ (by positivity)] at hF
        rw [le_div_iff₀ hn]
        nlinarith
      have h5 : Real.sqrt D * (∑' e, |if e ∈ F then 0 else u e|) ≤ 1 / ((n : ℝ) + 1) := by
        nlinarith
      calc D * (∑' e, |if e ∈ F then 0 else u e|) ^ 2
          = (Real.sqrt D * (∑' e, |if e ∈ F then 0 else u e|)) ^ 2 := by
            rw [mul_pow, hsq]
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hs hT) h5 2
    have h6 : (eLpNorm (fun ω => (∑' f, u f * Lib.Misc.yc (Z i) f a ω) -
        ∑ f ∈ F, u f * Lib.Misc.yc (Z i) f a ω) 2 P).toReal ≤ 1 / ((n : ℝ) + 1) := by
      refine (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) (two_ne_zero)).1 ?_
      rw [h1]
      exact h2.trans h3
    have h7 : (fun ω => (∑ f ∈ F, u f * Lib.Misc.yc (Z i) f a ω) - ∑' f, u f * Lib.Misc.yc (Z i) f a ω) =
        -(fun ω => (∑' f, u f * Lib.Misc.yc (Z i) f a ω) - ∑ f ∈ F, u f * Lib.Misc.yc (Z i) f a ω) := by
      funext ω
      simp
    rw [h7, eLpNorm_neg, ← ENNReal.ofReal_toReal hm.2.ne]
    exact ENNReal.ofReal_le_ofReal h6
  choose F hF using hex
  have hX : ∀ n, InSpan P Z (fun ω => ∑ f ∈ F n, u f * Lib.Misc.yc (Z i) f a ω) := fun n =>
    InSpan.sum hZm (F n) fun f _ => (inSpan_single hZm (i, (f, a))).smul (u f)
  refine InSpan.of_tendsto hZm hGm hX ?_
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => bot_le) hF

end YMFlow.M1.Covariance
