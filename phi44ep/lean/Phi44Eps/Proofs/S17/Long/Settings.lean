module

public import Phi44Eps.Proofs.S17.Long.Inputs
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Induction.Settings
import Phi44Eps.Proofs.S17.Shell.Convolution
import Phi44Eps.Proofs.S17.Sites.Far
import Phi44Eps.Proofs.S17.Sites.Near

/-!
# The bounds for all lengths

The hypotheses `Inputs` of the proof of Lemma 17.7 hold in the setting of Section 17 (`exists_inputs`). They are the results of Section 16 and e.junc.conv, e.junc.near, e.junc.faraway, with every absolute constant replaced
by `Λ`; this is e.junc.cond (paper `paper/phi44eps.tex`, line 6846).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.LongLengths

private theorem two_le_start (K : GoodTorusConstants) : ForJunctionSettings K fun _ M _ => 2 ≤ M.s₀ :=
  ⟨2, .of_forall fun _ => .of_forall fun _ _ h => ⟨1, one_pos, fun _ _ hM => h.trans hM.Rstar_le⟩⟩

private theorem eventually_half {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝[>] (0 : ℝ), P c) : ∀ᶠ c in 𝓝[>] (0 : ℝ), P (c / 2) := by
  refine Tendsto.eventually (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) h
  · have h1 : Tendsto (fun c : ℝ => c / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
    rw [zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact half_pos (Set.mem_Ioi.1 hc)

theorem exists_inputs (K : GoodTorusConstants) : ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∃ C₁ C₂ : ℝ, ForJunctionSettings K fun J M Rmax => Inputs c₁ C₁ C₂ J M Rmax := by
  obtain ⟨m, hm, Cd, hCd, hd⟩ := SmoothGrad.exists_d_inv_bounds
  filter_upwards [obsMass K, obsNaturalSizeLinearBounds K, weightedConvolution K, eventually_half (weightedConvolution K), farSites K, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)]
    with c₁ ⟨Ca, hCa, g₁, hg₁, H₁⟩ ⟨Cm, hCm, g₂, hg₂, H₂⟩ ⟨Cc, hCc, H₃⟩ ⟨Ch, hCh, H₄⟩ H₅ ⟨hc, hc'⟩
  obtain ⟨C₁, hC₁, H₅⟩ := ((eventually_ge_atTop (16 / c₁)).and H₅).exists
  have hC₁0 : 0 < C₁ := (div_pos (by norm_num) hc).trans_le hC₁
  obtain ⟨Cn, hCn, H₆⟩ := nearSites K C₁ (2 * Cd + Ca) hC₁0
  refine ⟨C₁, 2 * Cd + Ca, ?_⟩
  have G := ((two_le_start K).and ((Induction.obs_to_junction hg₁ H₁).and ((Induction.obs_to_junction hg₂ H₂).and (H₃.and (H₄.and (H₅.and H₆)))))).with_conditions 0
    fun _ => 16 + C₁ + |TestVector.heatConst| + m⁻¹ + Ca + Cm 4 + Cc + Ch + Cn + |NaturalSize.expMoment 2| + |NaturalSize.expMoment 4|
  refine G.mono ?_
  rintro J M Rmax ⟨⟨hk1, hk, hΛ1, hD, hpow⟩, hs₀, ⟨hM, -, F₁⟩, ⟨-, -, F₂⟩, F₃, F₄, F₅, F₆⟩
  have p1 := abs_nonneg TestVector.heatConst
  have p2 := abs_nonneg (NaturalSize.expMoment 2)
  have p3 := abs_nonneg (NaturalSize.expMoment 4)
  have p4 := inv_pos.2 hm
  have p5 := hCm 4
  have q1 := le_abs_self TestVector.heatConst
  have q2 := le_abs_self (NaturalSize.expMoment 2)
  have q3 := le_abs_self (NaturalSize.expMoment 4)
  have hΛ : 0 < J.Λ := by linarith
  have hα := (alpha_bounds hM).1
  refine
    { adm := hM
      two_le := hs₀
      c_pos := hc
      c_le := hc'.le
      C_ge := hC₁
      C_le := by linarith
      k_ge := by unfold junctionC₄ at hk; unfold junctionC₃ at hk ⊢; linarith
      Λ_ge := by linarith
      pow_le := hpow
      heat_le := by linarith
      d_le := fun t ht => ?_
      quad := fun t ht htR => ?_
      cov_sum := fun s hs hsR => ?_
      centred := fun R h f hR hR' => ?_
      moment_two := by linarith
      moment_four := by linarith
      conv := fun R s h x₀ 𝒦 h1 h2 h3 h4 h5 h6 f => ?_
      conv_half := fun R s h x₀ 𝒦 h1 h2 h3 h4 h5 b => ?_
      near := fun R s t h x₀ h1 h2 h3 h4 h5 h6 F f hF hf hFf => ?_
      far := F₅ }
  · have htα := Real.rpow_pos_of_pos ht M.α
    have h1 := (hd M hM t ht).1
    have h2 : M.d t ≤ (m * t ^ M.α)⁻¹ := by
      rw [← inv_inv (M.d t)]
      exact inv_anti₀ (mul_pos hm htα) h1
    refine h2.trans ?_
    rw [mul_inv, Real.rpow_neg ht.le]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 htα.le)
  · have ht0 : 0 < t := by linarith
    have he := exp_one_mem.1
    have h1 : t ≤ Real.exp 1 * t := by nlinarith
    obtain ⟨-, a2, a3⟩ := F₁ (Real.exp 1 * t) (ht.le.trans h1) htR
    have h2 : M.chi (.ofReal (Real.exp 1 * t)) ≤ ∑ x, M.cov (.ofReal (Real.exp 1 * t)) x 0 * Real.exp (8 * c₁ * torusNorm x / (Real.exp 1 * t)) := by
      refine Finset.sum_le_sum fun x _ => le_mul_of_one_le_right (a2 x) (Real.one_le_exp ?_)
      have : 0 ≤ torusNorm x := norm_nonneg _
      positivity
    have h3 := (hd M hM t ht0).2
    have h4 : t ^ M.α ≤ (Real.exp 1 * t) ^ M.α := Real.rpow_le_rpow ht0.le h1 (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 hCd.le
    linarith [h2.trans a3]
  · refine (F₁ s hs hsR).2.2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))
  · refine ((F₂ R h hR hR' 4 (by norm_num)).1 f).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ R ^ (M.α / 2) := Real.rpow_nonneg (by linarith) _
    have h2 := Real.sqrt_nonneg (sqNorm f)
    gcongr
    linarith
  · refine ((F₃ R s h x₀ 𝒦 h1 h2 h3 h4 h5).1 h6 f).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    gcongr
    linarith
  · refine ((F₄ R s h x₀ 𝒦 h1 h2 h3 h4 h5).2 b).trans (ENNReal.ofReal_le_ofReal ?_)
    have h6 : 0 ≤ starNormSq (c₁ / 2 / 8) R x₀ b := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    gcongr
    linarith
  · refine (F₆ R s t h x₀ h1 h2 h3 h4 h5 h6 F f hF hf hFf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hs0 : 0 < s := by linarith
    have h7 : 0 ≤ cutRadius C₁ J.Λ R s := mul_nonneg hC₁0.le (add_nonneg hΛ.le (Real.log_nonneg ((one_le_div hs0).2 h2)))
    have h8 := Real.rpow_nonneg hs0.le M.α
    gcongr
    linarith

end Phi44Eps.Proofs.LongLengths
