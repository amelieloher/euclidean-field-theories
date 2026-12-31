module

public import SigmaModel.Proofs.Bg.Paths.Bessel.Modes
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Cutoff Fourier series in Schwartz space

Compatibility of the nested cutoffs in L8308–L8313 requires convergence on
Schwartz tests so that a tempered distribution can be applied to the series.
-/

public section

open Filter FourierTransform
open scoped SchwartzMap Topology

namespace SigmaModel.Bg.Bessel

private theorem schwartz_sum {ι : Type} (f : ι → 𝓢(Amb 2, ℂ))
    (hs : ∀ p q, Summable fun k => SchwartzMap.seminorm ℂ p q (f k)) :
    ∃ g : 𝓢(Amb 2, ℂ), HasSum f g ∧ ∀ x, g x = ∑' k, f k x := by
  let u (q : ℕ) (k : ι) := SchwartzMap.seminorm ℂ 0 q (f k)
  have hu (q : ℕ) (_ : (q : ENat) ≤ ⊤) : Summable (u q) := hs 0 q
  have hd (q : ℕ) (k : ι) (x : Amb 2) (_ : (q : ENat) ≤ ⊤) :
      ‖iteratedFDeriv ℝ q (f k) x‖ ≤ u q k :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ _ _ _
  have hdiff := contDiff_tsum (fun k => (f k).smooth ⊤) hu hd
  have hder (q : ℕ) (x : Amb 2) :
      iteratedFDeriv ℝ q (fun y => ∑' k, f k y) x =
        ∑' k, iteratedFDeriv ℝ q (f k) x :=
    iteratedFDeriv_tsum_apply (fun k => (f k).smooth ⊤) hu hd le_top x
  let df (p q : ℕ) (k : ι) (x : Amb 2) := ‖x‖ ^ p • iteratedFDeriv ℝ q (f k) x
  have hdf (p q : ℕ) (k : ι) (x : Amb 2) :
      ‖df p q k x‖ ≤ SchwartzMap.seminorm ℂ p q (f k) := by
    simpa only [df, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) p)] using
      SchwartzMap.le_seminorm ℂ p q (f k) x
  have hdecay (p q : ℕ) (x : Amb 2) :
      ‖x‖ ^ p * ‖iteratedFDeriv ℝ q (fun y => ∑' k, f k y) x‖ ≤
        ∑' k, SchwartzMap.seminorm ℂ p q (f k) := by
    have h := (hs p q).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hdf p q k x)
    have ht := (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (fun k => hdf p q k x) (hs p q))
    rw [hder, ← norm_smul_of_nonneg (pow_nonneg (norm_nonneg x) p), ← tsum_const_smul'']
    exact ht
  let g : 𝓢(Amb 2, ℂ) := ⟨fun x => ∑' k, f k x, hdiff, fun p q => ⟨_, hdecay p q⟩⟩
  refine ⟨g, ?_, fun _ => rfl⟩
  change Tendsto (fun I : Finset ι => ∑ k ∈ I, f k) atTop (𝓝 g)
  rw [(schwartz_withSeminorms ℂ (Amb 2) ℂ).tendsto_nhds]
  rintro ⟨p, q⟩ ε hε
  have hunif := tendstoUniformlyOn_tsum (hs p q) (s := Set.univ)
    (fun k x _ => hdf p q k x)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (by positivity)] with I hI
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ p q _ (M := ε / 2) (by positivity)
    fun x => ?_) (by linarith)
  have hsum : iteratedFDeriv ℝ q (⇑(∑ k ∈ I, f k)) x =
      ∑ k ∈ I, iteratedFDeriv ℝ q (f k) x := by
    have he : ⇑(∑ k ∈ I, f k) = fun y => ∑ k ∈ I, f k y := by ext y; simp [sum_apply]
    rw [he, iteratedFDeriv_fun_sum_apply fun k _ => (f k).contDiffAt q]
  have hg : iteratedFDeriv ℝ q (⇑g) x = ∑' k, iteratedFDeriv ℝ q (f k) x := hder q x
  have hbound := (hI x (Set.mem_univ x)).le
  simp only [dist_eq_norm, df, ← Finset.smul_sum, tsum_const_smul''] at hbound
  have he : ⇑(∑ k ∈ I, f k - g) = ⇑(∑ k ∈ I, f k) - ⇑g := rfl
  rw [he, iteratedFDeriv_sub_apply, hsum, hg,
    ← norm_smul_of_nonneg (pow_nonneg (norm_nonneg x) p), smul_sub]
  · simpa only [norm_sub_rev] using hbound
  · exact SchwartzMap.contDiffAt _ q
  · exact g.contDiffAt q

private theorem fourier_mode_seminorm (a : Amb 2) (L : ℝ)
    (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, SchwartzMap.seminorm ℂ p q (𝓕 (cutoffSquareMode a L k χ hc)) ≤
      C * (1 + ‖frequency L k‖) ^ p := by
  let C := 2 ^ p * (Finset.Iic (p, q)).sup (fun i => SchwartzMap.seminorm ℂ i.1 i.2) (𝓕 χ)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨C, hC, fun k => SchwartzMap.seminorm_le_bound ℂ p q _ (by positivity) fun x => ?_⟩
  have he : ⇑(𝓕 (cutoffSquareMode a L k χ hc) : 𝓢(Amb 2, ℂ)) =
      fun y => squareMode a L k 0 • 𝓕 χ (y - frequency L k) :=
    funext (fourier_cutoffMode a L k χ hc)
  have hdiff : ContDiffAt ℝ q (fun y => 𝓕 χ (y - frequency L k)) x :=
    ((SchwartzMap.smooth (𝓕 χ) q).comp (by fun_prop)).contDiffAt
  rw [he, iteratedFDeriv_const_smul_apply' hdiff, norm_smul, norm_squareMode, one_mul,
    iteratedFDeriv_comp_sub]
  have hn : ‖x‖ ≤ (1 + ‖x - frequency L k‖) * (1 + ‖frequency L k‖) := by
    have ha : x - frequency L k + frequency L k = x := sub_add_cancel _ _
    have hb := norm_add_le (x - frequency L k) (frequency L k)
    rw [ha] at hb
    nlinarith [mul_nonneg (norm_nonneg (x - frequency L k)) (norm_nonneg (frequency L k))]
  calc
    _ ≤ ((1 + ‖x - frequency L k‖) * (1 + ‖frequency L k‖)) ^ p *
        ‖iteratedFDeriv ℝ q (⇑(𝓕 χ : 𝓢(Amb 2, ℂ))) (x - frequency L k)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn _) (norm_nonneg _)
    _ = ((1 + ‖x - frequency L k‖) ^ p *
        ‖iteratedFDeriv ℝ q (⇑(𝓕 χ : 𝓢(Amb 2, ℂ))) (x - frequency L k)‖) *
        (1 + ‖frequency L k‖) ^ p := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (p, q)) le_rfl le_rfl _ _)
      (by positivity)

theorem hasSum_cutoff_modes (a : Amb 2) (L : ℝ) (hL : 0 < L)
    (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ) (c : Mode → ℂ)
    (h : ∀ p : ℕ, ∃ C : ℝ, ∀ k, (1 + ‖frequency L k‖) ^ p * ‖c k‖ ≤ C) :
    ∃ g : 𝓢(Amb 2, ℂ), HasSum (fun k => c k • cutoffSquareMode a L k χ hc) g := by
  let f (k : Mode) := c k • 𝓕 (cutoffSquareMode a L k χ hc)
  have hs (p q : ℕ) : Summable fun k => SchwartzMap.seminorm ℂ p q (f k) := by
    obtain ⟨A, hA, h₁⟩ := fourier_mode_seminorm a L χ hc p q
    obtain ⟨B, h₂⟩ := h (p + 4)
    refine ((summable_decay_frequency L hL).mul_left (A * B)).of_nonneg_of_le
      (fun _ => apply_nonneg _ _) fun k => ?_
    let r := 1 + ‖frequency L k‖
    have hr : 0 < r := by dsimp [r]; positivity
    have hb : r ^ p * ‖c k‖ ≤ B * decay (frequency L k) := by
      have he : decay (frequency L k) = (r ^ (4 : ℕ))⁻¹ := by
        change r ^ (-(4 : ℝ)) = _
        rw [Real.rpow_neg hr.le]
        congr 1
        exact Real.rpow_natCast r 4
      rw [he, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr _)]
      simpa only [pow_add, mul_right_comm] using h₂ k
    calc
      _ = ‖c k‖ * SchwartzMap.seminorm ℂ p q (𝓕 (cutoffSquareMode a L k χ hc)) := by
        exact map_smul_eq_mul _ _ _
      _ ≤ ‖c k‖ * (A * r ^ p) := mul_le_mul_of_nonneg_left (h₁ k) (norm_nonneg _)
      _ = A * (r ^ p * ‖c k‖) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hA
  obtain ⟨g, hg, _⟩ := schwartz_sum f hs
  exact ⟨𝓕⁻ g, by simpa [f] using (fourierInvCLM ℂ 𝓢(Amb 2, ℂ)).hasSum hg⟩

end SigmaModel.Bg.Bessel
