module

public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.PrescribedEnds.Average
import KPZ.Proofs.Sec09a.PrescribedEnds.CutEstimate
import KPZ.Proofs.Sec09a.PrescribedEnds.InfoBound
import KPZ.Proofs.Sec09a.PrescribedEnds.Sampling
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Prescribing both ends

Lemma 9.6. Recenter the crossing at both endpoints
and join it to fresh buffers, with the conditional information as the cost
of the change of law. Averaging over the cut run gives part (i). The fixed-scale
entropy bound at duration `3s` and the logarithmic information bound give part
(ii).
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ

open PrescribedEnds

private theorem noiseSigma_sampled {Ω : Type} (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (S : Set (ℝ × Plane)) :
    noiseSigma (fun h (p : Ω × Path) => ξ h p.1) S = pathNoiseSigma ξ S := by
  unfold pathNoiseSigma noiseSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]

private theorem hatGrowthSize_one_le {Ω : Type} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    1 ≤ hatGrowthSize η d v P ξ t := (growth_one_le η d v P ξ t).trans (le_max_left _ _)

private theorem hatGrowthSizeMax_one_le {Ω : Type} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) {N : ℕ} (hN : 4 ≤ N) :
    1 ≤ hatGrowthSizeMax η d v P ξ N := by
  unfold hatGrowthSizeMax
  let j : Finset.Icc 4 ⌊(N : ℝ)⌋₊ := ⟨4, Finset.mem_Icc.2 ⟨le_rfl, by simpa using hN⟩⟩
  have hb : BddAbove (range fun j : Finset.Icc 4 ⌊(N : ℝ)⌋₊ =>
      hatGrowthSize η d v P ξ ((j : ℕ) : ℝ)) := (finite_range _).bddAbove
  exact (hatGrowthSize_one_le η d v P ξ 4).trans (le_ciSup hb j)

private theorem error_ge_log {Ω : Type} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) {N s : ℕ} (hN : 4 ≤ N) :
    Real.log N ≤ Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * s / N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h := hatGrowthSizeMax_one_le η d v P ξ hN
  have hl := Real.log_nonneg hN'
  exact le_add_of_nonneg_right (by positivity)

private theorem join_constants_le_log {K : ℝ} (hK : 1 ≤ K) {N u : ℕ}
    (hN : 64 ≤ N) (hu : 4 ≤ u) (huN : u ≤ N) :
    2 * Real.log (2 * Real.pi * u) + 1 / 3 + 4 * Real.log K ≤
      (2 + (2 * Real.log (2 * Real.pi) + 1 / 3 + 4 * Real.log K) / Real.log 64) * Real.log N := by
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hC : 0 ≤ (2 * Real.log (2 * Real.pi) + 1 / 3 + 4 * Real.log K) / Real.log 64 := by
    have := Real.log_nonneg hπ
    have := Real.log_nonneg hK
    positivity
  have hN' : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0 : ℝ) < 64) hN') hC
  rw [div_mul_cancel₀ _ h64.ne'] at h₁
  rw [Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (by exact_mod_cast (show u ≠ 0 by omega))]
  have hu' : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have huN' : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast huN
  have h₂ := Real.log_le_log hu' huN' 
  linarith only [h₁, h₂]

private theorem average_cut_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N a n : ℕ} (hRun : IsCutRun N a n)
    (I : ℕ → ℝ≥0∞) (hI : (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Ico a (a + n), I k ≠ ⊤)
    (F : Ω → ℝ) (G D : ℕ → ℝ) (loss : ℝ)
    (h : ∀ k ∈ Finset.Ico a (a + n), ∃ P' : Measure Ω, IsProbabilityMeasure P' ∧
      klDiv P' P ≤ I k ∧ Integrable F P' ∧ G k + D k - loss - 4 * (I k).toReal ≤ ∫ ω, F ω ∂P') :
    ∃ P' : Measure Ω, IsProbabilityMeasure P' ∧
      klDiv P' P ≤ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Ico a (a + n), I k ∧ Integrable F P' ∧
      runAverage a n G + runAverage a n D - loss -
        4 * ((n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Ico a (a + n), I k).toReal ≤ ∫ ω, F ω ∂P' := by
  classical
  let t := Finset.Ico a (a + n)
  have hn : n ≠ 0 := by have := hRun.1; have := hRun.2.1; omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have htc : t.card = n := by simp [t]
  have ht := Finset.card_pos.mp (htc.symm ▸ Nat.pos_of_ne_zero hn)
  have hinv : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hsum : ∑ k ∈ t, I k ≠ ⊤ := by
    intro he
    exact hI (by rw [show Finset.Ico a (a + n) = t from rfl, he, ENNReal.mul_top hinv])
  have hik (k : ℕ) (hk : k ∈ t) : I k ≠ ⊤ :=
    ne_top_of_le_ne_top hsum (Finset.single_le_sum (fun _ _ => bot_le) hk)
  let Q (k : ℕ) : Measure Ω := if hk : k ∈ t then (h k hk).choose else P
  have hQ (k : ℕ) (hk : k ∈ t) : Q k = (h k hk).choose := by simp [Q, hk]
  have hprob (k : ℕ) : IsProbabilityMeasure (Q k) := by
    by_cases hk : k ∈ t
    · rw [hQ k hk]; exact (h k hk).choose_spec.1
    · simp [Q, hk]; infer_instance
  let _ := hprob
  have hkl (k : ℕ) (hk : k ∈ t) : klDiv (Q k) P ≤ I k := by
    rw [hQ k hk]; exact (h k hk).choose_spec.2.1
  have hFi (k : ℕ) (hk : k ∈ t) : Integrable F (Q k) := by
    rw [hQ k hk]; exact (h k hk).choose_spec.2.2.1
  have hac (k : ℕ) (hk : k ∈ t) : Q k ≪ P :=
    (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top (hik k hk) (hkl k hk))).1
  refine ⟨averageMeasure t Q, averageMeasure_probability ht fun k _ => hprob k, ?_,
    integrable_averageMeasure ht hFi, ?_⟩
  · have hh := (klDiv_averageMeasure_le ht hac).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hkl) bot_le)
    rwa [htc] at hh
  have hL (k : ℕ) (hk : k ∈ t) :
      G k + D k - loss - 4 * (I k).toReal ≤ ∫ ω, F ω ∂Q k := by
    rw [hQ k hk]; exact (h k hk).choose_spec.2.2.2
  have hle := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hL) (inv_nonneg.2 (Nat.cast_nonneg n))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, nsmul_eq_mul, htc] at hle
  rw [integral_averageMeasure hFi, htc, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum hik]
  unfold runAverage
  have hn'' : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn'
  calc
    _ = (n : ℝ)⁻¹ * (∑ k ∈ t, G k + ∑ k ∈ t, D k - n * loss -
        4 * ∑ k ∈ t, (I k).toReal) := by
      change (n : ℝ)⁻¹ * (∑ k ∈ t, G k) + (n : ℝ)⁻¹ * (∑ k ∈ t, D k) -
        loss - 4 * ((n : ℝ)⁻¹ * ∑ k ∈ t, (I k).toReal) = _
      simp only [mul_add, mul_sub, ← mul_assoc, hn'', one_mul]
      ring
    _ ≤ _ := hle

/-- Lemma 9.6(i), with the sampled estimates and tails taken by their fixed statements. -/
public theorem prescribedEnds_partI_of (h1 : SampledInterval.partI.Stmt)
    (h2 : SampledInterval.partII.Stmt) (h4 : CutsJoins.partBounds.Stmt)
    (h5 : ConcavityTails.partHeight.Stmt) (h6 : SampledPathTails.Stmt) (h7 : RoughBounds.Stmt) :
    PrescribedEnds.partI.Stmt := by
  intro η Cw hCw
  obtain ⟨C₁, hC₁, hsample⟩ := h1 η Cw hCw
  obtain ⟨C₄, hC₄, hcuts⟩ := h4 η Cw hCw
  obtain ⟨K, hK, hinfo⟩ := info_le_log h2 h5 h6 h7 η Cw hCw
  let B := 1 + C₄ * 2
  let L := 2 + (2 * Real.log (2 * Real.pi) + 1 / 3 + 4 * Real.log B) / Real.log 64
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hL : 0 < L := by
    have hp : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have := Real.log_nonneg hp
    have := Real.log_nonneg hB
    have := Real.log_pos (by norm_num : (1 : ℝ) < 64)
    dsimp only [L]
    positivity
  refine ⟨C₁ + L + 4 * K, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n hRun s hs hsN i hmesh u hu hus
  let μ := heightSampledLaw η d v P ξ N
  let T : ℝ := s + 2 * (u : ℝ)
  let ξ₀ : NoiseSpace ⊤ → (Ω × Path) → ℝ := fun h p => ξ h p.1
  let X (k : ℕ) (p : Ω × Path) := p.2 k
  let Y (k : ℕ) (p : Ω × Path) := p.2 ((k + s : ℕ) : ℝ)
  let I (k : ℕ) := cutInfo i μ ξ₀ k ((k + s : ℕ) : ℝ) (X k) (Y k)
  let t := Finset.Ico a (a + n)
  let F := twoEndedHeight η d v ξ 0 T 0 0
  let G (k : ℕ) := ∫ p : Ω × Path,
    freeHeight η d v ξ k ((k + s : ℕ) : ℝ) (X k p) (Y k p) p.1 ∂μ
  let D (k : ℕ) := (∫ p : Ω × Path, ‖Y k p - X k p‖ ^ 2 ∂μ) / (2 * s)
  let err := Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * s / N
  let loss := (4 : ℝ) ^ (i + 1) / u + 2 * Real.log (2 * Real.pi * u) + 1 / 3 +
    4 * Real.log B - 2 * meanHeight η d v P ξ u
  have hN : 64 ≤ N := hRun.1
  have hN₂ : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  obtain ⟨hμ, hf⟩ := probability_sampled_fst (η := η) hw.d_pos hw.v_pos.le hN₂ hξ
  let _ : IsProbabilityMeasure μ := hμ
  have hξ₀ : IsRegularWhiteNoise ⊤ ξ₀ μ := hξ.comp_measurePreserving hf
  have hIdef : (n : ℝ≥0∞)⁻¹ * ∑ k ∈ t, I k = crossingInfoPast η d v P ξ N a n s i := by
    unfold I cutInfo indexPair X Y ξ₀ crossingInfoPast t
    simp only [noiseSigma_sampled, μ]
  have hlog := hinfo Ω P ξ hξ d v hw N a n s i hRun hs hsN hmesh hμ
  have hIf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlog
  have hsum : ∑ k ∈ t, I k ≠ ⊤ := by
    intro he
    have h := hIdef
    rw [he, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))] at h
    exact hIf h.symm
  obtain ⟨hG, hmG⟩ := hsample Ω P ξ hξ d v hw N a n hRun s hs hsN
  obtain ⟨C₂, _, hdispl⟩ := h2 η Cw hCw
  have hD := (hdispl Ω P ξ hξ d v hw N a n hRun s hs hsN i hmesh).1
  have hsr : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hur : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 2 ≤ u by omega)
  have htail := (hcuts d v hw.toWindow ⊤ le_top le_top Ω P ξ hξ 2 (by decide)
    (joinTimes s u) (joinTimes_spacing hsr hur) 0 0).2
  have herr := joinError_exp (η := η) hξ hw.d_pos hw.v_pos.le hsr hur hC₄ (by
    simpa [joinTimes] using htail)
  have hc k (hk : k ∈ t) : ∃ P' : Measure Ω, IsProbabilityMeasure P' ∧
      klDiv P' P ≤ I k ∧ Integrable F P' ∧ G k + D k - loss - 4 * (I k).toReal ≤ ∫ ω, F ω ∂P' := by
    have hx : Measurable (X k) := (continuous_eval_const _).measurable.comp measurable_snd
    have hy : Measurable (Y k) := (continuous_eval_const _).measurable.comp measurable_snd
    have hab : ((k + s : ℕ) : ℝ) - k = s := by push_cast; ring
    have hGu : Integrable (fun p : Ω × Path => freeHeight η d v ξ₀ k ((k + s : ℕ) : ℝ)
        (X k p) (Y k p) p) μ := by
      simpa only [ξ₀, freeHeight, height_precomp] using hG k hk
    have hI : I k ≠ ⊤ := ne_top_of_le_ne_top hsum (Finset.single_le_sum (fun _ _ => bot_le) hk)
    obtain ⟨P', hP', hkl, hFi, hmean⟩ := prescribed_cut (η := η) h5 i hw.d_pos hw.v_pos hur
      (by rw [hab]; exact_mod_cast hus) hξ₀ hξ hx hy hI hGu (hD k hk)
      (zero_lt_one.trans_le hB) (by rwa [hab])
    rw [hab] at hFi hmean
    simp only [ξ₀, freeHeight, height_precomp] at hmean
    refine ⟨P', hP', hkl, hFi, ?_⟩
    change 2 * meanHeight η d v P ξ u + G k + D k - (4 : ℝ) ^ (i + 1) / u -
      2 * Real.log (2 * Real.pi * u) - 1 / 3 - 4 * ((I k).toReal + Real.log B) ≤
        ∫ ω, F ω ∂P' at hmean
    dsimp only [loss]
    linarith only [hmean]
  obtain ⟨P', hP', hkl, hFi, hmean⟩ := average_cut_bound hRun I (by rwa [hIdef]) F G D loss hc
  rw [hIdef] at hkl hmean
  have hTi : ((s + 2 * u : ℕ) : ℝ) = T := by push_cast; rfl
  rw [hTi]
  refine ⟨P', hP', hkl, hFi, ?_⟩
  have hDmean : runAverage a n D = meanSquaredDisplacement η d v P ξ N a n s / (2 * s) := by
    unfold meanSquaredDisplacement runAverage D
    simp only [← Finset.sum_div, mul_div_assoc, X, Y, μ]
  have hGmean : velocity η d v P ξ * s - C₁ * err ≤ runAverage a n G :=
    by linarith only [(abs_le.1 hmG).1]
  have hImean : (crossingInfoPast η d v P ξ N a n s i).toReal ≤ K * Real.log N := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlog
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hnon := Real.log_nonneg hN'
    rwa [ENNReal.toReal_ofReal (mul_nonneg hK.le hnon)] at hh
  have hLmean := join_constants_le_log hB hN hu (show u ≤ N by omega)
  have hlogerr := error_ge_log η d v P ξ (show 4 ≤ N by omega) (s := s)
  have hLerr := mul_le_mul_of_nonneg_left hlogerr (show 0 ≤ L + 4 * K by positivity)
  have hm : meanHeight η d v P ξ u = velocity η d v P ξ * u - deficit η d v P ξ u :=
    by unfold deficit; ring
  rw [hDmean] at hmean
  dsimp only [loss, F] at hmean
  rw [hm] at hmean
  dsimp only [T]
  nlinarith only [hmean, hGmean, hImean, hLmean, hLerr]

/-- Lemma 9.6(ii), using the prescribed law at buffer length equal to the crossing length. -/
public theorem prescribedEnds_partII_of (h1 : SampledInterval.partI.Stmt)
    (h2 : SampledInterval.partII.Stmt) (h3 : Deficit.Stmt) (h4 : CutsJoins.partBounds.Stmt)
    (h5 : ConcavityTails.partHeight.Stmt) (h6 : SampledPathTails.Stmt) (h7 : RoughBounds.Stmt) :
    PrescribedEnds.partII.Stmt := by
  intro η Cw hCw C₀ hC₀
  obtain ⟨C₁, hC₁, hprescribed⟩ := prescribedEnds_partI_of h1 h2 h4 h5 h6 h7 η Cw hCw
  obtain ⟨C₂, hC₂, hsample⟩ := h2 η Cw hCw
  obtain ⟨C₃, hC₃, hdef⟩ := h3 η Cw hCw
  obtain ⟨C₅, c, _, hc, htail⟩ := h5
  let B := C₀ + C₃
  let J := B / c
  let L := (2 + C₁) * B + 4 + C₃
  let K := 2 * (L + J * (1 + C₂ + |Real.log C₅|))
  have hB : 0 < B := by dsimp [B]; linarith
  have hJ : 0 < J := by dsimp [J]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(1 + 8 * K) ^ 2, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n hRun s hs hsN i hmesh b hb hmesh₁ hmesh₂ hbudget
  let T : ℝ := 3 * s
  let A := twoEndedGrowthSize η d v P ξ T
  let m := meanHeight η d v P ξ T
  let γ := velocity η d v P ξ
  let M := meanSquaredDisplacement η d v P ξ N a n s
  let I := crossingInfoPast η d v P ξ N a n s i
  let u := M / (s * b)
  let err := Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * s / N
  have hs₀ : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs₂ : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hT : 0 + 2 ≤ T := by dsimp [T]; linarith
  have hM : 0 ≤ M := by
    unfold M meanSquaredDisplacement runAverage
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hA : 0 < A := zero_lt_one.trans_le (growth_one_le η d v P ξ T)
  have herr₀ : 0 ≤ err := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N from
    le_trans (by decide : 1 ≤ 64) hRun.1))).trans (error_ge_log η d v P ξ
      (le_trans (by decide : 4 ≤ 64) hRun.1))
  have hDₛ := (hdef Ω P ξ hξ d v hw).2.2.2.2.1 s hs₂ |>.1
  have hDₜ := (hdef Ω P ξ hξ d v hw).2.2.2.2.1 T (by simpa only [zero_add] using hT) |>.1
  have hhat := hatGrowthSize_one_le η d v P ξ T
  change err + deficit η d v P ξ s + hatGrowthSize η d v P ξ T ≤ C₀ * b at hbudget
  have hbig : C₀ * b + C₃ ≤ B * b := by
    dsimp only [B]
    nlinarith only [mul_nonneg hC₃.le (sub_nonneg.mpr hb)]
  have he : err ≤ B * b := by linarith only [hbudget, hDₛ, hhat, hbig]
  have hD : deficit η d v P ξ s ≤ B * b := by
    have hh := mul_le_mul_of_nonneg_right (show C₀ ≤ B by dsimp [B]; linarith) hb₀.le
    linarith only [hbudget, herr₀, hhat, hh]
  have hA' : A ≤ B * b := by
    have hh : A ≤ hatGrowthSize η d v P ξ T := le_max_left _ _
    linarith only [hbudget, herr₀, hDₛ, hbig, hh]
  obtain ⟨hInt, hI, _⟩ := hsample Ω P ξ hξ d v hw N a n hRun s hs hsN i hmesh
  have hI₀ : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI
  have hmesh' : ((4 : ℝ) ^ i)⁻¹ * M ≤ 4 * u := by
    have hp : 0 < (4 : ℝ) ^ i := by positivity
    have hh : (s : ℝ) * b ≤ 4 * (4 : ℝ) ^ i := by
      simpa only [pow_succ, mul_comm ((4 : ℝ) ^ i) 4] using hmesh₂.le
    rw [show M = u * ((s : ℝ) * b) by dsimp [u]; field_simp]
    calc
      _ ≤ ((4 : ℝ) ^ i)⁻¹ * (u * (4 * (4 : ℝ) ^ i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hu) (by positivity)
      _ = _ := by field_simp
  have hlog := Real.log_le_log (show 0 < 1 + ((4 : ℝ) ^ i)⁻¹ * M by positivity)
    (add_le_add le_rfl hmesh')
  have hIreal : I.toReal ≤ C₂ + Real.log (1 + 4 * u) := by
    have hpos : 0 ≤ C₂ + Real.log (1 + ((4 : ℝ) ^ i)⁻¹ * M) := by
      have := Real.log_nonneg (show 1 ≤ 1 + ((4 : ℝ) ^ i)⁻¹ * M from le_add_of_nonneg_right (by positivity))
      linarith
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
    rw [ENNReal.toReal_ofReal hpos] at hh
    exact hh.trans (add_le_add le_rfl hlog)
  obtain ⟨P', hP', hkl, hFi, hlow⟩ :=
    hprescribed Ω P ξ hξ d v hw N a n hRun s hs hsN i hmesh s hs le_rfl
  let _ := hP'
  have hT' : ((s + 2 * s : ℕ) : ℝ) = T := by dsimp [T]; push_cast; ring
  rw [hT'] at hFi hlow
  have hklf : klDiv P' P ≠ ⊤ := ne_top_of_le_ne_top hI₀ hkl
  have hklr : (klDiv P' P).toReal ≤ I.toReal := ENNReal.toReal_mono hI₀ hkl
  let F := twoEndedHeight η d v ξ 0 T 0 0
  have hF : Measurable F :=
    (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
      hξ.toIsWhiteNoise 0 T hT).2.1 0 0
  have ht := (htail η d v ⊤ hw.d_pos hw.v_pos le_top Ω P ξ hξ 0 T hT 0 0).2.1
  simp only [sub_zero] at ht
  have hmom : (∫⁻ ω, ENNReal.ofReal (Real.exp (c / A * |F ω - m|)) ∂P) ≤
      ENNReal.ofReal C₅ := by
    simp_rw [div_mul_eq_mul_div]
    exact ht
  obtain ⟨hcent, habs⟩ := integral_abs_le_of_lintegral_exp hklf (hF.sub_const m) (div_pos hc hA) hmom
  have hcmean := integral_mono_ae hcent hcent.abs (ae_of_all _ fun ω => le_abs_self (F ω - m))
  rw [integral_sub hFi (integrable_const m), integral_const, probReal_univ, one_smul] at hcmean
  have hA'' : A / c ≤ J * b := by
    dsimp only [J]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hA' hc.le
  let vI := C₂ + Real.log (1 + 4 * u) + |Real.log C₅|
  have hlogu : 0 ≤ Real.log (1 + 4 * u) := Real.log_nonneg (by linarith)
  have hvI : 0 ≤ vI := by dsimp [vI]; positivity
  have habs' : (c / A) * (∫ ω, |F ω - m| ∂P') ≤ vI := by
    dsimp only [vI]
    linarith only [habs, hklr, hIreal, le_abs_self (Real.log C₅)]
  have habs'' : (∫ ω, |F ω - m| ∂P') ≤ (A / c) * vI := by
    have hh := (le_div_iff₀ (div_pos hc hA)).2 (mul_comm (c / A) _ ▸ habs')
    rwa [div_div_eq_mul_div, mul_comm vI A, ← div_mul_eq_mul_div] at hh
  have hlaw : (∫ ω, F ω ∂P') - γ * T ≤ C₃ + J * b * vI := by
    have hm : m - γ * T = -deficit η d v P ξ T := by dsimp [m, γ]; unfold deficit; ring
    linarith only [hcmean, habs'', mul_le_mul_of_nonneg_right hA'' hvI, hm, hDₜ]
  have hmeshcost : (4 : ℝ) ^ (i + 1) / s ≤ 4 * b := by
    apply (div_le_iff₀ hs₀).2
    rw [pow_succ]
    nlinarith only [hmesh₁]
  have hU : M / (2 * s) = u * b / 2 := by dsimp [u]; field_simp
  change γ * T + M / (2 * s) - 2 * deficit η d v P ξ s - (4 : ℝ) ^ (i + 1) / s -
    C₁ * err ≤ ∫ ω, F ω ∂P' at hlow
  rw [hU] at hlow
  have hbound : u * b ≤ 2 * (L + J * vI) * b := by
    dsimp only [L]
    nlinarith only [hlow, hlaw, hD, hmeshcost, mul_le_mul_of_nonneg_left he hC₁.le,
      mul_le_mul_of_nonneg_left hb hC₃.le]
  have hbound' := le_of_mul_le_mul_right hbound hb₀
  have hu' : u ≤ K * (1 + Real.log (1 + 4 * u)) := by
    dsimp only [K, vI] at hbound' ⊢
    nlinarith only [hbound',
      mul_nonneg hlogu (show 0 ≤ L + J * (C₂ + |Real.log C₅|) by positivity), hJ.le]
  have hmax := le_of_le_add_log hu hK.le hu'
  refine ⟨hInt, ?_⟩
  have hm := (div_le_iff₀ (mul_pos hs₀ hb₀)).1 hmax
  change M ≤ _
  nlinarith only [hm]

end KPZ
