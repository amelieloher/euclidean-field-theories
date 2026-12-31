module

public import KPZ.Proofs.Sec09a.SampledInterval.CutDefect
import KPZ.Proofs.Sec09a.SampledInterval.Average
import KPZ.Proofs.Sec09a.SampledInterval.Box
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import KPZ.Proofs.Common.GaussianKernels

/-!
# A sampled interval, height bound

Lemma 9.5(i), in the proof of Lemma 9.5. Comparing the one-cut and two-cut
decompositions eliminates the common suffix. The prefix means telescope
over the run of cuts.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace KPZ

open SampledIntervalProof

private theorem hatGrowthSize_le_max {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ} {r N : ℕ} (hr : 4 ≤ r) (ht : r ≤ N) :
    hatGrowthSize η d v P ξ r ≤ hatGrowthSizeMax η d v P ξ N := by
  let S := Finset.Icc 4 ⌊(N : ℝ)⌋₊
  let j : S := ⟨r, Finset.mem_Icc.2 ⟨hr, by simpa only [Nat.floor_natCast] using ht⟩⟩
  let f (k : S) := hatGrowthSize η d v P ξ ((k : ℕ) : ℝ)
  exact le_ciSup (Finite.bddAbove_range f) j

private theorem mean_and_size_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ ξ' : NoiseSpace ⊤ → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) (hξ' : IsWhiteNoise ⊤ ξ' P)
    {t : ℝ} (ht : 2 ≤ t) :
    meanHeight η d v P ξ t = meanHeight η d v P ξ' t ∧
      twoEndedGrowthSize η d v P ξ t = twoEndedGrowthSize η d v P ξ' t := by
  let F (ζ : NoiseSpace ⊤ → Ω → ℝ) := twoEndedHeight η d v ζ 0 t 0 0
  have hm {ζ : NoiseSpace ⊤ → Ω → ℝ} (hζ : IsWhiteNoise ⊤ ζ P) : Measurable (F ζ) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ζ hζ 0 t (by linarith)).2.1 0 0
  have he := Foundations.twoEndedLaw η d v ⊤ hd hv le_top Ω P ξ hξ Ω P ξ' hξ' 1
    (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => 0) (fun _ => by linarith)
  have he' : P.map (F ξ) = P.map (F ξ') := by
    have H (ζ : NoiseSpace ⊤ → Ω → ℝ) (hζ : IsWhiteNoise ⊤ ζ P) :
        (P.map (fun ω (_ : Fin 1) => F ζ ω)).map (fun f => f 0) = P.map (F ζ) :=
      Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.2 fun _ => hm hζ)
    exact (H ξ hξ).symm.trans ((congrArg (fun Q => Q.map fun f : Fin 1 → ℝ => f 0) he).trans (H ξ' hξ'))
  constructor
  · have H (ζ : NoiseSpace ⊤ → Ω → ℝ) (hζ : IsWhiteNoise ⊤ ζ P) :
        (∫ x, x ∂P.map (F ζ)) = meanHeight η d v P ζ t :=
      integral_map (hm hζ).aemeasurable measurable_id.aestronglyMeasurable
    rw [← H ξ hξ, ← H ξ' hξ', he']
  · have H (ζ : NoiseSpace ⊤ → Ω → ℝ) (hζ : IsWhiteNoise ⊤ ζ P) :
        variance id (P.map (F ζ)) = variance (F ζ) P :=
      variance_map measurable_id.aemeasurable (hm hζ).aemeasurable
    unfold twoEndedGrowthSize
    change 1 + Real.sqrt (variance (F ξ) P) = 1 + Real.sqrt (variance (F ξ') P)
    rw [← H ξ hξ, ← H ξ' hξ', he']

private theorem parameters_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ ξ' : NoiseSpace ⊤ → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) (hξ' : IsWhiteNoise ⊤ ξ' P)
    (hγ : Tendsto (fun t => meanHeight η d v P ξ t / t) atTop (𝓝 (velocity η d v P ξ)))
    (hγ' : Tendsto (fun t => meanHeight η d v P ξ' t / t) atTop (𝓝 (velocity η d v P ξ'))) :
    velocity η d v P ξ = velocity η d v P ξ' ∧
      ∀ t : ℝ, 2 ≤ t → hatGrowthSize η d v P ξ t = hatGrowthSize η d v P ξ' t := by
  have he : (fun t => meanHeight η d v P ξ t / t) =ᶠ[atTop]
      (fun t => meanHeight η d v P ξ' t / t) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [(mean_and_size_eq hd hv hξ hξ' ht).1]
  have hγeq := tendsto_nhds_unique ((tendsto_congr' he).1 hγ) hγ'
  refine ⟨hγeq, fun t ht => ?_⟩
  obtain ⟨hmean, hsize⟩ := mean_and_size_eq hd hv hξ hξ' ht
  rw [hatGrowthSize, hatGrowthSize, hsize, deficit, deficit, hmean, hγeq]

private theorem mean_sum_error {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hF : Integrable F μ) (hG : Integrable G μ) {K : ℝ}
    (h : (∫ p, |F p - G p| ∂μ) ≤ K) :
    |(∫ p, F p ∂μ) - ∫ p, G p ∂μ| ≤ K := by
  rw [← integral_sub hF hG]
  exact (abs_integral_le_integral_abs (f := fun p => F p - G p)).trans h

private theorem height_telescope {a n s N : ℕ} (hn : 0 < n) (hs : s ≤ n) (hnN : N ≤ 16 * n)
    (hN : 0 < N) (F error : ℕ → ℝ) (γ A B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ k ∈ Finset.Ico a (a + n + s), |F k - γ * k| ≤ B)
    (he : ∀ k ∈ Finset.Ico a (a + n), |error k - (F (k + s) - F k)| ≤ A) :
    |runAverage a n error - γ * s| ≤ A + 32 * B * s / N := by
  let G (k : ℕ) := F k - γ * k
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsR : 0 ≤ (s : ℝ) := by positivity
  have H (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) :
      |error k - γ * s - (G (k + s) - G k)| ≤ A := by
    rw [show error k - γ * s - (G (k + s) - G k) = error k - (F (k + s) - F k) by
      dsimp only [G]
      push_cast
      ring]
    exact he k hk
  have hsum : |∑ k ∈ Finset.Ico a (a + n), (error k - γ * s) -
      ∑ k ∈ Finset.Ico a (a + n), (G (k + s) - G k)| ≤ n * A := by
    rw [← Finset.sum_sub_distrib, ← sum_run_const a n A]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum H)
  have htail (b : ℕ) (hb : b = a ∨ b = a + n) :
      |∑ k ∈ Finset.Ico b (b + s), G k| ≤ s * B := by
    rw [← sum_run_const b s B]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => hF k ?_)
    rw [Finset.mem_Ico] at hk ⊢
    rcases hb with rfl | rfl <;> omega
  have ht : |∑ k ∈ Finset.Ico a (a + n), (G (k + s) - G k)| ≤ 2 * B * s := by
    rw [sum_run_shift G a n s hs]
    exact (abs_sub _ _).trans ((add_le_add (htail (a + n) (Or.inr rfl))
      (htail a (Or.inl rfl))).trans_eq (by ring))
  have HH : |∑ k ∈ Finset.Ico a (a + n), (error k - γ * s)| ≤ n * A + 2 * B * s := by
    calc
      _ ≤ |(∑ k ∈ Finset.Ico a (a + n), (error k - γ * s)) -
          ∑ k ∈ Finset.Ico a (a + n), (G (k + s) - G k)| +
          |∑ k ∈ Finset.Ico a (a + n), (G (k + s) - G k)| := by
            simpa only [sub_add_cancel] using abs_add_le
              ((∑ k ∈ Finset.Ico a (a + n), (error k - γ * s)) -
                ∑ k ∈ Finset.Ico a (a + n), (G (k + s) - G k))
              (∑ k ∈ Finset.Ico a (a + n), (G (k + s) - G k))
      _ ≤ _ := add_le_add hsum ht
  have h_inv : (n : ℝ)⁻¹ ≤ 16 / N := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by exact_mod_cast hn) hNR]
    simpa only [one_mul] using (show (N : ℝ) ≤ 16 * n by exact_mod_cast hnN)
  have hrun : runAverage a n error - γ * s =
      (n : ℝ)⁻¹ * (∑ k ∈ Finset.Ico a (a + n), (error k - γ * s)) := by
    rw [runAverage, Finset.sum_sub_distrib, sum_run_const, mul_sub, ← mul_assoc, inv_mul_cancel₀ hnR, one_mul]
  rw [hrun, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  calc
    _ ≤ (n : ℝ)⁻¹ * (n * A + 2 * B * s) := mul_le_mul_of_nonneg_left HH (by positivity)
    _ = A + (n : ℝ)⁻¹ * (2 * B * s) := by
      rw [mul_add, ← mul_assoc ((n : ℝ)⁻¹), inv_mul_cancel₀ hnR, one_mul]
    _ ≤ A + (16 / N) * (2 * B * s) := add_le_add_right
      (mul_le_mul_of_nonneg_right h_inv (by positivity)) _
    _ = _ := by ring

public theorem sampledInterval_partI_of (h1 : Deficit.Stmt) (h2 : VertexBound.Stmt)
    (h3 : BoxUpper.Stmt) (h4 : CutsJoins.partBounds.Stmt) (h5 : RoughBounds.Stmt)
    (h6 : SampledPathTails.Stmt) : SampledInterval.partI.Stmt := by
  intro η Cw hCw
  obtain ⟨K, hK, hcut⟩ := cutDefect_of h2 h4 h5 h6 η Cw hCw
  obtain ⟨L, hL, hbox⟩ := mean_freeHeight_le_of_box h3 η Cw hCw
  obtain ⟨_, _, hDef⟩ := h1 η Cw hCw
  let Q := L + K + 2 + Real.log (2 * Real.pi)
  have hlogπ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨3 * K + 32 * Q, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n hrun s hs₄ hs
  obtain ⟨hn, hsn, hcuts⟩ := cut_run_bounds hrun hs
  have hN := hrun.1
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN₀ : (0 : ℝ) < N := by linarith
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by
      have hh : (64 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [Real.exp_one_lt_three])
  let μ := heightSampledLaw η d v P ξ N
  have hfst : μ.map Prod.fst = P := heightSampledLaw_map_fst hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hNR
  have hp : IsProbabilityMeasure μ := ⟨by
    have H := congrArg (fun ν : Measure Ω => ν univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      measure_univ] using H⟩
  let γ := velocity η d v P ξ
  let B := hatGrowthSizeMax η d v P ξ N + Real.log N
  have hmax (r : ℕ) (hr : 4 ≤ r) (hRN : r ≤ N) :
      hatGrowthSize η d v P ξ r ≤ hatGrowthSizeMax η d v P ξ N :=
    hatGrowthSize_le_max hr hRN
  have hA_N : 1 ≤ hatGrowthSizeMax η d v P ξ N := by
    apply le_trans _ (hmax N (by omega) le_rfl)
    exact (show 1 ≤ twoEndedGrowthSize η d v P ξ N by
      unfold twoEndedGrowthSize
      linarith only [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 N 0 0) P)]).trans (le_max_left _ _)
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have hlogB : Real.log N ≤ B := by dsimp only [B]; linarith
  have hdefB : deficit η d v P ξ N ≤ hatGrowthSizeMax η d v P ξ N - 1 :=
    (le_sub_iff_add_le.2 (by rw [add_comm]; exact (le_max_right _ _).trans (hmax N (by omega) le_rfl)))
  have hb (r : ℕ) (hr : 4 ≤ r) (hRN : r ≤ N) :
      hatGrowthSize η d v P ξ r + Real.log r ≤ B :=
    add_le_add (hmax r hr hRN) (Real.log_le_log (by positivity) (by exact_mod_cast hRN))
  have hcut := hcut Ω P ξ hξ d v hw N hN
  have hends : ∀ᵐ p ∂μ, p.2 0 = 0 ∧ p.2 N = 0 := by
    let r : Fin 2 → ℝ := ![0, N]
    have hr : StrictMono r := Fin.strictMono_iff_lt_succ.2 fun j => by
      have he : j = 0 := Fin.fin_one_eq_zero j
      subst j
      exact hN₀
    have H := sampled_cut_positions (η := η) hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise
      (m := 0) r rfl rfl hr hNR
    filter_upwards [H] with p hp
    exact ⟨(hp 0).symm, (hp (Fin.last 1)).symm⟩
  let F (p : Ω × Path) := freeHeight η d v ξ 0 N 0 0 p.1
  let pre (r : ℕ) (p : Ω × Path) := freeHeight η d v ξ 0 r 0 (p.2 r) p.1
  let post (r : ℕ) (p : Ω × Path) := freeHeight η d v ξ r N (p.2 r) 0 p.1
  let mid (k : ℕ) (p : Ω × Path) :=
    freeHeight η d v ξ k ((k + s : ℕ) : ℝ) (p.2 k) (p.2 ((k + s : ℕ) : ℝ)) p.1
  let φ (r : ℕ) := ∫ p, pre r p ∂μ
  let ψ (r : ℕ) := ∫ p, post r p ∂μ
  let χ (k : ℕ) := ∫ p, mid k p ∂μ
  let M := ∫ p, F p ∂μ
  have hCF := Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 N (by linarith)
  have hF : Integrable F μ := by
    have h := (Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
      hξ.toIsWhiteNoise 0 N (by linarith) 0 0 1 ENNReal.one_ne_top).integrable le_rfl
    have hh : Integrable (freeHeight η d v ξ 0 N 0 0) (μ.map Prod.fst) := by
      rw [hfst]
      exact h.add (integrable_const _)
    exact hh.comp_measurable measurable_fst
  have hM : M = γ * N - deficit η d v P ξ N + Real.log (heatKernel N 0) := by
    have hm : Measurable (freeHeight η d v ξ 0 N 0 0) := (hCF.2.1 _ _).add_const _
    change (∫ p : Ω × Path, freeHeight η d v ξ 0 N 0 0 p.1 ∂μ) = _
    rw [← integral_map (μ := μ) measurable_fst.aemeasurable hm.aestronglyMeasurable, hfst]
    unfold freeHeight
    rw [integral_add
      ((Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
        hξ.toIsWhiteNoise 0 N (by linarith) 0 0 1 ENNReal.one_ne_top).integrable le_rfl)
      (integrable_const _), integral_const]
    simp only [sub_zero, probReal_univ, one_smul, deficit, γ, meanHeight, sub_sub_cancel]
  have hsingle (r : ℕ) (hr₁ : 4 ≤ r) (hr₂ : r + 4 ≤ N) :
      Integrable (pre r) μ ∧ Integrable (post r) μ ∧ |M - (φ r + ψ r)| ≤ K * Real.log N := by
    let times : Fin 3 → ℝ := ![0, r, N]
    have hgap (j : Fin 2) : times j.castSucc + 2 ≤ times j.succ := by
      have hl : (4 : ℝ) ≤ r := by exact_mod_cast hr₁
      have hu : (r : ℝ) + 4 ≤ N := by exact_mod_cast hr₂
      fin_cases j
      · change (0 : ℝ) + 2 ≤ r
        linarith only [hl]
      · change (r : ℝ) + 2 ≤ N
        linarith only [hu]
    obtain ⟨hi, _, hh⟩ := hcut 1 times rfl rfl hgap
    have hl : Integrable (pre r) μ := (hi 0).congr (hends.mono fun p hp => by
      change freeHeight η d v ξ 0 r (p.2 0) (p.2 r) p.1 = pre r p
      rw [hp.1])
    have hu : Integrable (post r) μ := (hi 1).congr (hends.mono fun p hp => by
      change freeHeight η d v ξ r N (p.2 r) (p.2 N) p.1 = post r p
      rw [hp.2])
    have H : (∫ p, |F p - (pre r p + post r p)| ∂μ) ≤ K * Real.log N := by
      rw [← integral_congr_ae (hends.mono (fun p hp => show
        |freeHeight η d v ξ 0 N 0 0 p.1 - (∑ j : Fin 2, freeHeight η d v ξ
          (times j.castSucc) (times j.succ) (p.2 (times j.castSucc)) (p.2 (times j.succ)) p.1)| =
          |F p - (pre r p + post r p)| from by
          rw [Fin.sum_univ_two]
          change |F p - (freeHeight η d v ξ 0 r (p.2 0) (p.2 r) p.1 +
            freeHeight η d v ξ r N (p.2 r) (p.2 N) p.1)| = _
          rw [hp.1, hp.2]))]
      simpa only [Nat.cast_one, mul_one] using hh
    have H' := mean_sum_error hF (show Integrable (fun p => pre r p + post r p) μ from hl.add hu) H
    rw [integral_add hl hu] at H'
    exact ⟨hl, hu, H'⟩
  have hprefix (r : ℕ) (hr₁ : 4 ≤ r) (hr₂ : r + 4 ≤ N) : |φ r - γ * r| ≤ Q * B := by
    obtain ⟨hi, hi', he⟩ := hsingle r hr₁ hr₂
    have hrN : r ≤ N := by omega
    have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr₁
    have hNr : (4 : ℝ) ≤ (N : ℝ) - r := by exact_mod_cast (show (4 : ℤ) ≤ (N : ℤ) - r by omega)
    have hX : Measurable (fun p : Ω × Path => p.2 r) :=
      (ContinuousMap.measurable_eval _).comp measurable_snd
    have hpre : φ r ≤ γ * r + L * B :=
      hbox Ω P ξ hξ d v hw r B hrR hB (hb r hr₁ hrN) μ hfst false _ hX hi
    obtain ⟨ξ', hξ', hshift⟩ := height_time_shift (η := η) hw.d_pos hw.v_pos.le hξ
      (show (r : ℝ) < N by linarith)
    obtain ⟨hγ, hhat⟩ := parameters_eq hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hξ'.toIsWhiteNoise
      (hDef Ω P ξ hξ d v hw).2.1 (hDef Ω P ξ' hξ' d v hw).2.1
    have hcast : ((N - r : ℕ) : ℝ) = N - r := Nat.cast_sub hrN
    have hb' : hatGrowthSize η d v P ξ' ((N : ℝ) - r) + Real.log ((N : ℝ) - r) ≤ B := by
      rw [← hhat _ (by linarith), ← hcast]
      exact hb (N - r) (by omega) (by omega)
    have hp' : (fun p : Ω × Path => freeHeight η d v ξ' 0 ((N : ℝ) - r) (p.2 r) 0 p.1) = post r := by
      funext p
      dsimp only [post, freeHeight]
      rw [hshift, sub_zero]
    have hpost : ψ r ≤ γ * ((N : ℝ) - r) + L * B := by
      have hi'' : Integrable (fun p : Ω × Path =>
          freeHeight η d v ξ' 0 ((N : ℝ) - r) (p.2 r) 0 p.1) μ := hp'.symm ▸ hi'
      have hh := hbox Ω P ξ' hξ' d v hw ((N : ℝ) - r) B hNr hB hb' μ hfst true _ hX hi''
      change (∫ p, freeHeight η d v ξ' 0 ((N : ℝ) - r) (p.2 r) 0 p.1 ∂μ) ≤ _ at hh
      rw [hp', ← hγ] at hh
      exact hh
    have hM' : γ * N - (2 + Real.log (2 * Real.pi)) * B ≤ M := by
      rw [hM, KPZ.log_heatKernel hN₀, Real.log_mul (by positivity) hN₀.ne']
      simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero]
      have h := mul_le_mul_of_nonneg_left hB hlogπ
      dsimp only [B]
      unfold B at h
      nlinarith only [h, hdefB, hlog, hA_N]
    have hK' := mul_le_mul_of_nonneg_left hlogB hK.le
    have hQ' : Q * B = L * B + K * B + (2 + Real.log (2 * Real.pi)) * B := by
      dsimp only [Q]
      ring
    rw [hQ']
    apply abs_le.2
    constructor
    · nlinarith only [(abs_le.1 he).2, hpost, hM', hK']
    · nlinarith only [hpre, mul_nonneg hK.le (show 0 ≤ B by linarith),
        mul_nonneg (show 0 ≤ 2 + Real.log (2 * Real.pi) by linarith) (show 0 ≤ B by linarith)]
  have hdouble (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) :
      Integrable (mid k) μ ∧ |M - (φ k + χ k + ψ (k + s))| ≤ 2 * K * Real.log N := by
    obtain ⟨hk₄, hkN⟩ := hcuts k hk
    let times : Fin 4 → ℝ := ![0, k, (k + s : ℕ), N]
    have hgap (j : Fin 3) : times j.castSucc + 2 ≤ times j.succ := by
      have h₁ : (4 : ℝ) ≤ k := by exact_mod_cast hk₄
      have h₂ : (k : ℝ) + s + 4 ≤ N := by exact_mod_cast hkN
      have h₃ : (4 : ℝ) ≤ s := by exact_mod_cast hs₄
      fin_cases j <;> norm_num [times] <;> linarith
    obtain ⟨hi, _, hh⟩ := hcut 2 times rfl rfl hgap
    have hm : Integrable (mid k) μ := hi 1
    have hl := (hsingle k hk₄ (by omega)).1
    have hu := (hsingle (k + s) (by omega) hkN).2.1
    have H : (∫ p, |F p - (pre k p + mid k p + post (k + s) p)| ∂μ) ≤
        2 * K * Real.log N := by
      rw [← integral_congr_ae (hends.mono (fun p hp => show
        |freeHeight η d v ξ 0 N 0 0 p.1 - (∑ j : Fin 3, freeHeight η d v ξ
          (times j.castSucc) (times j.succ) (p.2 (times j.castSucc)) (p.2 (times j.succ)) p.1)| =
          |F p - (pre k p + mid k p + post (k + s) p)| from by
          rw [Fin.sum_univ_three]
          change |F p - (freeHeight η d v ξ 0 k (p.2 0) (p.2 k) p.1 + mid k p +
            freeHeight η d v ξ ((k + s : ℕ) : ℝ) N (p.2 ((k + s : ℕ) : ℝ)) (p.2 N) p.1)| = _
          rw [hp.1, hp.2]))]
      convert hh using 1
      push_cast
      ring
    have H' := mean_sum_error hF (show Integrable (fun p => pre k p + mid k p + post (k + s) p) μ
      from (hl.add hm).add hu) H
    rw [integral_add (show Integrable (fun p => pre k p + mid k p) μ from hl.add hm) hu,
      integral_add hl hm] at H'
    exact ⟨hm, H'⟩
  refine ⟨fun k hk => (hdouble k hk).1, ?_⟩
  have hχ (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) :
      |χ k - (φ (k + s) - φ k)| ≤ 3 * K * Real.log N := by
    have h₁ := (hsingle (k + s) (by have := (hcuts k hk).1; omega) (hcuts k hk).2).2.2
    have h₂ := (hdouble k hk).2
    apply abs_le.2
    constructor <;> linarith only [(abs_le.1 h₁).1, (abs_le.1 h₁).2, (abs_le.1 h₂).1, (abs_le.1 h₂).2]
  have hφ (k : ℕ) (hk : k ∈ Finset.Ico a (a + n + s)) : |φ k - γ * k| ≤ Q * B := by
    have hh : a + n - 1 ∈ Finset.Ico a (a + n) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have hl := (hcuts a (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)).1
    have ht := (hcuts _ hh).2
    rw [Finset.mem_Ico] at hk
    exact hprefix k (by omega) (by omega)
  have H := height_telescope hn hsn hrun.2.1 (by omega : 0 < N) φ χ γ
    (3 * K * Real.log N) (Q * B) (mul_nonneg hQ.le (by linarith)) hφ hχ
  change _ ≤ (3 * K + 32 * Q) * (Real.log N + B * s / N)
  refine H.trans ?_
  have h₁ : 0 ≤ 32 * Q * Real.log N := by positivity
  have h₂ : 0 ≤ 3 * K * (B * s / N) := by positivity
  calc
    _ ≤ 3 * K * Real.log N + 32 * (Q * B) * s / N +
        (32 * Q * Real.log N + 3 * K * (B * s / N)) :=
      le_add_of_nonneg_right (add_nonneg h₁ h₂)
    _ = _ := by ring

end KPZ
