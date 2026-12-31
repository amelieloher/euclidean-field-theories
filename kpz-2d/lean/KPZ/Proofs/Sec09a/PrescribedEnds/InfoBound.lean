module

public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.TailsHeight.ExpMoment
import KPZ.Proofs.Foundations.TwoEnded

/-!
# Logarithmic cost of the crossing information

The tail of the sampled chord in Lemma 8.3, with the rough
height bound, gives a polynomial bound on the displacement in
the proof of Lemma 9.6. The bound from the sampled-interval lemma then costs
at most a constant times `log N`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

public theorem growth_one_le (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) :
    1 ≤ twoEndedGrowthSize η d v P ξ t := by
  unfold twoEndedGrowthSize
  linarith only [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 t 0 0) P)]

private theorem displacement_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure (Ω × Path)}
    {A T C c : ℝ} (hA : 0 < A) (hT : 0 < T)
    (htail : ∀ z : ℝ, 0 ≤ z →
      μ {p | ∃ r ∈ Icc 0 T, z * Real.sqrt (T * A) < ‖p.2 r‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * z ^ 2))))
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    ∀ z : ℝ, 0 ≤ z →
      μ {p | z < ‖p.2 b - p.2 a‖ ^ 2 / (4 * T * A)} ≤
        ENNReal.ofReal (C * Real.exp (-c * z)) := by
  intro z hz
  have hh := htail (Real.sqrt z) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hz] at hh
  rw [neg_mul]
  refine (measure_mono ?_).trans hh
  intro p hp
  change ∃ r ∈ Icc 0 T, Real.sqrt z * Real.sqrt (T * A) < ‖p.2 r‖
  by_contra! h
  have ha' := h a ha
  have hb' := h b hb
  have hnorm := (norm_sub_le (p.2 b) (p.2 a)).trans (add_le_add hb' ha')
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hz' : z * (4 * T * A) < ‖p.2 b - p.2 a‖ ^ 2 :=
    (lt_div_iff₀ (by positivity)).1 hp
  have he : (Real.sqrt z * Real.sqrt (T * A) + Real.sqrt z * Real.sqrt (T * A)) ^ 2 =
      z * (4 * T * A) := by
    rw [← two_mul, mul_pow, mul_pow, Real.sq_sqrt hz, Real.sq_sqrt (by positivity)]
    ring
  exact (not_lt_of_ge (he ▸ hsq)) hz'

private theorem mean_of_displacement_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ p, 0 ≤ X p)
    (hXi : Integrable X μ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (ht : ∀ z : ℝ, 0 ≤ z → μ {p | z < X p} ≤ ENNReal.ofReal (C * Real.exp (-c * z))) :
    ∫ p, X p ∂μ ≤ (1 + C) / (c / 2) := by
  have hh := TailsHeight.lintegral_exp_le_of_tail hX hX₀ hC (show 0 < c / 2 by positivity)
    (show c / 2 < c by linarith) ht
  have heq : C * (c / 2) / (c - c / 2) = C := by
    field_simp
    ring
  rw [heq] at hh
  have hi := hXi.const_mul (c / 2)
  have he : (∫⁻ p, ENNReal.ofReal (c / 2 * X p) ∂μ) ≤ ENNReal.ofReal (1 + C) :=
    (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (c / 2 * X p)])).trans hh
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p =>
    mul_nonneg (by positivity) (hX₀ p)), integral_const_mul] at he
  exact (le_div_iff₀ (by positivity)).2 (mul_comm (c / 2) _ ▸
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he)

private theorem rough_growth_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v T C K : ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hT : 2 ≤ T)
    (hC : 0 < C) (hK : 0 < K)
    (h₁ : eLpNorm (fun ω => twoEndedHeight η d v ξ 0 T 0 0 ω -
      meanHeight η d v P ξ T) 1 P ≤ ENNReal.ofReal (K * Real.sqrt T))
    (h₂ : twoEndedGrowthSize η d v P ξ T ≤
      C * (1 + ∫ ω, |twoEndedHeight η d v ξ 0 T 0 0 ω - meanHeight η d v P ξ T| ∂P)) :
    twoEndedGrowthSize η d v P ξ T ≤ C * (1 + K) * T := by
  let G (ω : Ω) := twoEndedHeight η d v ξ 0 T 0 0 ω - meanHeight η d v P ξ T
  have hTm : 0 + 2 ≤ T := by simpa only [zero_add] using hT
  have hg : Measurable G :=
    ((Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise 0 T hTm).2.1 0 0).sub_const _
  have hgi : Integrable G P :=
    ((Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      0 T hTm 0 0 1 (by simp)).integrable le_rfl).sub (integrable_const _)
  change eLpNorm G 1 P ≤ _ at h₁
  rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable] at h₁
  simp_rw [Real.enorm_eq_ofReal_abs] at h₁
  rw [← ofReal_integral_eq_lintegral_ofReal hgi.abs (ae_of_all _ fun _ => abs_nonneg _)] at h₁
  have hii := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le (Real.sqrt_nonneg _))).1 h₁
  have hs : Real.sqrt T ≤ T := (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩
  have hG : (∫ ω, |G ω| ∂P) ≤ K * T := hii.trans (mul_le_mul_of_nonneg_left hs hK.le)
  change _ ≤ C * (1 + ∫ ω, |G ω| ∂P) at h₂
  calc
    _ ≤ C * (1 + K * T) := h₂.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hG) hC.le)
    _ ≤ _ := by nlinarith only [mul_nonneg hC.le (show 0 ≤ T - 1 by linarith)]

public theorem info_le_log (h2 : SampledInterval.partII.Stmt) (h5 : ConcavityTails.partHeight.Stmt)
    (h6 : SampledPathTails.Stmt) (h7 : RoughBounds.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ N a n s i : ℕ, IsCutRun N a n → 4 ≤ s → 16 * s ≤ N →
      (s : ℝ) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * twoEndedGrowthSize η d v P ξ N) ≤ N →
    IsProbabilityMeasure (heightSampledLaw η d v P ξ N) →
    crossingInfoPast η d v P ξ N a n s i ≤ ENNReal.ofReal (K * Real.log N) := by
  obtain ⟨C₂, hC₂, hsample⟩ := h2 η Cw hCw
  obtain ⟨C₅, c₅, hC₅, _, hheight⟩ := h5
  obtain ⟨C₆, c₆, hC₆, hc₆, hpath⟩ := h6
  obtain ⟨_, K₇, _, hK₇, hrough⟩ := h7 η Cw hCw
  let L : ℝ := 4 * C₅ * (1 + K₇ 1) * ((1 + C₆) / (c₆ / 2))
  have hK₇pos := hK₇ 1
  have hL : 0 < L := by dsimp [L]; positivity
  let K := 2 + (C₂ + Real.log (1 + L)) / Real.log 64
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hlogL : 0 ≤ Real.log (1 + L) := Real.log_nonneg (by linarith)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n s i hRun hs hsN hmesh hμ
  let T : ℝ := N
  let A := twoEndedGrowthSize η d v P ξ T
  let μ := heightSampledLaw η d v P ξ T
  let _ : IsProbabilityMeasure μ := hμ
  have hN : 64 ≤ N := hRun.1
  have hT : 2 ≤ T := by dsimp [T]; exact_mod_cast (show 2 ≤ N by omega)
  have hA : 0 < A := zero_lt_one.trans_le (growth_one_le η d v P ξ T)
  have hT' : 0 + 2 ≤ T := by simpa only [zero_add] using hT
  have hsizes := (hheight η d v ⊤ hw.d_pos hw.v_pos le_top Ω P ξ hξ 0 T hT' 0 0).2.2.1
  have hrough' := (hrough d v hw.toWindow ⊤ le_top le_top Ω P ξ hξ 0 T hT' 0 0).2.2 1 le_rfl
  change _ ≤ ENNReal.ofReal (K₇ 1 * Real.sqrt (T - 0)) at hrough'
  simp only [sub_zero, ENNReal.ofReal_one] at hrough' hsizes
  have hA' : A ≤ C₅ * (1 + K₇ 1) * T :=
    rough_growth_le hξ hw.d_pos hw.v_pos.le hT hC₅ (hK₇ 1) hrough' hsizes
  have hpath' := (hpath η d v ⊤ hw.d_pos hw.v_pos le_top Ω P ξ hξ 0 T hT' 0 0).2
  simp only [sub_zero, smul_zero, zero_add, neg_mul] at hpath'
  change ∀ z : ℝ, 0 ≤ z →
    μ {p | ∃ r ∈ Icc 0 T, z * Real.sqrt (T * A) < ‖p.2 r‖} ≤
      ENNReal.ofReal (C₆ * Real.exp (-(c₆ * z ^ 2))) at hpath'
  obtain ⟨hint, hI, _⟩ := hsample Ω P ξ hξ d v hw N a n hRun s hs hsN i hmesh
  have hM (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) :
      (∫ p : Ω × Path, ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2 ∂μ) ≤ L * T ^ 2 := by
    let D (p : Ω × Path) := ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2
    let Z (p : Ω × Path) := D p / (4 * T * A)
    have hks : k + s ≤ N := by
      have hh := (Finset.mem_Ico.1 hk).2
      have hrun := hRun.2.2.2
      omega
    have hz : Measurable Z := by
      have he (r : ℝ) : Measurable (fun p : Ω × Path => p.2 r) :=
        (continuous_eval_const r).measurable.comp measurable_snd
      exact (((he _).sub (he _)).norm.pow_const 2).div_const _
    have hiZ : Integrable Z μ := (hint k hk).div_const _
    have ht := displacement_tail hA (by linarith : 0 < T) hpath'
      (a := k) (b := ((k + s : ℕ) : ℝ))
      ⟨Nat.cast_nonneg _, (Nat.cast_le.2 ((Nat.le_add_right k s).trans hks))⟩
      ⟨Nat.cast_nonneg _, Nat.cast_le.2 hks⟩
    have hb := mean_of_displacement_bound hz (fun _ => by dsimp [Z, D]; positivity)
      hiZ hC₆.le hc₆ ht
    rw [show (∫ p, Z p ∂μ) = (∫ p, D p ∂μ) / (4 * T * A) from integral_div _ _] at hb
    have hm := (div_le_iff₀ (show 0 < 4 * T * A by positivity)).1 hb
    have hmul := mul_le_mul_of_nonneg_left hA'
      (show 0 ≤ (1 + C₆) / (c₆ / 2) * (4 * T) by positivity)
    dsimp only [L]
    nlinarith only [hm, hmul]
  let M := meanSquaredDisplacement η d v P ξ T a n s
  have hM₀ : 0 ≤ M := by
    unfold M meanSquaredDisplacement runAverage
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hM' : M ≤ L * T ^ 2 := by
    have hn : n ≠ 0 := by have := hRun.2.1; omega
    have hsum := Finset.sum_le_sum hM
    simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at hsum
    unfold M meanSquaredDisplacement runAverage
    calc
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * T ^ 2)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]
  have hi : ((4 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hprod := (mul_le_mul_of_nonneg_right hi hM₀).trans (one_mul M ▸ hM')
  have hbase : 0 < 1 + ((4 : ℝ) ^ i)⁻¹ * M := by positivity
  have hlogT : Real.log 64 ≤ Real.log T :=
    Real.log_le_log (by norm_num) (by dsimp only [T]; exact_mod_cast hN)
  have hle : 1 + ((4 : ℝ) ^ i)⁻¹ * M ≤ (1 + L) * T ^ 2 := by
    nlinarith only [hprod, hT]
  have hlog := Real.log_le_log hbase hle
  rw [Real.log_mul (by positivity : 1 + L ≠ 0) (by positivity : T ^ 2 ≠ 0),
    Real.log_pow] at hlog
  have hlog' := mul_le_mul_of_nonneg_left hlogT
    (show 0 ≤ (C₂ + Real.log (1 + L)) / Real.log 64 by positivity)
  have he : (C₂ + Real.log (1 + L)) / Real.log 64 * Real.log 64 =
      C₂ + Real.log (1 + L) := div_mul_cancel₀ _ hlog64.ne'
  rw [he] at hlog'
  exact hI.trans (ENNReal.ofReal_le_ofReal (by dsimp only [K]; nlinarith only [hlog, hlog']))

end KPZ.PrescribedEnds
