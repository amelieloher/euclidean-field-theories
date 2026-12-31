module

public import KPZ.Statements.Sec09a.Lower
public import KPZ.Statements.Sec09b.Partition
import KPZ.Proofs.Sec09b.Tilt.Tails
import KPZ.Proofs.Sec09b.Tilt.Normalizer
import KPZ.Proofs.Sec09b.Tilt.Prior
import KPZ.Proofs.Sec09b.Tilt.Jensen
import KPZ.Proofs.Sec09b.Tilt.HeightMoment
import KPZ.Proofs.Sec09b.Tilt.TailMoment
import KPZ.Proofs.Sec09b.Tilt.Transfer
import KPZ.Proofs.Sec09b.OneInterval
import KPZ.Proofs.Sec09b.OneInterval.Weights
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Moments of the tilt

Jensen's inequality gives estimates for the two parts of the tilt from the
independent prior and the restored posterior, as in the proof of Lemma 9.20.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v : ℝ}

private theorem moment_sides (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s γ : ℝ} (hs : 4 ≤ s) {n j : ℕ} (hj : j < n)
    {p : ℝ} (hp : 1 ≤ p) {L : ℝ≥0∞}
    (hL : ∀ x y, (∫⁻ ω, ENNReal.ofReal
      (max (-(twoEndedHeight η d v ξ (j * s) ((j + 1) * s) x y ω - γ * s)) 0 ^ p) ∂P) ≤ L) :
    let t : ℝ := n * s
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    let V := intervalTilt η d v ξ γ t a b
    let μ := sampledLaw η d v P ξ (endsRemovedSet t a b) 0 t fixedEnds
    (∫⁻ ω, ENNReal.ofReal (max (-V ω) 0 ^ p) ∂P) ≤ L ∧
    (∫⁻ ω, ENNReal.ofReal (max (V ω) 0 ^ p) ∂P) ≤
      ∫⁻ q, ENNReal.ofReal (max (twoEndedHeight η d v ξ a b (q.2 a) (q.2 b) q.1 - γ * s)
        0 ^ p) ∂μ := by
  intro t a b V μ
  have hab : a + 2 ≤ b := by dsimp [a, b]; linarith
  have hs' : b - a = s := by dsimp [a, b]; ring
  let F (z : Plane × Plane) (ω : Ω) := twoEndedHeight η d v ξ a b z.1 z.2 ω - γ * s
  let W (z : Plane × Plane) (ω : Ω) := twoEndedMass η d v ξ a b z.1 z.2 ω
  let prior := intervalPrior η d v ξ t a b
  let Z := restoredNormalizer η d v ξ t a b
  let K := ENNReal.ofReal (Real.exp (-(γ * s)))
  have hK₀ : K ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hKf : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hFm : Measurable (fun q : (Plane × Plane) × Ω => F q.1 q.2) :=
    (measurable_intervalHeight hd hv hξ.toIsWhiteNoise hab).sub_const _
  have hF (ω : Ω) : Measurable (fun z => F z ω) :=
    hFm.comp (f := fun z : Plane × Plane => (z, ω)) measurable_prodMk_right
  have hexp := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ
    hξ.toIsWhiteNoise a b hab).1
  obtain ⟨hprob, hprior⟩ := (intervalDecomposition η d v hd hv Ω P ξ hξ s hs n j hj).1
  have hZ := restored_log_mass (η := η) hξ hd hv hs (γ := γ) hj
  have hpoint : ∀ᵐ ω ∂P,
      ENNReal.ofReal (max (-V ω) 0 ^ p) ≤
        (∫⁻ z, ENNReal.ofReal (max (-F z ω) 0 ^ p) ∂prior ω) ∧
      ENNReal.ofReal (max (V ω) 0 ^ p) ≤
        (∫⁻ z, W z ω * ENNReal.ofReal (max (F z ω) 0 ^ p) ∂prior ω) / Z ω := by
    filter_upwards [hprob, hZ, hexp] with ω hpω hz he
    have : IsProbabilityMeasure (prior ω) := hpω
    have hZ₀ : Z ω ≠ 0 := hz.1
    have hZf : Z ω ≠ ⊤ := hz.2.1
    have hW (z : Plane × Plane) : ENNReal.ofReal (Real.exp (F z ω)) = K * W z ω := by
      dsimp only [F, K, W]
      rw [he, sub_eq_neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hLog : Real.log (K * Z ω).toReal = V ω := by
      rw [ENNReal.toReal_mul, Real.log_mul
        (ENNReal.toReal_pos hK₀ hKf).ne' (ENNReal.toReal_pos hZ₀ hZf).ne']
      change Real.log (ENNReal.ofReal (Real.exp (-(γ * s)))).toReal
        + Real.log (Z ω).toReal = Real.log (Z ω).toReal - γ * (b - a)
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, hs']
      ring
    have hNorm : (∫⁻ z, ENNReal.ofReal (Real.exp (F z ω)) ∂prior ω) = K * Z ω := by
      simp_rw [hW]
      rw [lintegral_const_mul' _ _ hKf]
    have hNorm₀ : K * Z ω ≠ 0 := mul_ne_zero hK₀ hZ₀
    have hNormf : K * Z ω ≠ ⊤ := ENNReal.mul_ne_top hKf hZf
    have hneg := log_integral_neg_moment (hF ω) hp hNorm hNorm₀ hNormf
    have hpos := log_integral_pos_moment (hF ω) hp hNorm hNorm₀ hNormf
    rw [hLog] at hneg hpos
    simp_rw [hW, mul_assoc] at hpos
    rw [lintegral_const_mul' _ _ hKf, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hK₀) (Or.inl hKf)] at hpos
    rw [mul_comm K⁻¹, mul_assoc, ENNReal.inv_mul_cancel_left hK₀ hKf,
      ← ENNReal.div_eq_inv_mul] at hpos
    exact ⟨hneg, hpos⟩
  have hφ : Measurable (fun u : ℝ => ENNReal.ofReal (max (-(u - γ * s)) 0 ^ p)) :=
    ENNReal.measurable_ofReal.comp (((measurable_id.sub_const _).neg.max measurable_const).pow_const _)
  have hG : Measurable (fun q : (Plane × Plane) × Ω =>
      ENNReal.ofReal (max (F q.1 q.2) 0 ^ p)) :=
    ENNReal.measurable_ofReal.comp ((hFm.max measurable_const).pow_const _)
  constructor
  · exact (lintegral_mono_ae (hpoint.mono fun _ h => h.1)).trans
      (lintegral_prior_height_le hξ hd hv hab hprob hprior hφ hL)
  · rw [posterior_endpoints_lintegral hξ hd hv hs hj hG]
    exact lintegral_mono_ae (hpoint.mono fun _ h => h.2)

private theorem abs_pow_parts (x : ℝ) {p : ℝ} (hp : 0 < p) :
    |x| ^ p = max x 0 ^ p + max (-x) 0 ^ p := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.2 hx),
      Real.zero_rpow hp.ne', add_zero]
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.2 hx),
      Real.zero_rpow hp.ne', zero_add]

public theorem interval_moments (h₁ : PartitionDisplacement.Stmt) (h₂ : MeanAndHighValues.Stmt)
    (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ B : ℝ → ℝ, (∀ p, 0 ≤ B p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow C₀ d v →
    ∀ s : ℝ, 4 ≤ s → ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 1 ≤ p →
      let A := twoEndedGrowthSize η d v P ξ s
      let V (j : ℕ) := intervalTilt η d v ξ (velocity η d v P ξ) (n * s) (j * s) ((j + 1) * s)
      (∀ j < n, MemLp (V j) (ENNReal.ofReal p) P) ∧
      ∑ j ∈ Finset.range n, ∫ ω, |V j ω| ^ p ∂P ≤ n * (B p * A ^ p) := by
  obtain ⟨C, c, hC, hc, htail⟩ := interval_tails h₁ η C₀ hC₀
  obtain ⟨Bpos, hBpos, hupper⟩ := exp_tail_moment C c hC.le hc
  obtain ⟨Bneg, hBneg, hlower⟩ := negative_height_moment h₂ η C₀ hC₀
  refine ⟨fun p => Bpos p + Bneg p, fun p => add_nonneg (hBpos p) (hBneg p), ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs n hn p hp A V
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hA : 0 < A := zero_lt_one.trans_le (one_le_twoEndedGrowthSize ..)
  let t : ℝ := n * s
  let γ := velocity η d v P ξ
  let μ (j : ℕ) := sampledLaw η d v P ξ (endsRemovedSet t (j * s) ((j + 1) * s)) 0 t fixedEnds
  let H (j : ℕ) (q : Ω × Path) :=
    twoEndedHeight η d v ξ (j * s) ((j + 1) * s) (q.2 (j * s)) (q.2 ((j + 1) * s)) q.1
  let X (j : ℕ) (q : Ω × Path) := max (H j q - γ * s) 0 / A
  have hμ (j : ℕ) (_ : j < n) : IsFiniteMeasure (μ j) := by
    have ht : 0 < t := mul_pos (Nat.cast_pos.2 (by omega)) (by linarith)
    have : IsProbabilityMeasure (μ j) := fixed_sampled_prob hξ hw.d_pos hw.v_pos.le ht
      (OneIntervalProof.measurableEndsRemoved _ _ _)
    infer_instance
  have hX (j : ℕ) (_ : j < n) : Measurable (X j) := by
    have hab : (j : ℝ) * s + 2 ≤ (j + 1) * s := by linarith
    have hm := measurable_intervalHeight (η := η) hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hab
    have he (r : ℝ) : Measurable (fun q : Ω × Path => q.2 r) :=
      (ContinuousMap.measurable_eval r).comp measurable_snd
    exact ((((hm.comp (((he _).prodMk (he _)).prodMk measurable_fst)).sub_const _).max
      measurable_const).div_const _)
  have hXt (z : ℝ) (hz : 0 < z) :
      ∑ j ∈ Finset.range n, μ j {q | z < X j q} ≤
        ENNReal.ofReal (n * (C * Real.exp (-(c * z)))) := by
    have he (j : ℕ) : {q | z < X j q} = {q | γ * s + z * A < H j q} := by
      ext q
      change z < max (H j q - γ * s) 0 / A ↔ γ * s + z * A < H j q
      rw [lt_div_iff₀ hA, lt_max_iff, or_iff_left (not_lt_of_ge (mul_nonneg hz.le hA.le))]
      exact ⟨fun hh => by linarith, fun hh => by linarith⟩
    simp only [he]
    exact (htail Ω P ξ hξ d v hw s hs n hn z hz.le).1
  have hXp := hupper (Ω × Path) n μ hμ X hX (fun j _ q => div_nonneg (le_max_right _ _) hA.le)
    hXt p hp
  have hsample : (∑ j ∈ Finset.range n,
      ∫⁻ q, ENNReal.ofReal (max (H j q - γ * s) 0 ^ p) ∂μ j) ≤
        ENNReal.ofReal (n * (Bpos p * A ^ p)) := by
    have he (j : ℕ) (q : Ω × Path) : ENNReal.ofReal (max (H j q - γ * s) 0 ^ p) =
        ENNReal.ofReal (X j q ^ p) * ENNReal.ofReal (A ^ p) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (le_max_right _ _) hA.le) _),
        ← Real.mul_rpow (div_nonneg (le_max_right _ _) hA.le) hA.le]
      rw [div_mul_cancel₀ _ hA.ne']
    simp_rw [he, mul_comm _ (ENNReal.ofReal (A ^ p)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← Finset.mul_sum, show (n : ℝ) * (Bpos p * A ^ p) = A ^ p * (n * Bpos p) by ring,
      ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    exact mul_le_mul_right hXp _
  have hsides (j : ℕ) (hj : j < n) := by
    have hab : (j : ℝ) * s + 2 ≤ (j + 1) * s := by linarith
    have hdur : ((j : ℝ) + 1) * s - (j : ℝ) * s = s := by ring
    have hneg (x y : Plane) := hlower Ω P ξ hξ d v hw _ _ hab x y p hp
    simp only [hdur] at hneg
    exact moment_sides (γ := γ) hξ hw.d_pos hw.v_pos.le hs hj hp
      (L := ENNReal.ofReal (Bneg p * A ^ p)) hneg
  let Vp (j : ℕ) (ω : Ω) := ENNReal.ofReal (max (V j ω) 0 ^ p)
  let Vm (j : ℕ) (ω : Ω) := ENNReal.ofReal (max (-V j ω) 0 ^ p)
  let M (j : ℕ) := ∫⁻ ω, ENNReal.ofReal (|V j ω| ^ p) ∂P
  have hV (j : ℕ) (hj : j < n) : AEMeasurable (V j) P :=
    intervalTilt_aemeasurable hξ hw.d_pos hw.v_pos.le hs hj
  have hM (j : ℕ) (hj : j < n) : M j = (∫⁻ ω, Vp j ω ∂P) + (∫⁻ ω, Vm j ω ∂P) := by
    have hvp : AEMeasurable (Vp j) P := ENNReal.measurable_ofReal.comp_aemeasurable
      (((hV j hj).max aemeasurable_const).pow_const _)
    unfold M
    simp_rw [abs_pow_parts _ hp₀, ENNReal.ofReal_add (Real.rpow_nonneg (le_max_right _ _) _)
      (Real.rpow_nonneg (le_max_right _ _) _)]
    exact lintegral_add_left' hvp _
  have htotal : ∑ j ∈ Finset.range n, M j ≤ ENNReal.ofReal (n * ((Bpos p + Bneg p) * A ^ p)) := by
    rw [Finset.sum_congr rfl (fun j hj => hM j (Finset.mem_range.mp hj)), Finset.sum_add_distrib]
    have hpos : (∑ j ∈ Finset.range n, ∫⁻ ω, Vp j ω ∂P) ≤ _ :=
      (Finset.sum_le_sum (fun j hj => (hsides j (Finset.mem_range.mp hj)).2)).trans hsample
    have hneg : (∑ j ∈ Finset.range n, ∫⁻ ω, Vm j ω ∂P) ≤ ENNReal.ofReal (n * (Bneg p * A ^ p)) := by
      calc
        _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (Bneg p * A ^ p) :=
          Finset.sum_le_sum fun j hj => (hsides j (Finset.mem_range.mp hj)).1
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    rw [add_mul, mul_add, ENNReal.ofReal_add
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hBpos p) (Real.rpow_nonneg hA.le _)))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hBneg p) (Real.rpow_nonneg hA.le _)))]
    exact add_le_add hpos hneg
  have hMfin (j : ℕ) (hj : j < n) : M j < ⊤ :=
    ((Finset.single_le_sum (f := M) (fun _ _ => zero_le) (Finset.mem_range.mpr hj)).trans
      htotal).trans_lt ENNReal.ofReal_lt_top
  constructor
  · intro j hj
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp₀).ne'
      ENNReal.ofReal_ne_top (hV j hj).aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le]
    simp_rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hMfin j hj).ne
  · have hi (j : ℕ) (hj : j < n) : Integrable (fun ω => |V j ω| ^ p) P :=
      ⟨((continuous_abs.measurable.comp_aemeasurable (hV j hj)).pow_const _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ =>
          Real.rpow_nonneg (abs_nonneg _) _)).mpr (hMfin j hj)⟩
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (add_nonneg (hBpos p) (hBneg p)) (Real.rpow_nonneg hA.le _)))).mp
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine (Finset.sum_congr rfl fun j hj => ofReal_integral_eq_lintegral_ofReal
        (hi j (Finset.mem_range.mp hj)) (Eventually.of_forall fun _ =>
          Real.rpow_nonneg (abs_nonneg _) _)).le.trans htotal
    · exact fun _ _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

end KPZ.TiltProof
