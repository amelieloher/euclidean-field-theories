module

public import KPZ.Statements.Foundations.ItoMean
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Process
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Drift
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Moments
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Expansion
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Taylor
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Continuity
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Observable
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Time

/-!
# Itô's formula in expectation for the Helffer–Sjöstrand equation (2.4)
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.ItoMean

private theorem toReal_mul_bound {x b : ℝ≥0∞} (hb : b ≠ ∞) {r : ℝ} (hr : 0 ≤ r)
    (h : x ≤ b * ENNReal.ofReal r) : x.toReal ≤ b.toReal * r := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hb ENNReal.ofReal_ne_top) h

private theorem lp_sub_tendsto {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {D : ℝ → Ω → E} {t : ℝ} {J : Set ℝ}
    (hm : ∀ᶠ s in 𝓝[J] t, AEStronglyMeasurable (D s - D t) P)
    (h : Tendsto (fun s => ∫⁻ ω, ‖(D s - D t) ω‖ₑ ^ 2 ∂P) (𝓝[J] t) (𝓝 0)) :
    Tendsto (fun s => eLpNorm (D s - D t) 2 P) (𝓝[J] t) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hε₂ : 0 < ε ^ (2 : ℕ) := by
    simpa only [pos_iff_ne_zero] using pow_ne_zero 2 hε.ne'
  have he := (ENNReal.tendsto_nhds_zero.mp h) (ε ^ (2 : ℕ)) hε₂
  filter_upwards [hm, he] with s hms hs
  have hh := moment_to_lp hms (p := 2) (by decide) hs
  exact hh

private theorem lp_pair_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {x d : Ω → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hx : AEStronglyMeasurable x P) (hd : AEStronglyMeasurable d P) :
    eLpNorm (fun ω => (x ω, d ω)) p P ≤ eLpNorm x p P + eLpNorm d p P := by
  refine (eLpNorm_mono_ae_real (g := fun ω => ‖x ω‖ + ‖d ω‖) (hx.prodMk hd)
    (ae_of_all _ fun ω => ?_)).trans ?_
  · exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  · exact (eLpNorm_add_le (f := fun ω => ‖x ω‖) (g := fun ω => ‖d ω‖) hp).trans_eq
      (by rw [eLpNorm_norm _ hx, eLpNorm_norm _ hd])

private theorem lp_scale {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ω → E} {p b : ℝ≥0∞}
    {a : ℝ} (ha : 0 < a) (h : eLpNorm u p P ≤ b * ENNReal.ofReal a) :
    eLpNorm (a⁻¹ • u) p P ≤ b := by
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr ha.le)]
  calc
    _ ≤ ENNReal.ofReal a⁻¹ * (b * ENNReal.ofReal a) := by gcongr
    _ = b := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
        inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, mul_one]

private theorem action_estimate {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Ω → E →L[ℝ] ℝ} {v : Ω → E}
    (hL : MemLp (fun ω => ‖L ω‖) 2 P) (hv : MemLp v 2 P)
    (h : AEStronglyMeasurable (fun ω => L ω (v ω)) P) :
    Integrable (fun ω => L ω (v ω)) P ∧
      ‖∫ ω, L ω (v ω) ∂P‖ ≤ (eLpNorm (fun ω => ‖L ω‖) 2 P).toReal *
        (eLpNorm v 2 P).toReal := by
  have hh := weighted_integral_bound hL hv.norm h (ae_of_all _ fun ω => by
    rw [norm_norm, norm_norm]
    exact (L ω).le_opNorm _)
  rwa [eLpNorm_norm _ hv.aestronglyMeasurable] at hh

private theorem right_expectation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {T : ℝ} {X D : ℝ → Ω → Fin m → ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {ψ : (Fin m → ℝ) → ℝ} {C : ℝ} {N : ℕ}
    (hX : ∀ t ∈ Icc 0 T, Measurable (X t)) (hD : Measurable (Function.uncurry D))
    (hψ : ContDiff ℝ 3 ψ) (hC : 0 ≤ C)
    (hgr : ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ C * (1 + ‖y‖) ^ N)
    {U : (p : ℕ) → p ≠ 0 → ℝ≥0∞} (hU : ∀ p hp, U p hp < ∞)
    (hUbd : ∀ (p : ℕ) hp t, t ∈ Icc 0 T →
      eLpNorm (X t) p P ≤ U p hp ∧ eLpNorm (D t) p P ≤ U p hp)
    {G : ℝ → ℝ → Ω → Fin m → ℝ} {B : ℕ → ℝ≥0∞} (hB : ∀ p, B p < ∞)
    (hG : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      Measurable (G s t) ∧ IndepFun (G s t) (X s) P ∧
      (∀ i, ∫ ω, G s t ω i ∂P = 0) ∧
      (∀ i j, ∫ ω, G s t ω i * G s t ω j ∂P = (t - s) * S i j) ∧
      (∀ p : ℕ, p ≠ 0 → eLpNorm (G s t) p P ≤ B p * ENNReal.ofReal (Real.sqrt (t - s))) ∧
      ∀ᵐ ω ∂P, ∀ i, X t ω i = X s ω i + G s t ω i + ∫ q in s..t, D q ω i)
    (hR : ∀ (p : ℕ) (hp : p ≠ 0) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      (∀ᵐ ω ∂P, IntervalIntegrable (fun q => D q ω) volume s t) ∧
      eLpNorm (fun ω => ∫ q in s..t, D q ω) p P ≤ U p hp * ENNReal.ofReal (t - s))
    (hXR : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ᵐ ω ∂P, X t ω = X s ω + (G s t ω + ∫ q in s..t, D q ω))
    (hDl : ∀ t ∈ Icc 0 T, Tendsto (fun s => eLpNorm (D s - D t) 2 P)
      (𝓝[Icc 0 T] t) (𝓝 0)) :
    let F (t : ℝ) := ∫ ω, ψ (X t ω) ∂P
    let A (t : ℝ) := ∫ ω, fderiv ℝ ψ (X t ω) (D t ω) +
      (∑ i, ∑ j, S i j * iteratedFDeriv ℝ 2 ψ (X t ω) ![Pi.single i 1, Pi.single j 1]) / 2 ∂P
    ∀ s ∈ Ico 0 T, HasDerivWithinAt F (A s) (Ioi s) s := by
  classical
  intro F A
  let J := Icc (0 : ℝ) T
  have hd (t : ℝ) : Measurable (D t) := hD.comp (measurable_const.prodMk measurable_id)
  let R (s t : ℝ) (ω : Ω) := ∫ q in s..t, D q ω
  let L := fderiv ℝ ψ
  let Q (x : Fin m → ℝ) :=
    (∑ i, ∑ j, S i j * iteratedFDeriv ℝ 2 ψ x ![Pi.single i 1, Pi.single j 1]) / 2
  let u := U 2 (by decide)
  have hu : u < ∞ := hU _ _
  let k := N + 1
  let p := 2 * k
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hp : p ≠ 0 := Nat.mul_ne_zero (by decide) hk
  intro s hs
  have hsJ : s ∈ J := ⟨hs.1, hs.2.le⟩
  have hL : Continuous L := hψ.continuous_fderiv (by decide)
  have hmL {v : Ω → Fin m → ℝ} (hv : Measurable v) :
      Measurable (fun ω => L (X s ω) (v ω)) :=
    (((hL.comp continuous_fst).clm_apply continuous_snd).measurable.comp
      ((hX s hsJ).prodMk hv))
  let W₀ (ω : Ω) := 1 + ‖X s ω‖
  have hW₀ : Measurable W₀ := measurable_const.add (hX s hsJ).norm
  have hW₀n (ω : Ω) : 1 ≤ W₀ ω := le_add_of_nonneg_right (norm_nonneg _)
  have hWlp : eLpNorm W₀ p P ≤ 1 + U p hp := by
    have he := size_lp (P := P) (y := fun _ : Ω => (0 : ℝ)) (z := fun _ : Ω => (0 : ℝ))
      (by exact_mod_cast (show 1 ≤ p by omega) : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞))
      (hX s hsJ).aestronglyMeasurable measurable_const.aestronglyMeasurable
      measurable_const.aestronglyMeasurable
    simp only [norm_zero, add_zero, show (fun _ : Ω => (0 : ℝ)) = 0 from rfl,
      eLpNorm_zero] at he
    exact he.trans (add_le_add_right (hUbd p hp s hsJ).1 1)
  have hfW : MemLp (fun ω => W₀ ω ^ k) 2 P := weight_memLp hW₀.aestronglyMeasurable
    (fun ω => zero_le_one.trans (hW₀n ω)) (hWlp.trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hU p hp⟩))
  have hLlp : MemLp (fun ω => ‖L (X s ω)‖) 2 P := by
    refine (hfW.const_smul C).mono (hL.norm.measurable.comp (hX s hsJ)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [norm_norm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (by dsimp [W₀]; positivity), ← norm_iteratedFDeriv_one (f := ψ)]
    exact (hgr 1 (by decide) _).trans (by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hW₀n ω) (Nat.le_succ N)) hC)
  have hcovInt : Integrable (fun ω => Q (X s ω)) P := by
    apply Integrable.div_const
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    apply Integrable.const_mul
    have hh : Continuous (fun x : Fin m → ℝ =>
        iteratedFDeriv ℝ 2 ψ x ![Pi.single i 1, Pi.single j 1]) := by
      simpa only [Function.comp_def, id_eq] using (continuous_hessian hψ).comp
        (continuous_id.prodMk (continuous_const (y :=
          ((Pi.single i 1 : Fin m → ℝ), (Pi.single j 1 : Fin m → ℝ)))))
    refine ((hfW.const_smul C).integrable (by norm_num)).mono'
      (hh.measurable.comp (hX s hsJ)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change _ ≤ C * W₀ ω ^ k
    exact (hessian_le (ψ := ψ) (X s ω) (Pi.single i 1) (Pi.single j 1)).trans
      (by rw [Pi.norm_single, Pi.norm_single, norm_one, mul_one, mul_one]
          exact (hgr 2 (by decide) _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (hW₀n ω) (Nat.le_succ N)) hC))
  have hDs : MemLp (D s) 2 P :=
    memLp_iff.mpr ((hUbd 2 (by decide) s hsJ).2.trans_lt hu)
  have hLD := (action_estimate hLlp hDs (hmL (hd s)).aestronglyMeasurable).1
  have hAeq : A s = (∫ ω, L (X s ω) (D s ω) ∂P) + ∫ ω, Q (X s ω) ∂P :=
    integral_add hLD hcovInt
  let M := (eLpNorm (fun ω => ‖L (X s ω)‖) 2 P).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let n := N + 3
  have hn : n ≠ 0 := by dsimp [n]; omega
  let V₀ := 1 + U n hn + B n + U n hn
  have hV₀ : V₀ ≠ ∞ := (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hU n hn⟩, hB n⟩,
      hU n hn⟩).ne
  let K := C * (3 ^ N * 8 + 2) * V₀.toReal ^ n
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hTaylor (t : ℝ) (hst : s < t) (ht : t ≤ T) (hts : t - s ≤ 1) :
      ‖F t - F s - (∫ ω, L (X s ω) (R s t ω) ∂P) -
        (t - s) * (∫ ω, Q (X s ω) ∂P)‖ ≤ K * (t - s) * Real.sqrt (t - s) := by
    let a := Real.sqrt (t - s)
    have ha : 0 < a := Real.sqrt_pos.2 (sub_pos.mpr hst)
    have ha₂ : a ^ 2 = t - s := Real.sq_sqrt (sub_nonneg.mpr hst.le)
    have ha₁ : a ≤ 1 := by nlinarith
    obtain ⟨hg, hi, hz, hc, hgb, _⟩ := hG s t hs.1 hst ht
    have hr := drift_measurable hD hst.le
    let g₀ := a⁻¹ • G s t
    let r₀ := (t-s)⁻¹ • R s t
    let W (ω : Ω) := 1 + ‖X s ω‖ + ‖g₀ ω‖ + ‖r₀ ω‖
    have hgm : Measurable g₀ := hg.const_smul _
    have hrm : Measurable r₀ := hr.const_smul _
    have hw : Measurable W := ((measurable_const.add (hX s hsJ).norm).add hgm.norm).add hrm.norm
    have hwp : eLpNorm W n P ≤ V₀ := by
      apply (size_lp (P := P) (by exact_mod_cast Nat.pos_of_ne_zero hn)
        (hX s hsJ).aestronglyMeasurable hgm.aestronglyMeasurable hrm.aestronglyMeasurable).trans
      exact add_le_add (add_le_add (add_le_add_right (hUbd n hn s hsJ).1 1)
        (lp_scale ha (hgb n hn))) (lp_scale (sub_pos.mpr hst) (hR n hn hs.1 hst.le ht).2)
    have hwi := (memLp_iff.mpr (hwp.trans_lt (lt_top_iff_ne_top.mpr hV₀))).integrable_norm_pow hn
    have hw₁ (ω : Ω) : 1 ≤ W ω := by
      dsimp [W]
      linarith [norm_nonneg (X s ω), norm_nonneg (g₀ ω), norm_nonneg (r₀ ω)]
    simp_rw [Real.norm_of_nonneg (zero_le_one.trans (hw₁ _))] at hwi
    have he := expectation_expansion hψ hC hgr (hX s hsJ) (hX t ⟨hs.1.trans hst.le, ht⟩)
      hg hr hi hz (fun i j => by rw [ha₂]; exact hc i j) (hXR hs.1 hst ht)
      ha.le ha₁ hw₁ (fun ω => by
        dsimp [W]; linarith [norm_nonneg (g₀ ω), norm_nonneg (r₀ ω)])
      (fun ω => by
        have h : ‖g₀ ω‖ ≤ W ω := by
          dsimp [W]; linarith [norm_nonneg (X s ω), norm_nonneg (r₀ ω)]
        have hh := mul_le_mul_of_nonneg_left h ha.le
        simpa [g₀, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
          ← mul_assoc, mul_inv_cancel₀ ha.ne'] using hh)
      (fun ω => by
        have h : ‖r₀ ω‖ ≤ W ω := by
          dsimp [W]; linarith [norm_nonneg (X s ω), norm_nonneg (g₀ ω)]
        have hh := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hst.le)
        rw [ha₂]
        simpa [r₀, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hst.le)),
          ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hst).ne'] using hh) hwi
    rw [ha₂] at he
    have hb := integral_norm_pow_le hw.aestronglyMeasurable hn hV₀ hwp
    have he₁ : (∫ ω, W ω ^ n ∂P) ≤ V₀.toReal ^ n := by
      simpa only [Real.norm_of_nonneg (zero_le_one.trans (hw₁ _))] using hb
    refine he.trans ((mul_le_mul_of_nonneg_left he₁ (by positivity)).trans_eq ?_)
    dsimp only [K]
    rw [pow_succ a 2, ha₂]
    ring
  rw [hasDerivWithinAt_iff_tendsto]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall := (ENNReal.tendsto_nhds_zero.mp (hDl s hsJ))
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨η, hη, hηprop⟩ := Metric.mem_nhdsWithin_iff.mp hsmall
  have hroot : Tendsto (fun t : ℝ => K * Real.sqrt (t - s)) (𝓝[Set.Ioi s] s) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => K * Real.sqrt (t - s)) := by fun_prop
    simpa only [ContinuousWithinAt, sub_self, Real.sqrt_zero, mul_zero] using
      h.continuousWithinAt (s := Ioi s) (x := s)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds s (lt_min hη (lt_min (sub_pos.mpr hs.2) zero_lt_one))),
    (Metric.tendsto_nhds.mp hroot) (ε / 2) (by positivity)] with t hst htball htroot
  have hst' : s < t := hst
  have hdist : t - s < min η (min (T - s) 1) := by
    simpa only [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hst')] using htball
  have htη := hdist.trans_le (min_le_left _ _)
  have htT : t ≤ T := by linarith [hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have ht1 : t - s ≤ 1 := hdist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let v : Ω → Fin m → ℝ := R s t - (t - s) • D s
  have hvl : eLpNorm v 2 P ≤ ENNReal.ofReal δ * ENNReal.ofReal (t - s) := by
    let d (q : ℝ) (ω : Ω) := D q ω - D s ω
    have hdm : Measurable (Function.uncurry d) := hD.sub ((hd s).comp measurable_snd)
    have hdb (q : ℝ) (hq : q ∈ Ioc s t) : eLpNorm (d q) (ENNReal.ofReal 2) P ≤
        ENNReal.ofReal δ := by
      have hqJ : q ∈ J := ⟨hs.1.trans hq.1.le, hq.2.trans htT⟩
      have hqb : q ∈ Metric.ball s η := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq.1)]
        linarith [hq.2]
      rw [ENNReal.ofReal_ofNat]
      change eLpNorm (D q - D s) 2 P ≤ ENNReal.ofReal δ
      exact hηprop ⟨hqb, hqJ⟩
    have hI := drift_moment (P := P) hdm hst'.le (by norm_num : (1 : ℝ) ≤ 2)
      ENNReal.ofReal_lt_top hdb
    have hvEq : (fun ω => ∫ q in s..t, d q ω) =ᵐ[P] v := by
      filter_upwards [(hR 2 (by decide) hs.1 hst'.le htT).1] with ω hω
      rw [intervalIntegral.integral_sub hω intervalIntegrable_const,
        intervalIntegral.integral_const]
      rfl
    rw [← eLpNorm_congr_ae hvEq]
    simpa only [ENNReal.ofReal_ofNat] using hI.2
  have hvm : Measurable v := (drift_measurable hD hst'.le).sub ((hd s).const_smul _)
  have hv : MemLp v 2 P := memLp_iff.mpr (hvl.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have haction := action_estimate hLlp hv (hmL hvm).aestronglyMeasurable
  have hra : MemLp (R s t) 2 P := memLp_iff.mpr ((hR 2 (by decide) hs.1 hst'.le htT).2.trans_lt
    (ENNReal.mul_lt_top hu ENNReal.ofReal_lt_top))
  have hLR := (action_estimate hLlp hra (hmL (drift_measurable hD hst'.le)).aestronglyMeasurable).1
  have hlin : (∫ ω, L (X s ω) (v ω) ∂P) = (∫ ω, L (X s ω) (R s t ω) ∂P) -
      (t - s) * (∫ ω, L (X s ω) (D s ω) ∂P) := by
    simp only [v, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, smul_eq_mul]
    rw [integral_sub hLR (hLD.const_mul _), integral_const_mul]
  have herr := haction.2.trans (mul_le_mul_of_nonneg_left
    (by simpa only [ENNReal.toReal_ofReal hδ.le] using
      toReal_mul_bound ENNReal.ofReal_ne_top (sub_nonneg.mpr hst'.le) hvl) hM)
  rw [hlin] at herr
  have he := hTaylor t hst' htT ht1
  have hall : ‖F t - F s - (t-s) * A s‖ ≤
      K * (t - s) * Real.sqrt (t - s) + M * (δ * (t - s)) := by
    rw [hAeq]
    convert (norm_add_le _ _).trans (add_le_add he herr) using 2
    ring
  rw [Real.dist_eq, sub_zero, smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr hst'.le),
    abs_of_nonneg (by positivity)]
  have hdiv := mul_le_mul_of_nonneg_left hall (inv_nonneg.mpr (sub_nonneg.mpr hst'.le))
  have hcancel : (t-s)⁻¹ * (K * (t-s) * Real.sqrt (t-s) + M * (δ * (t-s))) =
      K * Real.sqrt (t-s) + M * δ := by
    calc
      _ = (t-s)⁻¹ * (t-s) * (K * Real.sqrt (t-s) + M * δ) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (sub_pos.mpr hst').ne', one_mul]
  rw [hcancel] at hdiv
  have htroot' : K * Real.sqrt (t-s) < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK (Real.sqrt_nonneg _))]
      using htroot
  have hMδ : M * δ ≤ ε / 2 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2 * (M + 1) by positivity)).2
    nlinarith only [hε]
  linarith

end KPZ.Foundations.ItoMean

namespace KPZ.Foundations

open ItoMean

/-- Itô's formula in expectation for the finite-dimensional tests in (2.4). -/
public theorem itoMean : ItoMean.Stmt := by
  classical
  intro Ω _ P _ m T X D S hT hX hD hm hDc hn ψ hψ hgr
  obtain ⟨C₀, N, hgr₀⟩ := hgr
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have hgr (j : ℕ) (hj : j ≤ 3) (y : Fin m → ℝ) :
      ‖iteratedFDeriv ℝ j ψ y‖ ≤ C * (1 + ‖y‖) ^ N :=
    (hgr₀ j hj y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  let J := Icc (0 : ℝ) T
  have hd (t : ℝ) : Measurable (D t) := hD.comp (measurable_const.prodMk measurable_id)
  obtain ⟨G, B, hB, hG⟩ := noise_moments (S := fun i j => S i j) hn
  have hLP (p : ℕ) (hp : p ≠ 0) := uniform_lp (P := P) p hp hX hD (hm p)
  choose U hU hUbd using hLP
  let R (s t : ℝ) (ω : Ω) := ∫ q in s..t, D q ω
  have hR (p : ℕ) (hp : p ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      (∀ᵐ ω ∂P, IntervalIntegrable (fun q => D q ω) volume s t) ∧
      eLpNorm (R s t) p P ≤ U p hp * ENNReal.ofReal (t - s) := by
    have hh := drift_moment (P := P) hD hst (p := p) (by exact_mod_cast Nat.pos_of_ne_zero hp)
      (hU p hp) (fun q hq => by
        rw [ENNReal.ofReal_natCast]
        exact (hUbd p hp q ⟨hs.trans hq.1.le, hq.2.trans ht⟩).2)
    simpa only [ENNReal.ofReal_natCast] using hh
  have hXR {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
      ∀ᵐ ω ∂P, X t ω = X s ω + (G s t ω + R s t ω) := by
    have he := drift_coordinates (hR 2 (by decide) hs hst.le ht).1 hst.le
    filter_upwards [he, (hG s t hs hst ht).2.2.2.2.2] with ω hr hg
    funext i
    simp only [Pi.add_apply, R] at *
    rw [hr i, ← add_assoc, ← hg i]
  have hDl (t : ℝ) (ht : t ∈ J) :
      Tendsto (fun s => eLpNorm (D s - D t) 2 P) (𝓝[J] t) (𝓝 0) :=
    lp_sub_tendsto (Eventually.of_forall fun s =>
      ((hd s).sub (hd t)).aestronglyMeasurable) (hDc t ht)
  let u := U 2 (by decide)
  have hu : u < ∞ := hU _ _
  have hXinc {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
      eLpNorm (X t - X s) 2 P ≤
        B 2 * ENNReal.ofReal (Real.sqrt |t - s|) + u * ENNReal.ofReal |t - s| := by
    have hpos {v w : ℝ} (hv : 0 ≤ v) (hw : w ≤ T) (hvw : v < w) :
        eLpNorm (X w - X v) 2 P ≤
          B 2 * ENNReal.ofReal (Real.sqrt (w - v)) + u * ENNReal.ofReal (w - v) := by
      have he : X w - X v =ᵐ[P] G v w + R v w := by
        filter_upwards [hXR hv hvw hw] with ω hω
        simp only [Pi.sub_apply, Pi.add_apply, hω, add_sub_cancel_left]
      rw [eLpNorm_congr_ae he]
      exact (eLpNorm_add_le (by norm_num)).trans
        (add_le_add ((hG v w hv hvw hw).2.2.2.2.1 2 (by decide))
          (hR 2 (by decide) hv hvw.le hw).2)
    rcases lt_trichotomy s t with hst | rfl | hts
    · rw [abs_of_pos (sub_pos.mpr hst)]
      exact hpos hs.1 ht.2 hst
    · simp
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hts), ← eLpNorm_neg, neg_sub]
      exact hpos ht.1 hs.2 hts
  have hXt (t : ℝ) (ht : t ∈ J) :
      Tendsto (fun s => (eLpNorm (X s - X t) 2 P).toReal) (𝓝[J] t) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => (B 2).toReal * Real.sqrt |s-t| + u.toReal * |s-t|) := by
      fun_prop
    have hh := hc.continuousWithinAt (s := J) (x := t)
    simp only [ContinuousWithinAt, sub_self, abs_zero, Real.sqrt_zero, mul_zero, add_zero] at hh
    apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hh
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hfin : B 2 * ENNReal.ofReal (Real.sqrt |s - t|) + u * ENNReal.ofReal |s - t| ≠ ∞ :=
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (hB 2) ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top hu ENNReal.ofReal_lt_top⟩).ne
    simpa only [ENNReal.toReal_add (ENNReal.mul_ne_top (hB 2).ne ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top hu.ne ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin (hXinc ht hs)
  let F (t : ℝ) := ∫ ω, ψ (X t ω) ∂P
  let L := fderiv ℝ ψ
  let Q (x : Fin m → ℝ) :=
    (∑ i, ∑ j, S i j * iteratedFDeriv ℝ 2 ψ x ![Pi.single i 1, Pi.single j 1]) / 2
  let A (t : ℝ) := ∫ ω, L (X t ω) (D t ω) + Q (X t ω) ∂P
  let k := N + 1
  let p := 2 * k
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hp : p ≠ 0 := Nat.mul_ne_zero (by decide) hk
  have hFc : ContinuousOn F J :=
    expectation_continuous hψ.continuous hC hk (test_lipschitz hψ hC hgr) hX
      (hU p hp) (fun t ht => (hUbd p hp t ht).1) hXt
  let Z (t : ℝ) (ω : Ω) := (X t ω, D t ω)
  have hZm (t : ℝ) (ht : t ∈ J) : Measurable (Z t) := (hX t ht).prodMk (hd t)
  have hAc : ContinuousOn A J := by
    obtain ⟨hcont, K, hK, hLip⟩ := generator_lipschitz hψ hC hgr (fun i j => S i j)
    apply expectation_continuous (Z := Z) hcont hK hk hLip hZm
      (ENNReal.add_lt_top.mpr ⟨hU p hp, hU p hp⟩)
    · intro t ht
      apply (lp_pair_le (P := P) (by exact_mod_cast (show 1 ≤ p by omega))
        (hX t ht).aestronglyMeasurable (hd t).aestronglyMeasurable).trans
      exact add_le_add (hUbd p hp t ht).1 (hUbd p hp t ht).2
    · intro t ht
      have hDt := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hDl t ht)
      simp only [ENNReal.toReal_zero, Function.comp_def] at hDt
      have hh := (hXt t ht).add hDt
      rw [add_zero] at hh
      apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hh
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hx : MemLp (X s - X t) 2 P :=
        (memLp_iff.mpr ((hUbd 2 (by decide) s hs).1.trans_lt hu)).sub
          (memLp_iff.mpr ((hUbd 2 (by decide) t ht).1.trans_lt hu))
      have hd' : MemLp (D s - D t) 2 P :=
        (memLp_iff.mpr ((hUbd 2 (by decide) s hs).2.trans_lt hu)).sub
          (memLp_iff.mpr ((hUbd 2 (by decide) t ht).2.trans_lt hu))
      have he := lp_pair_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        hx.aestronglyMeasurable hd'.aestronglyMeasurable
      rw [← ENNReal.toReal_add hx.eLpNorm_lt_top.ne hd'.eLpNorm_lt_top.ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
        ⟨hx.eLpNorm_lt_top, hd'.eLpNorm_lt_top⟩).ne he
  apply derivative_of_right hT.le hFc hAc
  exact right_expectation hX hD hψ hC hgr hU hUbd hB hG hR hXR hDl

end KPZ.Foundations
