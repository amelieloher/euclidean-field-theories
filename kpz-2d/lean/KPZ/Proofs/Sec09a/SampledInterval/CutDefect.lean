module

public import KPZ.Proofs.Sec09a.SampledInterval.Height
public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts.Times
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Additivity.Weight
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels

/-!
# The defect at sampled cuts

Equation (9.5) in the proof of Lemma 9.5. The bridge density cancels the free
values of the pieces. The cut identity bounds the positive defect using a
product Gaussian density, and the join bounds its negative part.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace KPZ

open SampledIntervalProof

private theorem heat_density_normalized {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (∫⁻ z : Fin m → Plane, ENNReal.ofReal (∏ i, heatKernel t (z i))) = 1 := by
  let v : ℝ≥0 := ⟨t, ht.le⟩
  have he := Foundations.split_gaussian_density (0 : Plane) v (by intro he; exact ht.ne' (congrArg NNReal.toReal he))
  simp only [sub_zero] at he
  have hm : Measurable (fun x : Plane => heatKernel t x) := by unfold heatKernel; fun_prop
  have hn : ∀ x, 0 ≤ heatKernel t x := fun x => (KPZ.Foundations.HeightHeat.kernel_pos ht x).le
  have hl : (∫⁻ x : Plane, ENNReal.ofReal (heatKernel t x)) = 1 := by
    have H := congrArg (fun μ : Measure Plane => μ univ) he
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.map_apply
      (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ] at H
    exact H.symm
  have hi : Integrable (heatKernel t) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).2
      (hl ▸ ENNReal.one_lt_top)⟩
  have hb : ∫ x : Plane, heatKernel t x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable, hl]
    simp
  have hpi : Integrable (fun z : Fin m → Plane => ∏ i, heatKernel t (z i)) volume :=
    Integrable.fintype_prod (ι := Fin m) (fun _ => hi)
  rw [← ofReal_integral_eq_lintegral_ofReal hpi
    (Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hn (z i)),
    integral_fintype_prod_volume_eq_pow, hb, one_pow, ENNReal.ofReal_one]

private theorem growth_le_linear (η : Mollifier) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    {d v N L : ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hN : 2 ≤ N)
    (hL : 0 < L)
    (h : eLpNorm (fun ω => twoEndedHeight η d v ξ 0 N 0 0 ω -
          ∫ ω', twoEndedHeight η d v ξ 0 N 0 0 ω' ∂P) (ENNReal.ofReal 2) P ≤
      ENNReal.ofReal (L * Real.sqrt N)) :
    twoEndedGrowthSize η d v P ξ N ≤ (1 + L) * N := by
  let F := twoEndedHeight η d v ξ 0 N 0 0
  have hm : Measurable F := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ
    0 N (by simpa only [zero_add] using hN)).2.1 0 0
  have hnorm := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (mul_nonneg hL.le (Real.sqrt_nonneg _)), toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofReal_ne_top
      (hm.sub_const _).aestronglyMeasurable] at hnorm
  simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
    Real.norm_eq_abs, sq_abs] at hnorm
  rw [twoEndedGrowthSize, Real.sqrt_eq_rpow]
  have hroot : Real.sqrt N ≤ N := by
    nlinarith only [Real.sq_sqrt (by linarith : 0 ≤ N), Real.sqrt_nonneg N, hN]
  have hnorm' : variance F P ^ (1 / 2 : ℝ) ≤ L * Real.sqrt N := by
    rw [variance_eq_integral hm.aemeasurable, one_div]
    exact hnorm
  linarith only [hnorm', mul_le_mul_of_nonneg_left hroot hL.le, hN]

private theorem integrable_from_upper_and_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f U : ι → α → ℝ} (hf : ∀ i, Measurable (f i))
    (hU : ∀ i, Integrable (U i) μ) (hle : ∀ i, f i ≤ᵐ[μ] U i)
    (hS : Integrable (fun x => ∑ i, f i x) μ) (i : ι) : Integrable (f i) μ := by
  classical
  have hUi := integrable_finsetSum' (Finset.univ.erase i) (fun j _ => hU j)
  refine ((hU i).abs.add (hS.abs.add hUi.abs)).mono' (hf i).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 hle] with x hx
  have hsum : (∑ j ∈ Finset.univ.erase i, f j x) + f i x = ∑ j, f j x :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hl : (∑ j, f j x) - ∑ j ∈ Finset.univ.erase i, U j x ≤ f i x := by
    linarith only [hsum, Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hx j)]
  simp only [Real.norm_eq_abs, Pi.add_apply, Finset.sum_apply]
  apply abs_le.2
  constructor
  · linarith only [hl, neg_abs_le (∑ j, f j x),
      le_abs_self (∑ j ∈ Finset.univ.erase i, U j x), abs_nonneg (U i x)]
  · linarith only [hx i, le_abs_self (U i x), abs_nonneg (∑ j, f j x),
      abs_nonneg (∑ j ∈ Finset.univ.erase i, U j x)]

private theorem integrable_of_lintegral_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).2
    (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB)

public theorem cutDefect_of (h2 : VertexBound.Stmt) (h4 : CutsJoins.partBounds.Stmt) (h5 : RoughBounds.Stmt)
    (h6 : SampledPathTails.Stmt) : CutDefect.Stmt := by
  classical
  intro η Cw hCw
  obtain ⟨K, hK, h4⟩ := h4 η Cw hCw
  obtain ⟨_, L, _, hL, h5⟩ := h5 η Cw hCw
  obtain ⟨J, hJ, h6⟩ := sampled_position_moment h6
  let B := 3 + Real.log (2 * Real.pi) + J * (1 + L 2) / 2
  have hlogπ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hL2 := hL 2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B + K + 2, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N hN m r h0 ht hr
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by
      have h := Real.exp_one_lt_three
      have hN' : (64 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
  let μ := heightSampledLaw η d v P ξ N
  let F (p : Ω × Path) := freeHeight η d v ξ 0 N 0 0 p.1
  let f (j : Fin (m + 1)) (p : Ω × Path) :=
    freeHeight η d v ξ (r j.castSucc) (r j.succ) (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1
  let D (p : Ω × Path) := F p - ∑ j, f j p
  change (∀ j, Integrable (f j) μ) ∧ Integrable D μ ∧ (∫ p, |D p| ∂μ) ≤ _
  have hfst : μ.map Prod.fst = P :=
    heightSampledLaw_map_fst hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hNR
  have hp : IsProbabilityMeasure μ := ⟨by
    have H := congrArg (fun ν : Measure Ω => ν univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      measure_univ] using H⟩
  have hr' := CutsProof.strictMono_times r hr
  have hrmem (i : Fin (m + 2)) : r i ∈ Icc 0 (N : ℝ) := by
    rw [← h0, ← ht]
    exact ⟨hr'.monotone (Fin.zero_le _), hr'.monotone (Fin.le_last _)⟩
  have hpos := h6 η P ξ hξ d v hw.d_pos hw.v_pos N hNR
  have hpositions := sampled_cut_positions (η := η) hw.d_pos hw.v_pos.le
    hξ.toIsWhiteNoise r h0 ht hr' hNR
  have hFin : Integrable F μ := by
    have hf0 := (Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top
      Ω P ξ hξ.toIsWhiteNoise 0 N (by simpa only [zero_add] using hNR) 0 0 1
      ENNReal.one_ne_top).integrable le_rfl
    have hm : Integrable (freeHeight η d v ξ 0 N 0 0) (μ.map Prod.fst) := by
      rw [hfst]
      exact hf0.add (integrable_const _)
    exact hm.comp_measurable measurable_fst
  by_cases hm : m = 0
  · subst m
    have he : f 0 =ᵐ[μ] F := hpositions.mono fun p hp => by
      have hl := hp 0
      have hh := hp (Fin.last 1)
      change (0 : Plane) = p.2 (r (Fin.last 1)) at hh
      simp only [cutPositions, Fin.cons_zero] at hl
      change freeHeight η d v ξ (r 0) (r (Fin.last 1)) (p.2 (r 0))
        (p.2 (r (Fin.last 1))) p.1 = F p
      rw [← hl, ← hh, h0, ht]
    have hD : D =ᵐ[μ] 0 := he.mono fun p hp => by simp [D, hp]
    exact ⟨fun j => Fin.fin_one_eq_zero j ▸ hFin.congr he.symm,
      (integrable_const 0).congr hD.symm, by
        rw [integral_congr_ae (hD.mono fun p hp => congrArg abs hp)]
        simp⟩
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
  let A (p : Ω × Path) := ∑ i : Fin m,
    -Real.log (heatKernel ((N : ℝ) ^ 2) (p.2 (r i.castSucc.succ)))
  have hAform (p : Ω × Path) : A p = ∑ i : Fin m,
      (Real.log (2 * Real.pi) + 2 * Real.log (N : ℝ) +
        ‖p.2 (r i.castSucc.succ)‖ ^ 2 / (2 * (N : ℝ) ^ 2)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [KPZ.log_heatKernel (sq_pos_of_pos hN0), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have hAi : Integrable A μ := by
    refine (integrable_finsetSum _ (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => ?_)).congr
      (Eventually.of_forall fun p => (hAform p).symm)
    exact (integrable_const _).add ((hpos _ (hrmem _)).1.div_const _)
  have hsize := growth_le_linear η P hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le hNR (hL 2)
    (by simpa only [sub_zero] using ((h5 d v hw.toWindow ⊤ (by simp) le_top Ω P ξ hξ 0 N (by linarith) 0 0).2.2 2 (by norm_num)))
  have hAb : (∫ p, A p ∂μ) ≤ B * m * Real.log N := by
    rw [integral_congr_ae (Eventually.of_forall hAform), integral_finsetSum]
    · calc
        _ ≤ ∑ _i : Fin m, B * Real.log N := by
          apply Finset.sum_le_sum
          intro i _
          rw [integral_add (integrable_const _) ((hpos _ (hrmem _)).1.div_const _),
            integral_const, integral_div]
          simp only [probReal_univ, one_smul]
          have hmoment := (hpos _ (hrmem (i.castSucc.succ))).2
          have hJ' : (∫ p : Ω × Path, ‖p.2 (r i.castSucc.succ)‖ ^ 2 ∂μ) /
              (2 * (N : ℝ) ^ 2) ≤ J * (1 + L 2) / 2 := by
            apply (div_le_iff₀ (by positivity)).2
            calc
              _ ≤ J * ((N : ℝ) * twoEndedGrowthSize η d v P ξ N) := hmoment
              _ ≤ J * ((N : ℝ) * ((1 + L 2) * N)) := by gcongr
              _ = _ := by ring
          have hcoef : 0 ≤ Real.log (2 * Real.pi) + J * (1 + L 2) / 2 := by positivity
          have H := mul_le_mul_of_nonneg_left hlogN (show 0 ≤ B - 2 by
            dsimp only [B]; linarith)
          dsimp only [B] at H ⊢
          linarith only [H, hJ', hlogN]
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
    · exact fun i _ => (integrable_const _).add ((hpos _ (hrmem _)).1.div_const _)
  let g (z : Fin m → Plane) := ∏ i, heatKernel ((N : ℝ) ^ 2) (z i)
  have hg (z : Fin m → Plane) : 0 < g z :=
    Finset.prod_pos fun i _ => KPZ.Foundations.HeightHeat.kernel_pos (sq_pos_of_pos hN0) (z i)
  let q (_ : Ω) (z : Fin m → Plane) := ENNReal.ofReal (g z)
  have hgm : Measurable (heatKernel ((N : ℝ) ^ 2)) := by unfold heatKernel; fun_prop
  have hq : Measurable[(cutSigma ξ r).prod inferInstance] (Function.uncurry q) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      hgm.comp ((measurable_pi_apply i).comp measurable_snd))
  have hq1 : ∀ᵐ ω ∂P, (∫⁻ z, q ω z) = 1 :=
    Eventually.of_forall fun _ => heat_density_normalized (sq_pos_of_pos hN0) m
  have hcut := cutsJoins_partIdentity η d v ⊤ hw.d_pos hw.v_pos le_top Ω P ξ hξ m hm1 r hr 0 0
  dsimp only at hcut
  have htest := hcut.2.1 q hq hq1 univ MeasurableSet.univ
  simp only [univ_prod_univ, Measure.restrict_univ, measure_univ, h0, ht, zero_add] at htest
  let X (ω : Ω) := twoEndedHeight η d v ξ 0 N 0 0 ω -
    Real.log (cutMass η d v ξ r 0 0 ω).toReal
  have hX := (h4 d v hw.toWindow ⊤ (by simp) le_top Ω P ξ hξ m hm1 r hr 0 0).1
  simp only [h0, ht] at hX
  have hcutMeas : AEMeasurable (cutMass η d v ξ r 0 0) P := by
    obtain ⟨G, hG, hGe, _⟩ := hcut.1
    exact ⟨G, hG.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl, hGe⟩
  have hXm : AEMeasurable X P :=
    ((Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ hξ.toIsWhiteNoise
      0 N (by linarith)).2.1 0 0).aemeasurable.sub
      (Real.measurable_log.comp_aemeasurable (ENNReal.measurable_toReal.comp_aemeasurable hcutMeas))
  have hXb : Integrable (fun p : Ω × Path => |X p.1|) μ ∧
      (∫ p, |X p.1| ∂μ) ≤ K * m := by
    have hi : Integrable (fun ω => |X ω|) P :=
      ⟨(continuous_abs.measurable.comp_aemeasurable hXm).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ => abs_nonneg _)).2 (hX.trans_lt ENNReal.ofReal_lt_top)⟩
    have Hi : Integrable (fun ω => |X ω|) (μ.map Prod.fst) := by rwa [hfst]
    refine ⟨Hi.comp_measurable measurable_fst, ?_⟩
    rw [← integral_map measurable_fst.aemeasurable Hi.aestronglyMeasurable, hfst,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
        hi.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hX).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hdensity : ∀ᵐ p ∂μ,
      Real.log (bridgeCutDensity r 0 0 (fun i => p.2 (r i.castSucc.succ))) =
        (∑ j : Fin (m + 1), Real.log (heatKernel (r j.succ - r j.castSucc)
          (p.2 (r j.succ) - p.2 (r j.castSucc)))) - Real.log (heatKernel N 0) := by
    filter_upwards [hpositions] with p hp
    unfold bridgeCutDensity
    simp only [hp, h0, ht, sub_zero]
    rw [Real.log_div (Finset.prod_ne_zero_iff.2 fun j _ =>
      (KPZ.Foundations.HeightHeat.kernel_pos (by linarith [hr j]) _).ne')
      (KPZ.Foundations.HeightHeat.kernel_pos hN0 _).ne', Real.log_prod fun j _ =>
        (KPZ.Foundations.HeightHeat.kernel_pos (by linarith [hr j]) _).ne']
  have hDform : ∀ᵐ p ∂μ, D p =
      twoEndedHeight η d v ξ 0 N 0 0 p.1 -
        (∑ j : Fin (m + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
          (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1) -
      Real.log (bridgeCutDensity r 0 0 (fun i => p.2 (r i.castSucc.succ))) := by
    filter_upwards [hdensity] with p hp
    simp only [D, F, f, freeHeight, sub_zero, Finset.sum_add_distrib, hp]
    ring
  have hAlog (p : Ω × Path) : A p = -Real.log (g fun i => p.2 (r i.castSucc.succ)) := by
    dsimp only [g]
    rw [Real.log_prod fun i _ => (KPZ.Foundations.HeightHeat.kernel_pos (sq_pos_of_pos hN0) _).ne']
    exact Finset.sum_neg_distrib _
  have hHeight := (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 N (by linarith)).2.1 0 0
  have hDm : Measurable D :=
    ((hHeight.comp measurable_fst).add_const _).sub (Finset.measurable_sum _ fun j _ =>
      measurable_sampled_freeHeight hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise (hr j))
  let E (p : Ω × Path) := Real.exp (D p - A p)
  have hEm : Measurable E := by
    apply Real.continuous_exp.measurable.comp
    exact hDm.sub (Finset.measurable_sum _ fun i _ => Real.measurable_log.neg.comp
      (hgm.comp ((ContinuousMap.measurable_eval _).comp measurable_snd)))
  have hE : (∫⁻ p, ENNReal.ofReal (E p) ∂μ) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one, ← htest]
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [hDform] with p hp
    let z : Fin m → Plane := fun i => p.2 (r i.castSucc.succ)
    have hq0 := CutsProof.bridgeCutDensity_pos r hr' 0 0 z
    dsimp only [E, q]
    rw [hp, hAlog, sub_neg_eq_add, Real.exp_add, Real.exp_sub,
      Real.exp_log hq0, Real.exp_log (hg z), div_mul_eq_mul_div,
      ENNReal.ofReal_div_of_pos hq0, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hEi := integrable_of_lintegral_bound hEm (fun p => (Real.exp_pos _).le) zero_le_one hE
  have hlow : ∀ᵐ p ∂μ, X p.1 - (m : ℝ) / 6 ≤ D p := by
    have hJ' := hcut.2.2.2
    simp only [h0, ht] at hJ'
    have hJ'' := ae_of_ae_map (μ := μ) measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, _ by rw [hfst]; exact hJ')
    filter_upwards [hJ'', hpositions, hDform] with p hj hp hd
    have H := hj (fun i => p.2 (r i.castSucc.succ))
    simp only [hp] at H
    rw [hd]
    dsimp only [X]
    linarith only [H]
  have hAn (p : Ω × Path) : 0 ≤ A p := by
    rw [hAform]
    exact Finset.sum_nonneg fun i _ => by positivity
  have hdom : ∀ᵐ p ∂μ, |D p| ≤ E p + A p + (|X p.1| + (m : ℝ) / 6) := by
    filter_upwards [hlow] with p hl
    have hu := Real.add_one_le_exp (D p - A p)
    have he : E p = Real.exp (D p - A p) := rfl
    apply abs_le.2
    constructor
    · linarith only [hl, neg_abs_le (X p.1), Real.exp_pos (D p - A p), he, hAn p]
    · linarith only [hu, he, abs_nonneg (X p.1), show 0 ≤ (m : ℝ) / 6 by positivity]
  have hI := (hEi.1.add hAi).add (hXb.1.add (integrable_const ((m : ℝ) / 6)))
  have hDi : Integrable D μ := hI.mono' hDm.aestronglyMeasurable
    (hdom.mono fun p hp => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hp)
  have hsum : Integrable (fun p => ∑ j, f j p) μ :=
    (hFin.sub hDi).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply, D, sub_sub_cancel])
  have hUpper (j : Fin (m + 1)) := integrable_sampled_height_upper h2 hCw hw hξ hNR (hr j)
    (hpos _ (hrmem _)).1 (hpos _ (hrmem _)).1
  choose U hU hle using hUpper
  refine ⟨integrable_from_upper_and_sum (fun j =>
    measurable_sampled_freeHeight hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise (hr j))
      hU hle hsum, hDi, ?_⟩
  calc
    _ ≤ ∫ p, E p + A p + (|X p.1| + (m : ℝ) / 6) ∂μ :=
      integral_mono_ae hDi.abs hI hdom
    _ ≤ 1 + B * m * Real.log N + (K * m + (m : ℝ) / 6) := by
      rw [integral_add (show Integrable (fun p => E p + A p) μ from hEi.1.add hAi) (show Integrable (fun p => |X p.1| + (m : ℝ) / 6) μ from hXb.1.add (integrable_const _)),
        integral_add hEi.1 hAi, integral_add hXb.1 (integrable_const _), integral_const]
      simp only [probReal_univ, one_smul]
      exact add_le_add (add_le_add hEi.2 hAb) (add_le_add_left hXb.2 _)
    _ ≤ _ := by
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have h₁ := mul_le_mul_of_nonneg_left hlogN (show 0 ≤ K * m by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hlogN (show 0 ≤ (m : ℝ) by positivity)
      nlinarith only [h₁, h₂, hmR]

end KPZ
