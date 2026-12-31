/-
Uses OpenAI's YM library (Apache License 2.0, commit 3456e5e7).
The diagonal-derivative estimate adapts YM.Planned.ATOM_REGULAR_ESTIMATE.Norm.
-/
import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Statements.Group
import YM.RG.ActivityBounds
import YM.Planned.ATOM_REGULAR_ESTIMATE.Norm
import YM.Gauge.Chart
import YM.Work.H03
import YM.Work.E01
import YM.Extra.WILSON_STARTUP.Face
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Proof of T10.3a

The individual regular activities are multiplied by smooth plaquette cutoffs
before grouping by enlarged support.
-/

noncomputable section

open YMFlow YM YM.RG YM.Lattice YM.Wilson Filter Set
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace Bridge.T10_3a

private theorem gauge_term {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    (h : A.RegularFamily p) (i : ℕ) (g : Lattice.Site L → (G n).El) (U : Config (G n) L) :
    ETerm A p.threshold i (YM.Lattice.gauge g U) = ETerm A p.threshold i U := by
  classical
  unfold ETerm
  rw [(h.smooth i).symmetry g U]
  apply congrArg (fun x : ℝ => A.E i U * x)
  apply Finset.prod_congr rfl
  intro q _
  rw [face_gauge, Gauge.chord_conj]

private theorem gauge_group {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    (h : A.RegularFamily p) (X : Finset (Link (Torus L))) :
    GaugeInv (ECore A p.threshold X) := by
  intro g U
  have he : read (gaugeAct g U) = YM.Lattice.gauge (readGauge g) (read U) := rfl
  unfold ECore EX
  rw [he]
  exact tsum_congr fun i => gauge_term h i.1 (readGauge g) (read U)

private theorem flat_group {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    (h : A.RegularFamily p) (X : Finset (Link (Torus L))) :
    ECore A p.threshold X 1 = 0 := by
  have he : read (1 : Field (Torus L) (SU (n + 2))) = 1 := rfl
  simp [ECore, EX, ETerm, he, h.at_flat]

private theorem term_bound {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    {i : ℕ} {b : ℝ} (hb : p.supBounds (A.reg i).site (A.reg i).support (A.E i) b)
    (U : Config (G n) L) : ‖ETerm A p.threshold i U‖ ≤ b := by
  classical
  by_cases hh : Healthy p.threshold (A.reg i).support U
  · have hval : ‖A.E i U‖ ≤ b := hb.2 U hh [] (Nat.zero_le _) (by simp)
    unfold ETerm
    rw [norm_mul, norm_prod]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hval
    apply Finset.prod_le_one
    · exact fun _ _ => norm_nonneg _
    · intro q _
      rw [Real.norm_of_nonneg (chi_mem _).1]
      exact (chi_mem _).2
  · have hw : ∃ q : Face (Per L), ¬ Disjoint (touched q) (A.reg i).support ∧
        p.threshold < (G n).chord (faceValue U q) := by
      unfold Healthy at hh
      rw [Finset.disjoint_left] at hh
      push Not at hh
      obtain ⟨x, hx, hflag⟩ := hh
      obtain ⟨q, hq, ht⟩ := (flags_spec p.threshold U x).mp hflag
      exact ⟨q, fun hd => Finset.disjoint_left.mp hd hq hx, ht⟩
    obtain ⟨q, hq, ht⟩ := hw
    have hc : chi ((G n).chord (faceValue U q) ^ 2 / p.threshold ^ 2) = 0 := by
      apply chi_of_ge
      rw [le_div_iff₀ (sq_pos_of_pos p.threshold_pos)]
      nlinarith only [p.threshold_pos, ht,
        mul_pos (sub_pos.mpr ht) (add_pos (p.threshold_pos.trans ht) p.threshold_pos)]
    unfold ETerm
    rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩) hc, mul_zero,
      norm_zero]
    exact hb.1

private def nativeChartMap {n : ℕ} {L : ℕ+} (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) : (X → Lie (n + 2)) →L[ℝ] Directions (G n) L :=
  ContinuousLinearMap.pi fun l =>
    if h : l ∈ X then e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj ⟨l, h⟩) else 0

private theorem read_chart {n : ℕ} {L : ℕ+} (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (he : ∀ c, fromEl ((G n).lieExp c) = expSU (e c))
    (U : Field (Torus L) (SU (n + 2))) (a : X → Lie (n + 2)) :
    read (expMul (extendZero X a) U) = increment (read U) (nativeChartMap X e a) := by
  classical
  have hexp (c : (G n).Color) : (G n).lieExp c = toEl (expSU (e c)) :=
    congrArg toEl (he c)
  funext l
  change toEl (expSU (extendZero X a l) * U l) =
    (G n).lieExp (nativeChartMap X e a l) * toEl (U l)
  rw [toEl_mul, hexp]
  congr 2
  by_cases hl : l ∈ X
  · simp [nativeChartMap, extendZero, hl]
  · simp [nativeChartMap, extendZero, hl]

private theorem raw_chart_smooth {n : ℕ} {L : ℕ+} {p : BudgetPoint} {S : Support L}
    {f : Config (G n) L → ℝ} (hf : p.Regular S f) (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (he : ∀ c, fromEl ((G n).lieExp c) = expSU (e c))
    (U : Field (Torus L) (SU (n + 2))) (hU : Healthy p.threshold S (read U)) :
    ContDiffAt ℝ 6 (chart (f ∘ read) X U) 0 := by
  have hs : ContDiffAt ℝ 6 (fun v => f (increment (read U) v)) 0 :=
    (hf.smooth _ hU).of_le (show ((6 : ℕ) : WithTop ℕ∞) ≤ p.order from Nat.cast_le.mpr p.order_ge)
  have hc : chart (f ∘ read) X U =
      (fun v => f (increment (read U) v)) ∘ nativeChartMap X e := by
    funext a
    exact congrArg f (read_chart X e he U a)
  rw [hc]
  have hs' := (map_zero (nativeChartMap X e)).symm ▸ hs
  exact hs'.comp 0 (nativeChartMap X e).contDiff.contDiffAt

/-- Bound the full jet by evaluating it along repeated left increments. -/
private theorem raw_chart_bound {n : ℕ} {L : ℕ+} {p : BudgetPoint} {S : Support L}
    {f : Config (G n) L → ℝ} (hf : p.Regular S f) (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (he : ∀ c, fromEl ((G n).lieExp c) = expSU (e c))
    (U : Field (Torus L) (SU (n + 2))) (hU : Healthy p.threshold S (read U))
    (o : Lattice.Site L) {b : ℝ} (hb : p.supBounds o S f b) {j : ℕ} (hj : j ≤ 6) :
    ‖derivX (f ∘ read) X U j‖ ≤ YM.Planned.AtomRegular.polarCost j * (p.threshold⁻¹ ^ j * b) := by
  classical
  let F := chart (f ∘ read) X U
  have hs : ContDiffAt ℝ j F 0 :=
    (raw_chart_smooth hf X e he U hU).of_le (Nat.cast_le.mpr hj)
  apply YM.Planned.AtomRegular.op_polar (YM.Analysis.sym_Jet hs)
    (mul_nonneg (pow_nonneg (inv_nonneg.mpr p.threshold_pos.le) _) hb.1)
  intro x hx
  let D := nativeChartMap X e
  let v : Directions (G n) L := p.threshold • D x
  have hv : p.dirBound o v := by
    intro l
    have hD : ‖D x l‖ ≤ 1 := by
      by_cases hl : l ∈ X
      · simpa [D, nativeChartMap, hl] using (norm_le_pi_norm x ⟨l, hl⟩).trans hx
      · simp [D, nativeChartMap, hl]
    simp only [v, Pi.smul_apply, norm_smul, Real.norm_of_nonneg p.threshold_pos.le]
    exact mul_le_mul_of_nonneg_left (hD.trans (one_le_pow₀ (by simp))) p.threshold_pos.le
  have hline (r : ℝ) : F (r • (p.threshold • x)) = f (increment (read U) (r • v)) := by
    change f (read (expMul (extendZero X (r • (p.threshold • x))) U)) = _
    rw [read_chart X e he, map_smul, map_smul]
  have hb' : ‖YM.Tensor.diagonal (iteratedFDeriv ℝ j F 0) (p.threshold • x)‖ ≤ b := by
    rw [← YM.Next.Foundations.iteratedDeriv_on_line hs, funext hline,
      ← YM.Next.Foundations.leftDerivs_diag, zero_smul, YM.Work.G07.at_zero_increment]
    exact hb.2 _ hU _ (by simpa using hj.trans p.order_ge)
      (fun a ha => (List.mem_replicate.mp ha).2 ▸ hv)
  rw [YM.Tensor.homogeneous, norm_smul, Real.norm_of_nonneg (pow_nonneg p.threshold_pos.le _)] at hb'
  calc
    _ = p.threshold⁻¹ ^ j * (p.threshold ^ j * ‖YM.Tensor.diagonal
        (iteratedFDeriv ℝ j F 0) x‖) := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ p.threshold_pos.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb' (pow_nonneg (inv_nonneg.mpr p.threshold_pos.le) _)

private def faceMatrix {n : ℕ} {L : ℕ+} (q : Face (Per L))
    (M : Link (Torus L) → (G n).Mat) : (G n).Mat :=
  M (q.1, q.2.val.1) * M (q.1 + step q.2.val.1, q.2.val.2) *
    star (M (q.1 + step q.2.val.2, q.2.val.1)) * star (M (q.1, q.2.val.2))

private theorem faceMatrix_eq {n : ℕ} {L : ℕ+} (q : Face (Per L)) (U : Config (G n) L) :
    faceMatrix q ((G n).mat ∘ U) = (G n).mat (faceValue U q) := by
  let a := q.2.val.1
  let b := q.2.val.2
  have ha : q.1 + step a + step b - step a = q.1 + step b := by abel
  have hb : q.1 + step b - step b = q.1 := add_sub_cancel_right _ _
  simp [faceMatrix, faceValue, square, travel, Step.pos_read, Step.neg_read,
    mul_assoc, ← sub_eq_add_neg, ha, hb, a, b]

private theorem faceMatrix_smooth {n : ℕ} {L : ℕ+} (q : Face (Per L)) :
    ContDiff ℝ ∞ (faceMatrix (n := n) q) := by
  unfold faceMatrix
  let st : (G n).Mat ≃L[ℝ] (G n).Mat := starL' ℝ
  exact (((contDiff_apply ℝ _ _).mul (contDiff_apply ℝ _ _)).mul
    (st.contDiff.comp (contDiff_apply ℝ _ _))).mul
    (st.contDiff.comp (contDiff_apply ℝ _ _))

private theorem contDiff_matrix_increment {n : ℕ} {L : ℕ+} (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (U : Config (G n) L) :
    ContDiff ℝ ∞ (fun a => (G n).mat ∘ increment U (nativeChartMap X e a)) := by
  apply contDiff_pi.mpr
  intro l
  simp only [Function.comp_apply, increment, Gauge.mat_mul, Gauge.mat_lieExp]
  have hcolor : ContDiff ℝ ∞ ((G n).colorMat : (G n).Color → (G n).Mat) :=
    (G n).colorMat.toContinuousLinearMap.contDiff
  exact (((G n).contDiff_exp.of_le le_top).comp
    (hcolor.comp ((contDiff_apply ℝ _ l).comp (nativeChartMap X e).contDiff))).mul contDiff_const

private def cutoff {n : ℕ} {L : ℕ+} (S : Support L) (t : ℝ) (U : Config (G n) L) : ℝ := by
  classical
  exact ∏ q ∈ Finset.univ.filter (fun q : Face (Per L) => ¬ Disjoint (touched q) S),
    chi ((G n).chord (faceValue U q) ^ 2 / t ^ 2)

private theorem cutoff_smooth {n : ℕ} {L : ℕ+} (S : Support L) (t : ℝ)
    (X : Finset (Link (Torus L))) (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (U : Config (G n) L) :
    ContDiff ℝ ∞ (fun a => cutoff S t (increment U (nativeChartMap X e a))) := by
  classical
  unfold cutoff
  apply contDiff_prod
  intro q _
  apply contDiff_chi.comp
  let tr := ((Matrix.traceLinearMap (Fin (G n).repDim) ℝ ℂ).toContinuousLinearMap)
  have hc : ContDiff ℝ ∞ (fun a => (G n).mat (faceValue (increment U (nativeChartMap X e a)) q)) := by
    simp_rw [← faceMatrix_eq]
    exact (faceMatrix_smooth q).comp (contDiff_matrix_increment X e U)
  simp only [Gauge.chord_price, Gauge.price]
  exact ((contDiff_const.mul (contDiff_const.sub
    ((Complex.reCLM.contDiff.comp (tr.contDiff.comp hc)).div_const _)))).div_const _

private theorem cutoff_zero_near {n : ℕ} {L : ℕ+} {p : BudgetPoint} {S : Support L}
    (X : Finset (Link (Torus L))) (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (U : Config (G n) L) (a : X → Lie (n + 2))
    (h : ¬ Healthy p.threshold S (increment U (nativeChartMap X e a))) :
    (fun z => cutoff S p.threshold (increment U (nativeChartMap X e z))) =ᶠ[𝓝 a] 0 := by
  classical
  unfold Healthy at h
  rw [Finset.disjoint_left] at h
  push Not at h
  obtain ⟨x, hx, hflag⟩ := h
  obtain ⟨q, hq, ht⟩ := (flags_spec p.threshold _ x).mp hflag
  let c (z : X → Lie (n + 2)) := (G n).chord (faceValue (increment U (nativeChartMap X e z)) q)
  have hc : Continuous c := by
    unfold c
    apply (G n).continuous_chord.comp
    apply ((G n).continuous_mat.isClosedEmbedding (G n).mat_injective).isEmbedding.continuous_iff.mpr
    simp_rw [Function.comp_def, ← faceMatrix_eq]
    exact ((faceMatrix_smooth q).comp (contDiff_matrix_increment X e U)).continuous
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (show p.threshold < c a from ht)] with z hz
  change cutoff S p.threshold (increment U (nativeChartMap X e z)) = 0
  unfold cutoff
  have hq' : q ∈ Finset.univ.filter (fun q' => ¬ Disjoint (touched q') S) := Finset.mem_filter.mpr
    ⟨Finset.mem_univ q, fun hd => Finset.disjoint_left.mp hd hq hx⟩
  apply Finset.prod_eq_zero hq'
  apply chi_of_ge
  change p.threshold < c z at hz
  change 1 / 2 ≤ c z ^ 2 / p.threshold ^ 2
  rw [le_div_iff₀ (sq_pos_of_pos p.threshold_pos)]
  nlinarith only [p.threshold_pos, hz,
    mul_pos (sub_pos.mpr hz) (add_pos (p.threshold_pos.trans hz) p.threshold_pos)]

/-- Recenter the native exponential chart at the field corresponding to `a`. -/
private theorem raw_smooth_near {n : ℕ} {L : ℕ+} {p : BudgetPoint} {S : Support L}
    {f : Config (G n) L → ℝ} (hf : p.Regular S f) (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (U : Config (G n) L) (a : X → Lie (n + 2))
    (hU : Healthy p.threshold S (increment U (nativeChartMap X e a))) :
    ContDiffAt ℝ 6 (fun z => f (increment U (nativeChartMap X e z))) a := by
  let D := nativeChartMap X e
  let V := increment U (D a)
  let q (z : X → Lie (n + 2)) (l : Link (Torus L)) :=
    (G n).lieExp (D z l) * ((G n).lieExp (D a l))⁻¹
  have hqa (l : Link (Torus L)) : q a l = 1 := mul_inv_cancel _
  have hq (l : Link (Torus L)) : ContDiff ℝ ∞ (fun z => (G n).mat (q z l)) := by
    simp only [q, Gauge.mat_mul, Gauge.mat_lieExp]
    have hc : ContDiff ℝ ∞ ((G n).colorMat : (G n).Color → (G n).Mat) :=
      (G n).colorMat.toContinuousLinearMap.contDiff
    exact (((G n).contDiff_exp.of_le le_top).comp
      (hc.comp ((contDiff_apply ℝ _ l).comp D.contDiff))).mul contDiff_const
  let log (z : X → Lie (n + 2)) (l : Link (Torus L)) := (G n).plog ((G n).mat (q z l))
  have hza : log a = 0 := by
    ext l
    simp [log, hqa]
  have hz : ContDiffAt ℝ 6 log a := by
    apply contDiffAt_pi.mpr
    intro l
    have hp : ContDiffAt ℝ 6 (G n).plog ((G n).mat (q a l)) := by
      rw [hqa]
      simpa using (G n).plog_diff.of_le (show (6 : WithTop ℕ∞) ≤ ω from le_top)
    exact hp.comp (g := (G n).plog) a ((hq l).contDiffAt.of_le (show (6 : WithTop ℕ∞) ≤ ∞ by decide))
  have he : ∀ᶠ z in 𝓝 a, ∀ l, (G n).lieExp (log z l) = q z l := by
    rw [Filter.eventually_all]
    intro l
    have hc : Continuous (q · l) :=
      ((G n).continuous_mat.isClosedEmbedding (G n).mat_injective).isEmbedding.continuous_iff.mpr (hq l).continuous
    have hh := hc.continuousAt (x := a)
    rw [ContinuousAt, hqa] at hh
    exact hh.eventually (G n).plog_right
  have hs : ContDiffAt ℝ 6 (fun z => f (increment V z)) (log a) := by
    rw [hza]
    exact (hf.smooth _ hU).of_le (show ((6 : ℕ) : WithTop ℕ∞) ≤ p.order from Nat.cast_le.mpr p.order_ge)
  apply (hs.comp a hz).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  apply congrArg f
  funext l
  simp only [increment, hz l, q, V, D, mul_assoc, inv_mul_cancel_left]

private theorem mul_deriv_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {a : E} (hf : ContDiffAt ℝ 6 f a) (hg : ContDiff ℝ 6 g) {j : ℕ}
    (hj : j ≤ 6) :
    ‖iteratedFDeriv ℝ j (fun z => f z * g z) a‖ ≤ ∑ k ∈ Finset.range (j + 1),
      (j.choose k : ℝ) * ‖iteratedFDeriv ℝ k f a‖ * ‖iteratedFDeriv ℝ (j - k) g a‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by decide)
  obtain ⟨v, hvs, hv, hav⟩ := mem_nhds_iff.mp hs
  have hh (u : E → ℝ) (k : ℕ) :
      iteratedFDerivWithin ℝ k u v a = iteratedFDeriv ℝ k u a :=
    iteratedFDerivWithin_of_isOpen k hv hav
  simpa only [hh] using
    norm_iteratedFDerivWithin_mul_le (hfs.mono hvs) hg.contDiffOn hv.uniqueDiffOn hav
      (show (j : WithTop ℕ∞) ≤ 6 from Nat.cast_le.mpr hj)

private theorem local_cutoff_bounds {n : ℕ} {L : ℕ+} (t : ℝ)
    (X : Finset (Link (Torus L))) (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (U : Config (G n) L) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : Support L) (j : ℕ), j ≤ 6 →
      ∀ a ∈ Metric.closedBall (0 : X → Lie (n + 2)) r,
        ‖iteratedFDeriv ℝ j (fun z => cutoff S t (increment U (nativeChartMap X e z))) a‖ ≤ B := by
  classical
  have hb (S : Support L) (j : Fin 7) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ a ∈ Metric.closedBall (0 : X → Lie (n + 2)) r,
        ‖iteratedFDeriv ℝ (j : ℕ) (fun z => cutoff S t
          (increment U (nativeChartMap X e z))) a‖ ≤ B := by
    have hc := ((cutoff_smooth S t X e U).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr (show ((j : ℕ) : ℕ∞) ≤ ⊤ from le_top))).norm
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : X → Lie (n + 2)) r).bddAbove_image hc.continuousOn
    exact ⟨max B 0, le_max_right .., fun a ha =>
      (hB (Set.mem_image_of_mem _ ha)).trans (le_max_left ..)⟩
  choose B hB hb using fun s : Support L × Fin 7 => hb s.1 s.2
  refine ⟨∑ s, B s, Finset.sum_nonneg fun s _ => hB s, ?_⟩
  intro S j hj a ha
  let s : Support L × Fin 7 := (S, ⟨j, by omega⟩)
  exact (hb s a ha).trans (Finset.single_le_sum (fun s _ => hB s) (Finset.mem_univ s))

private theorem series_on_ball {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ι → E → ℝ} {j : ℕ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ i, ContDiff ℝ j (g i)) {v : ℕ → ι → ℝ}
    (hv : ∀ k ≤ j, Summable (v k))
    (hb : ∀ k ≤ j, ∀ i x, x ∈ Metric.ball (0 : E) r →
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ v k i) :
    ContDiffAt ℝ j (fun x => ∑' i, g i x) 0 ∧
      iteratedFDeriv ℝ j (fun x => ∑' i, g i x) 0 = ∑' i, iteratedFDeriv ℝ j (g i) 0 := by
  let s := Metric.ball (0 : E) r
  let G := fun x => ∑' i, g i x
  let D := fun (k : ℕ) (x : E) => ∑' i, iteratedFDeriv ℝ k (g i) x
  have hs : IsOpen s := Metric.isOpen_ball
  have h0 : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hd (k : ℕ) (hk : k < j) (x : E) (hx : x ∈ s) :
      HasFDerivAt (D k) (∑' i, fderiv ℝ (iteratedFDeriv ℝ k (g i)) x) x := by
    have hbound (i : ι) (y : E) (hy : y ∈ s) :
        ‖fderiv ℝ (iteratedFDeriv ℝ k (g i)) y‖ ≤ v (k + 1) i := by
      simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        LinearIsometryEquiv.norm_map] using hb (k + 1) hk i y hy
    exact hasFDerivAt_tsum_of_isPreconnected (hv (k + 1) hk) hs
      (convex_ball (0 : E) r).isPreconnected
      (fun i y _ => ((hg i).differentiable_iteratedFDeriv (Nat.cast_lt.mpr hk)).differentiableAt.hasFDerivAt)
      hbound h0 (.of_norm_bounded (hv k hk.le) fun i => hb k hk.le i 0 h0) hx
  have he (k : ℕ) (hk : k ≤ j) : EqOn (iteratedFDeriv ℝ k G) (D k) s := by
    induction k with
    | zero =>
      intro x _
      simp only [G, D, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro x hx
      have hh := (hd k hk x hx).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, ih (Nat.le_of_succ_le hk)⟩)
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hh.fderiv, D]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).symm.toContinuousLinearEquiv.map_tsum
  refine ⟨?_, he j le_rfl h0⟩
  apply ContDiffOn.contDiffAt _ (hs.mem_nhds h0)
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn hs.uniqueDiffOn]
  constructor
  · intro k hk
    refine (continuousOn_tsum (fun i => ((hg i).continuous_iteratedFDeriv (Nat.cast_le.mpr hk)).continuousOn)
      (hv k hk) (hb k hk)).congr ?_
    exact (iteratedFDerivWithin_of_isOpen k hs).trans (he k hk)
  · intro k hk
    have hD : DifferentiableOn ℝ (D k) s :=
      fun x hx => (hd k hk x hx).differentiableAt.differentiableWithinAt
    apply hD.congr
    exact (iteratedFDerivWithin_of_isOpen k hs).trans (he k hk.le)


private theorem smooth_term_chart {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    (h : A.RegularFamily p) (i : ℕ) (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (he : ∀ c, fromEl ((G n).lieExp c) = expSU (e c))
    (U : Field (Torus L) (SU (n + 2))) :
    ContDiff ℝ 6 (chart (ETerm A p.threshold i ∘ read) X U) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  let V := read U
  let D := nativeChartMap X e
  have ht : chart (ETerm A p.threshold i ∘ read) X U =
      (fun z => A.E i (increment V (D z)) * cutoff (A.reg i).support p.threshold (increment V (D z))) := by
    funext z
    change ETerm A p.threshold i (read (expMul (extendZero X z) U)) = _
    rw [read_chart X e he U z]
    rfl
  rw [ht]
  by_cases hh : Healthy p.threshold (A.reg i).support (increment V (D a))
  · exact (raw_smooth_near (h.smooth i) X e V a hh).mul
      ((cutoff_smooth _ _ X e V).contDiffAt.of_le (by decide))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [cutoff_zero_near X e V a hh] with z hz
    exact mul_eq_zero_of_right _ hz

private theorem raw_bounds_on_ball (hchart : T10_0.Stmt) {n : ℕ} {L : ℕ+}
    (p : BudgetPoint) (X : Finset (Link (Torus L))) (U : Field (Torus L) (SU (n + 2)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (he : ∀ c, fromEl ((G n).lieExp c) = expSU (e c)) :
    ∃ (r : ℝ) (M : ℕ → ℝ), 0 < r ∧ (∀ j, 0 ≤ M j) ∧
      ∀ {S : Support L} {f : Config (G n) L → ℝ} (_ : p.Regular S f)
        {o : Lattice.Site L} {b : ℝ}, p.supBounds o S f b →
        ∀ j ≤ 6, ∀ a ∈ Metric.ball (0 : X → Lie (n + 2)) r,
          Healthy p.threshold S (read (expMul (extendZero X a) U)) →
            ‖iteratedFDeriv ℝ j (chart (f ∘ read) X U) a‖ ≤ M j * b := by
  classical
  choose r hr K hK using fun j => hchart (n + 2) j (by omega)
  let d := (Finset.univ : Finset (Fin 7)).inf' Finset.univ_nonempty fun j => r j
  let c (j : ℕ) := YM.Planned.AtomRegular.polarCost j * p.threshold⁻¹ ^ j
  have hc j : 0 ≤ c j := mul_nonneg
    (zero_le_one.trans (YM.Planned.AtomRegular.polar_one j))
    (pow_nonneg (inv_nonneg.mpr p.threshold_pos.le) _)
  let M (j : ℕ) := max (K j) 0 * ∑ k ∈ Finset.range (j + 1), c k
  refine ⟨d, M, (by obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin 7 => r k); change 0 < (Finset.univ : Finset (Fin 7)).inf' Finset.univ_nonempty (fun k => r k); rw [hk]; exact hr k),
    fun j => mul_nonneg (le_max_right ..) (Finset.sum_nonneg fun k _ => hc k), ?_⟩
  intro S f hf o b hb j hj a ha hh
  let V := expMul (extendZero X a) U
  have ha' : ‖a‖ ≤ r j :=
    (show ‖a‖ < d by simpa [Metric.mem_ball, dist_zero_right] using ha).le.trans
      (Finset.inf'_le _ (Finset.mem_univ (⟨j, by omega⟩ : Fin 7)))
  have hs : ContDiffAt ℝ j (chart (f ∘ read) X V) 0 :=
    (raw_chart_smooth hf X e he V hh).of_le (Nat.cast_le.mpr hj)
  apply (hK j X (f ∘ read) U a ha' hs).trans
  have hnon : 0 ≤ ∑ k ∈ Finset.range (j + 1), ‖derivX (f ∘ read) X V k‖ :=
    Finset.sum_nonneg fun k _ => norm_nonneg (derivX (f ∘ read) X V k)
  refine (mul_le_mul_of_nonneg_right (le_max_left (K j) 0) hnon).trans ?_
  unfold M
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
  apply Finset.sum_le_sum
  intro k hk
  simpa only [c, mul_assoc] using
    raw_chart_bound hf X e he V hh o hb ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hj)

private theorem cutoff_deriv_bound {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    (h : A.RegularFamily p) (i : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (X : Finset (Link (Torus L))) (U : Field (Torus L) (SU (n + 2)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (he : ∀ c, fromEl ((G n).lieExp c) = expSU (e c))
    (a : X → Lie (n + 2)) {k : ℕ} (hk6 : k ≤ 6) {M : ℕ → ℝ} (hM : ∀ m, 0 ≤ M m)
    {B : ℝ} (hB : 0 ≤ B)
    (hraw : ∀ m ≤ 6, Healthy p.threshold (A.reg i).support (read (expMul (extendZero X a) U)) →
      ‖iteratedFDeriv ℝ m (chart (A.E i ∘ read) X U) a‖ ≤ M m * b)
    (hcut : ∀ m ≤ 6, ‖iteratedFDeriv ℝ m (fun z => cutoff (A.reg i).support p.threshold
      (increment (read U) (nativeChartMap X e z))) a‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (chart (ETerm A p.threshold i ∘ read) X U) a‖ ≤
      (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * M m * B) * b := by
  let raw := chart (A.E i ∘ read) X U
  let cut z := cutoff (A.reg i).support p.threshold (increment (read U) (nativeChartMap X e z))
  have hg' : chart (ETerm A p.threshold i ∘ read) X U = fun z => raw z * cut z := by
    funext z
    change ETerm A p.threshold i (read (expMul (extendZero X z) U)) = _
    unfold raw chart cut
    simp only [Function.comp_apply]
    rw [read_chart X e he U z]
    rfl
  by_cases hh : Healthy p.threshold (A.reg i).support (read (expMul (extendZero X a) U))
  · have hh' := hh
    rw [read_chart X e he U a] at hh'
    have hdiff : ContDiffAt ℝ 6 raw a := by
      have h := raw_smooth_near (h.smooth i) X e (read U) a hh'
      convert h using 1
      funext z
      exact congrArg (A.E i) (read_chart X e he U z)
    rw [hg']
    apply (mul_deriv_bound hdiff ((cutoff_smooth _ _ X e _).of_le (by decide)) hk6).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m hm
    have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have h₁ := hraw m (hm'.trans hk6) hh
    have h₂ := hcut (k - m) ((Nat.sub_le ..).trans hk6)
    calc
      _ ≤ (k.choose m : ℝ) * (M m * b) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (norm_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg (hM m) hb))
      _ = _ := by ring
  · rw [read_chart X e he U a] at hh
    have hz : chart (ETerm A p.threshold i ∘ read) X U =ᶠ[𝓝 a] 0 := by
      rw [hg']
      filter_upwards [cutoff_zero_near X e (read U) a hh] with z hz
      exact mul_eq_zero_of_right _ hz
    rw [(hz.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    change ‖iteratedFDeriv ℝ k (fun _ : X → Lie (n + 2) => (0 : ℝ)) a‖ ≤ _
    rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg
      (mul_nonneg (by positivity) (hM m)) hB) hb

private theorem grouped_series (hchart : T10_0.Stmt) {n : ℕ} {L : ℕ+} {p : BudgetPoint}
    {A : Activities (G n) L} (h : A.RegularFamily p) {b : ℕ → ℝ} (hb : Summable b)
    (hb' : ∀ i, p.supBounds (A.reg i).site (A.reg i).support (A.E i) (b i))
    (X : Finset (Link (Torus L))) (U : Field (Torus L) (SU (n + 2)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (he : ∀ c, fromEl ((G n).lieExp c) = expSU (e c)) (j : ℕ) (hj : j ≤ 6) :
    ContDiffAt ℝ j (chart (ECore A p.threshold X) X U) 0 ∧
      HasSum (fun i : {i : ℕ // enlarge (A.reg i).support = X} =>
        derivX (ETerm A p.threshold i.1 ∘ read) X U j)
        (derivX (ECore A p.threshold X) X U j) := by
  classical
  obtain ⟨r, M, hr, hM, hraw⟩ := raw_bounds_on_ball hchart p X U e he
  obtain ⟨B, hB, hcut⟩ := local_cutoff_bounds p.threshold X e (read U) r
  let C (k : ℕ) := ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * M m * B
  let I := {i : ℕ // enlarge (A.reg i).support = X}
  let g (i : I) := chart (ETerm A p.threshold i.1 ∘ read) X U
  have hg (i : I) : ContDiff ℝ j (g i) :=
    (smooth_term_chart h i.1 X e he U).of_le (Nat.cast_le.mpr hj)
  have hbs : Summable (fun i : I => b i.1) :=
    hb.subtype _
  have hbound : ∀ k ≤ j, ∀ i : I, ∀ a ∈ Metric.ball (0 : X → Lie (n + 2)) r,
      ‖iteratedFDeriv ℝ k (g i) a‖ ≤ C k * b i.1 := by
    intro k hk i a ha
    have hk6 := hk.trans hj
    exact cutoff_deriv_bound h i.1 (hb' i.1).1 X U e he a hk6 hM hB
      (fun m hm => hraw (h.smooth i.1) (hb' i.1) m hm a ha)
      (fun m hm => hcut (A.reg i.1).support m hm a (Metric.ball_subset_closedBall ha))

  have hsum := series_on_ball hr hg (v := fun k i => C k * b i.1)
    (fun k _ => hbs.mul_left (C k)) hbound
  refine ⟨hsum.1, ?_⟩
  have hs : Summable (fun i => iteratedFDeriv ℝ j (g i) 0) :=
    .of_norm_bounded (hbs.mul_left (C j)) fun i => hbound j le_rfl i 0 (Metric.mem_ball_self hr)
  change HasSum (fun i : I => iteratedFDeriv ℝ j (g i) 0)
    (iteratedFDeriv ℝ j (fun z => ∑' i : I, g i z) 0)
  rw [hsum.2]
  exact hs.hasSum

private theorem cutoff_pull {n : ℕ} {L : ℕ+} (S : Support L) (t : ℝ)
    (s : Signed) (x : Lattice.Site L) (U : Config (G n) L) :
    cutoff S t (pull s x U) = cutoff (S.image (affine s x)) t U := by
  classical
  have ha : Function.Injective (affine s x) :=
    fun a b h => s.act_injective (add_right_cancel h)
  let f := Face.send s x
  have hf : Function.Injective f := Face.injective_send s x
  have hsurj := Finite.injective_iff_surjective.mp hf
  unfold cutoff
  apply Finset.prod_bij (fun q _ => f q)
  · intro q hq
    have hh := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [YM.Work.H03.touched_send, Finset.disjoint_image ha]
    exact hh
  · intro q _ r _ he
    exact hf he
  · intro q hq
    obtain ⟨r, rfl⟩ := hsurj q
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hh := (Finset.mem_filter.mp hq).2
    rwa [YM.Work.H03.touched_send, Finset.disjoint_image ha] at hh
  · intro q _
    rw [Face.send_price U q s x (G n).chord (G n).chord_inv
      (fun a b => (G n).chord_conj b a)]

private theorem read_pull {n : ℕ} {L : ℕ+} (Θ : YMFlow.Sym (Torus L))
    (U : Field (Torus L) (SU (n + 2))) :
    read (Θ.pull U) =
      pull (⟨Θ.perm, Θ.flip ∘ Θ.perm⟩ : Signed) Θ.shift (read U) := by
  let s : Signed := ⟨Θ.perm, Θ.flip ∘ Θ.perm⟩
  have hbase (x : Lattice.Site L) : affine s Θ.shift x = Θ.apply x := by
    funext j
    simp [affine, s, Signed.act, YMFlow.Sym.apply, YMFlow.Sym.sgn]
  funext l
  have hi : ((posDir l.2).rotate s).dir = Θ.perm l.2 := rfl
  have hn : ((posDir l.2).rotate s).neg = Θ.flip (Θ.perm l.2) := by
    simp [Step.rotate, posDir, s]
  change toEl (Θ.pull U l) = _
  rw [pull, Step.read, Step.used, hbase, hn, hi]
  unfold YMFlow.Sym.pull YMFlow.Sym.applyLink
  cases h : Θ.flip (Θ.perm l.2) <;> simp [h, read, toEl_inv, show (unit (Θ.perm l.2) : Pt (Torus L)) = step (Θ.perm l.2) from rfl]

private theorem sum_groups {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    {b : ℕ → ℝ} (hb : Summable b)
    (hb' : ∀ i, p.supBounds (A.reg i).site (A.reg i).support (A.E i) (b i))
    (U : Field (Torus L) (SU (n + 2))) :
    ∑ X, ECore A p.threshold X U = ∑' i, ETerm A p.threshold i (read U) := by
  classical
  have hs : Summable (fun i => ETerm A p.threshold i (read U)) :=
    .of_norm_bounded hb fun i => term_bound (hb' i) (read U)
  let S (i : ℕ) := enlarge (A.reg i).support
  rw [← (hs.hasSum.tsum_fiberwise S).tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro X _
  let eqv : {i : ℕ // S i = X} ≃ (S ⁻¹' {X} : Set ℕ) :=
    Equiv.subtypeEquivRight fun _ => Set.mem_singleton_iff.symm
  exact eqv.tsum_eq (fun i => ETerm A p.threshold i.1 (read U))

private theorem sym_groups {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    (hm : ∀ s x, Nonempty (A.Moves s x)) {b : ℕ → ℝ} (hb : Summable b)
    (hb' : ∀ i, p.supBounds (A.reg i).site (A.reg i).support (A.E i) (b i)) :
    SymInv (fun U => ∑ X, ECore A p.threshold X U) := by
  intro Θ U
  dsimp only
  rw [sum_groups hb hb', sum_groups hb hb', read_pull]
  let s : Signed := ⟨Θ.perm, Θ.flip ∘ Θ.perm⟩
  obtain ⟨m⟩ := hm s Θ.shift
  calc
    _ = ∑' i, ETerm A p.threshold (m.ep i) (read U) := by
      apply tsum_congr
      intro i
      classical
      change A.E i (pull s Θ.shift (read U)) *
        cutoff (A.reg i).support p.threshold (pull s Θ.shift (read U)) =
          A.E (m.ep i) (read U) * cutoff (A.reg (m.ep i)).support p.threshold (read U)
      rw [m.valuesE, m.reg_support, cutoff_pull]
    _ = _ := m.ep.tsum_eq (fun i => ETerm A p.threshold i (read U))

private theorem abs_cast_le_one {L : ℕ+} {z : ℤ} (hz : z.natAbs ≤ 1) :
    ((z : Torus L).valMinAbs).natAbs ≤ 1 := by
  by_cases hL : (L : ℕ) ≤ 1
  · have he : (L : ℕ) = 1 := by have := L.pos; omega
    change ((z : ZMod (L : ℕ)).valMinAbs).natAbs ≤ 1
    rw [he]
    simp [Subsingleton.elim (z : ZMod 1) 0]
  · exact (ZMod.natAbs_min_of_le_div_two (L : ℕ) (z : Torus L).valMinAbs z (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)).trans hz

private theorem face_coord {L : ℕ+} (q : Face (Per L)) {x : Lattice.Site L}
    (hx : x ∈ touched q) (k : Axis) : x k = q.1 k ∨ x k = q.1 k + 1 := by
  rw [YM.WilsonStartup.four_visit] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  have hn := q.2.property.ne
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · by_cases h : k = q.2.val.1 <;> simp [step_apply, h]
  · by_cases hi : k = q.2.val.1
    · subst k
      simp [step_apply, hn]
    · by_cases hj : k = q.2.val.2
      · subst k
        simp [step_apply, hn.symm]
      · simp [step_apply, hi, hj]
  · by_cases h : k = q.2.val.2 <;> simp [step_apply, h]

private theorem face_separation {L : ℕ+} (q : Face (Per L)) {x y : Lattice.Site L}
    (hx : x ∈ touched q) (hy : y ∈ touched q) : separation x y ≤ 1 := by
  unfold separation YM.Lattice.pdist
  apply Finset.sup_le
  intro k _
  change (ZMod.valMinAbs (x k - y k)).natAbs ≤ 1
  have hp := abs_cast_le_one (L := L) (z := 1) (by decide)
  rcases face_coord q hx k with h | h <;> rcases face_coord q hy k with h' | h' <;>
    simp [h, h', add_sub_cancel_left, show q.1 k - (q.1 k + 1) = -1 by abel] <;> simpa using hp

private theorem mem_enlarge {L : ℕ+} {S : Support L} {l : Link (Torus L)}
    (h₁ : ∃ x ∈ S, separation l.1 x ≤ 1)
    (h₂ : ∃ x ∈ S, separation (l.1 + step l.2) x ≤ 1) :
    l ∈ enlarge S :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩

private theorem local_term {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    (h : A.RegularFamily p) (i : ℕ) :
    YMFlow.DependsOn (ETerm A p.threshold i ∘ read) (enlarge (A.reg i).support : Set (Link (Torus L))) := by
  classical
  intro U V huv
  let S := (A.reg i).support
  have hraw : A.E i (read U) = A.E i (read V) := by
    apply (h.smooth i).sites
    intro l hl ht
    apply congrArg toEl
    exact huv l (mem_enlarge ⟨l.1, hl, by simp⟩ ⟨l.1 + step l.2, ht, by simp⟩)
  change ETerm A p.threshold i (read U) = ETerm A p.threshold i (read V)
  unfold ETerm
  rw [hraw]
  apply congrArg (fun x : ℝ => A.E i (read V) * x)
  apply Finset.prod_congr rfl
  intro q hq
  have hd : ¬ Disjoint (touched q) S := (Finset.mem_filter.mp hq).2
  obtain ⟨y, hy, hyS⟩ := Finset.not_disjoint_iff.mp hd
  have hface : faceValue (read U) q = faceValue (read V) q := by
    apply travel_local
    intro l hl ht
    apply congrArg toEl
    exact huv l (mem_enlarge ⟨y, hyS, face_separation q (List.mem_toFinset.mpr hl) hy⟩
      ⟨y, hyS, face_separation q (List.mem_toFinset.mpr ht) hy⟩)
  rw [hface]

private theorem local_group {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    (h : A.RegularFamily p) (X : Finset (Link (Torus L))) :
    YMFlow.DependsOn (ECore A p.threshold X) (X : Set (Link (Torus L))) := by
  intro U V huv
  exact tsum_congr fun i => local_term h i.1 U V (by simpa only [i.property] using huv)

private theorem separation_le_diam {L : ℕ+} {X : Finset (Link (Torus L))}
    {a b : Link (Torus L)} (ha : a ∈ X) (hb : b ∈ X) :
    separation a.1 b.1 ≤ sdiam X := by
  exact Finset.le_sup (s := X ×ˢ X) (b := (a, b))
    (f := fun es : Link (Torus L) × Link (Torus L) => ldist es.1 es.2)
    (Finset.mem_product.mpr ⟨ha, hb⟩)

private theorem support_base {L : ℕ+} {S : Support L} {x : Lattice.Site L} (hx : x ∈ S)
    (k : Axis) : (x, k) ∈ enlarge S :=
  mem_enlarge ⟨x, hx, by simp⟩
    ⟨x, hx, (separation_comm _ _).trans_le (YM.Work.E01.sep_step_le x k)⟩

private theorem abs_lift_add {L : ℕ+} {x : Lattice.Site L} {k : Axis}
    (δ : ℤ) (hδ : δ.natAbs ≤ 1) (j : Axis) (hjk : j ≠ k) :
    separation (x + (δ : Torus L) • step k + step j) x ≤ 1 := by
  unfold separation YM.Lattice.pdist
  apply Finset.sup_le
  intro l _
  change (ZMod.valMinAbs ((x l + (δ : Torus L) * step k l + step j l) - x l)).natAbs ≤ 1
  rw [show (x l + (δ : Torus L) * step k l + step j l) - x l =
    (δ : Torus L) * step k l + step j l by abel]
  by_cases hl : l = k
  · subst l
    simpa [step_apply, Ne.symm hjk] using abs_cast_le_one (L := L) hδ
  · by_cases hj : l = j
    · subst l
      simpa [step_apply, hjk] using abs_cast_le_one (L := L) (z := 1) (by decide)
    · simp [step_apply, hl, hj]

/-- At equality an outward step gives a base outside the allowed diameter. -/
private theorem nonwrapping_of_diam {L : ℕ+} (S : Support L) (o : Lattice.Site L)
    (ho : o ∈ S) (hd : 10 * sdiam (enlarge S) ≤ (L : ℕ)) : Nonwrapping S o := by
  intro x hx
  have hb : separation x o ≤ sdiam (enlarge S) :=
    separation_le_diam (support_base hx 0) (support_base ho 0)
  by_contra! h
  have he : 10 * separation x o = (L : ℕ) := by omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset Axis) Finset.univ_nonempty (fun i => (lift (x - o) i).natAbs)
  let a := lift (x - o) k
  have ha : separation x o = a.natAbs := hk
  let δ : ℤ := if 0 ≤ a then 1 else -1
  have hδ : δ.natAbs ≤ 1 := by unfold δ; split <;> decide
  have hmore : (a + δ).natAbs = a.natAbs + 1 := by
    unfold δ
    split <;> omega
  obtain ⟨j, hj⟩ := exists_ne k
  let z := x + (δ : Torus L) • step k
  have hz : (z, j) ∈ enlarge S := by
    refine mem_enlarge ⟨x, hx, ?_⟩ ⟨x, hx, abs_lift_add δ hδ j hj⟩
    unfold z separation YM.Lattice.pdist
    apply Finset.sup_le
    intro l _
    change (ZMod.valMinAbs ((x l + (δ : Torus L) * step k l) - x l)).natAbs ≤ 1
    rw [add_comm, add_sub_cancel_right]
    by_cases hl : l = k <;> simp [step_apply, hl, abs_cast_le_one (L := L) hδ]
  have hcoord : lift (z - o) k = a + δ := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    constructor
    · simp only [Int.cast_add, a, lift, ZMod.coe_valMinAbs]
      change (x k + (δ : Torus L) * step k k) - o k = (x k - o k) + (δ : Torus L)
      rw [step_apply, if_pos rfl, mul_one]
      abel
    · change -(L : ℤ) < (a + δ) * 2 ∧ (a + δ) * 2 ≤ (L : ℤ)
      have hL := L.pos
      rw [ha] at he
      omega
  have hle : (lift (z - o) k).natAbs ≤ sdiam (enlarge S) :=
    (component_le (z - o) k).trans (separation_le_diam hz (support_base ho 0))
  rw [hcoord, hmore] at hle
  omega

private theorem lift_translation {L : ℕ+} {X : Finset (Link (Torus L))}
    (hd : 10 * sdiam X ≤ (L : ℕ)) {x o a : Link (Torus L)}
    (hx : x ∈ X) (ho : o ∈ X) (ha : a ∈ X) (k : Axis) :
    lift (x.1 - a.1) k = lift (x.1 - o.1) k + lift (o.1 - a.1) k := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  constructor
  · simp only [lift, Int.cast_add, ZMod.coe_valMinAbs, Pi.sub_apply, sub_add_sub_cancel]
  · have hb := (component_le (x.1 - o.1) k).trans (separation_le_diam hx ho)
    have hc := (component_le (o.1 - a.1) k).trans (separation_le_diam ho ha)
    have hL := L.pos
    change -(L : ℤ) < (lift (x.1 - o.1) k + lift (o.1 - a.1) k) * 2 ∧
      (lift (x.1 - o.1) k + lift (o.1 - a.1) k) * 2 ≤ (L : ℤ)
    omega

private theorem extend_affine {n : ℕ} {L : ℕ+} {S : Support L}
    (o : Lattice.Site L) (ho : o ∈ S) (hd : 10 * sdiam (enlarge S) ≤ (L : ℕ))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (a : Link (Torus L)) (ha : a ∈ enlarge S) (u : enlarge S → Lie (n + 2))
    (hu : IsAffineLift a u) :
    ∃ v : Directions (G n) L, IsAffineDirection o v ∧
      ∀ l : Link (Torus L), l.1 ∈ S → v l = nativeChartMap (enlarge S) e u l := by
  classical
  obtain ⟨v, w, hw⟩ := hu
  let v' (j : Axis) := e.symm (v j + ∑ k, (lift (o - a.1) k : ℝ) • w j k)
  let w' (j k : Axis) := e.symm (w j k)
  let d (l : Link (Torus L)) := v' l.2 + ∑ k, (lift (l.1 - o) k : ℝ) • w' l.2 k
  refine ⟨d, ⟨v', w', ?_⟩, ?_⟩
  · intro l
    simp only [d, Int.cast_smul_eq_zsmul]
  · intro l hl
    have hl' : l ∈ enlarge S := support_base hl l.2
    have ht (k : Axis) : (liftNear a l).1 k = lift (l.1 - o) k + lift (o - a.1) k :=
      lift_translation hd hl' (support_base ho 0) ha k
    have hval := congrArg e.symm (hw ⟨l, hl'⟩)
    simp only [ht, Int.cast_add, add_smul, Finset.sum_add_distrib, map_add, map_sum, map_smul] at hval
    have hmap : nativeChartMap (enlarge S) e u l = e.symm (u ⟨l, hl'⟩) := by
      simp only [nativeChartMap, ContinuousLinearMap.pi_apply, dif_pos hl',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
    rw [hmap, hval]
    simp only [d, v', w', map_add, map_sum, map_smul]
    abel

private theorem cutoff_one_near {n : ℕ} {L : ℕ+} (S : Support L) (t : ℝ)
    (X : Finset (Link (Torus L))) (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) :
    (fun z => cutoff S t (increment 1 (nativeChartMap X e z))) =ᶠ[𝓝 0] 1 := by
  classical
  have hball : ∀ᶠ z : X → Lie (n + 2) in 𝓝 0, ∀ q : Face (Per L),
      (G n).chord (faceValue (increment 1 (nativeChartMap X e z)) q) ^ 2 / t ^ 2 ≤ 1 / 4 := by
    rw [Filter.eventually_all]
    intro q
    let f (z : X → Lie (n + 2)) :=
      (G n).chord (faceValue (increment 1 (nativeChartMap X e z)) q) ^ 2 / t ^ 2
    have hc : Continuous f := by
      unfold f
      refine Continuous.div_const (Continuous.pow ((G n).continuous_chord.comp ?_) _) _
      apply ((G n).continuous_mat.isClosedEmbedding (G n).mat_injective).isEmbedding.continuous_iff.mpr
      simp_rw [Function.comp_def, ← faceMatrix_eq]
      exact ((faceMatrix_smooth q).comp (contDiff_matrix_increment X e 1)).continuous
    have h0 : f 0 < 1 / 4 := by
      simp [f, YM.Work.G07.at_zero_increment, faceValue, square, travel]
    have hp : ∀ᶠ z in 𝓝 0, f z < 1 / 4 := (isOpen_lt hc continuous_const).mem_nhds h0
    exact hp.mono fun _ hz => hz.le
  filter_upwards [hball] with z hz
  change cutoff S t (increment 1 (nativeChartMap X e z)) = 1
  unfold cutoff
  exact Finset.prod_eq_one fun q _ => chi_of_le (hz q)

private theorem local_hessian {n : ℕ} {L : ℕ+} {S : Support L}
    (f : Config (G n) L → ℝ) (hf : LocalOn (S : Set (Lattice.Site L)) f)
    (hs : ContDiffAt ℝ 2 (fun u => f (increment 1 u)) 0)
    (a b c d : Directions (G n) L)
    (ha : ∀ l : Link (Torus L), l.1 ∈ S → l.1 + step l.2 ∈ S → a l = c l)
    (hb : ∀ l : Link (Torus L), l.1 ∈ S → l.1 + step l.2 ∈ S → b l = d l) :
    logHessian f a b = logHessian f c d := by
  classical
  let P : Directions (G n) L →L[ℝ] Directions (G n) L := ContinuousLinearMap.pi fun l =>
    if l.1 ∈ S ∧ l.1 + step l.2 ∈ S then ContinuousLinearMap.proj l else 0
  have hP (z : Directions (G n) L) (l : Link (Torus L)) (h₁ : l.1 ∈ S)
      (h₂ : l.1 + step l.2 ∈ S) : P z l = z l := by simp [P, h₁, h₂]
  let F (u : Directions (G n) L) := f (increment 1 u)
  have he : F ∘ P = F := by
    funext z
    apply hf
    intro l hl ht
    change (G n).lieExp (P z l) * 1 = (G n).lieExp (z l) * 1
    rw [hP z l hl ht]
  have hp := YM.Next.Foundations.jets_linear P hs
  rw [he] at hp
  have hPa : P a = P c := by
    funext l
    by_cases h : l.1 ∈ S ∧ l.1 + step l.2 ∈ S
    · simp [P, h, ha l h.1 h.2]
    · simp [P, h]
  have hPb : P b = P d := by
    funext l
    by_cases h : l.1 ∈ S ∧ l.1 + step l.2 ∈ S
    · simp [P, h, hb l h.1 h.2]
    · simp [P, h]
  change iteratedFDeriv ℝ 2 F 0 ![a, b] = iteratedFDeriv ℝ 2 F 0 ![c, d]
  rw [hp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext k
  fin_cases k <;> simp [hPa, hPb]

private theorem term_hessian {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L}
    (h : A.RegularFamily p) (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (he : ∀ c, fromEl ((G n).lieExp c) = expSU (e c)) (i : ℕ)
    (hd : 10 * sdiam (enlarge (A.reg i).support) ≤ (L : ℕ))
    (a : Link (Torus L)) (ha : a ∈ enlarge (A.reg i).support)
    (u v : enlarge (A.reg i).support → Lie (n + 2)) (hu : IsAffineLift a u) (hv : IsAffineLift a v) :
    derivX (ETerm A p.threshold i ∘ read) (enlarge (A.reg i).support) 1 2 ![u, v] = 0 := by
  let S := (A.reg i).support
  let X := enlarge S
  let o := (A.reg i).site
  let D := nativeChartMap X e
  let F (z : Directions (G n) L) := A.E i (increment 1 z)
  have hc : chart (ETerm A p.threshold i ∘ read) X 1 =ᶠ[𝓝 0] F ∘ D := by
    filter_upwards [cutoff_one_near S p.threshold X e] with z hz
    change ETerm A p.threshold i (read (expMul (extendZero X z) 1)) = _
    rw [read_chart X e he 1 z]
    change F (D z) * cutoff S p.threshold (increment 1 (D z)) = F (D z)
    rw [hz, Pi.one_apply, mul_one]
  have hs : ContDiffAt ℝ 2 F 0 :=
    ((h.smooth i).smooth 1 (YM.Next.Foundations.one_healthy S _ p.threshold_pos.le)).of_le
      (Nat.cast_le.mpr ((by decide : 2 ≤ 6).trans p.order_ge))
  obtain ⟨u', hru, hxu⟩ := extend_affine o (A.reg i).anchor hd e a ha u hu
  obtain ⟨v', hrv, hxv⟩ := extend_affine o (A.reg i).anchor hd e a ha v hv
  unfold derivX
  rw [(hc.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds, YM.Next.Foundations.jets_linear D hs,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hvec : (fun k : Fin 2 => D (![u, v] k)) = ![D u, D v] := by
    funext k
    fin_cases k <;> rfl
  rw [hvec]
  change logHessian (A.E i) (D u) (D v) = 0
  rw [local_hessian (A.E i) (h.smooth i).sites hs (D u) (D v) u' v'
    (fun l hl _ => (hxu l hl).symm) (fun l hl _ => (hxv l hl).symm)]
  exact h.vanish i (nonwrapping_of_diam S o (A.reg i).anchor hd) u' v' hru hrv

theorem proof (n : ℕ) (h0c : T0c.Stmt) (hchart : T10_0.Stmt) : T10_3a.Stmt n := by
  classical
  obtain ⟨e, _, he⟩ := h0c n
  intro p _ b
  refine ⟨0, ?_⟩
  intro F _ nn v i u w h
  dsimp only
  let cert := h.lives.valid.labels
  obtain ⟨bnd, hb, hb'⟩ := Activities.E_total cert.boundE
  have hg (X : Finset (Link (Torus ((F.levels nn).S.side i v)))) :=
    gauge_group cert.regular X
  refine ⟨⟨?_, sym_groups cert.moves hb hb'⟩, hg, local_group cert.regular, ?_,
    flat_group cert.regular, ?_⟩
  · intro g U
    exact Finset.sum_congr rfl fun X _ => hg X g U
  · intro X U
    exact (grouped_series hchart cert.regular hb hb' X U e he 6 le_rfl).1
  · intro X hd a ha U V hU hV
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => X → Lie (n + 2)) ℝ ![U, V]
    have hs := ((grouped_series hchart cert.regular hb hb' X 1 e he 2 (by decide)).2).mapL ev
    have hz (j : {j : ℕ // enlarge (u.activities.reg j).support = X}) :
        derivX (ETerm u.activities u.p.threshold j.1 ∘ read) X 1 2 ![U, V] = 0 := by
      have hj := j.property
      generalize hidx : j.1 = k at hj ⊢
      subst X
      exact term_hessian cert.regular e he k hd a ha U V hU hV
    have hev : (fun j : {j : ℕ // enlarge (u.activities.reg j).support = X} =>
        ev (derivX (ETerm u.activities u.p.threshold j.1 ∘ read) X 1 2)) = 0 := by
      funext j
      exact hz j
    rw [hev] at hs
    exact hs.unique hasSum_zero

end Bridge.T10_3a
