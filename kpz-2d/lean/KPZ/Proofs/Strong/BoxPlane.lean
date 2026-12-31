module

public import KPZ.Statements.Strong.BoxPlane
import KPZ.Proofs.Foundations.CellCoupling
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec10.Boxes
import KPZ.Proofs.Strong.BoxPlaneSteps
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.TorusPlane
import KPZ.Proofs.Strong.TorusPlaneGain
import KPZ.Proofs.Strong.Units

/-!
# Paper 2, Corollary 7.3: all ends at once, on the plane

The proof of `c.box.plane` (`paper-strong/sections/07-measurements.tex:196–204`).

* Finitely many ends (`box_finite`). Fix `z₁, …, z_N` and a truncation level `M`. For a large
  side `l`, couple the plane and the torus noises (`Foundations.CellCoupling`). Off a bad event of
  probability `≤ Nε` the gains of the plane and of the torus at the `N` ends are `ε`-close
  (`torusPlaneGain`), so the truncated maximum of the quotients of the plane is at most the
  supremum `X` of the torus plus `ε`; and `‖X‖_p ≤ C A(t)` by Lemma 7.2 (`periodicBoxBounds`). The
  law of the maximum is the same for every white noise (`TwoEndedLaw`). With `ε` small this gives
  `E[min(max_i Y_i, M)^p] ≤ (3 C A(t))^p`. (The paper lets `ε → 0` and keeps `C`; the factor `3`
  avoids the limit. Since the constant of Lemma 7.2 may be enlarged, "with the constant `C(p,α)` of
  Lemma 7.2" is then true of `3C`.)
* All ends (`boxPlaneWindow`). The quotient is continuous in the ends at every sample point
  (`Foundations.TwoEndedConvex`), so the supremum over all ends is the supremum over a dense
  sequence, the increasing limit of the truncated finite maxima; monotone convergence.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Strong

/-- **Corollary 7.3 for finitely many ends, truncated.** The torus bound is the hypothesis
`hbox`, with the normalisers `r, c, B` as numbers. -/
theorem box_finite (η : Mollifier) {d v s t r c α p B K : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hd1 : d ≤ 1) (ht : 2 ≤ t) (hα : 0 < α) (hp : 1 ≤ p) (hB : 0 < B)
    (hbox : ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ →
      ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
        (ξt : NoiseSpace l → Ω₁ → ℝ), IsRegularWhiteNoise l ξt P₁ → K * r ≤ l.toReal →
        AEStronglyMeasurable (fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
          (|twoEndedHeight η d v ξt s (s + t) (r • x) (r • y) ω - c| /
            (1 + ‖x‖ + ‖y‖) ^ α)) P₁ ∧
        eLpNorm (fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
          (|twoEndedHeight η d v ξt s (s + t) (r • x) (r • y) ω - c| /
            (1 + ‖x‖ + ‖y‖) ^ α)) (ENNReal.ofReal p) P₁ ≤ ENNReal.ofReal B)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (N : ℕ) (z : Fin N → Plane × Plane) (M : ℕ) :
    ∫⁻ ω, (min (⨆ i, ENNReal.ofReal
      (|twoEndedHeight η d v ξ s (s + t) (r • (z i).1) (r • (z i).2) ω - c| /
        (1 + ‖(z i).1‖ + ‖(z i).2‖) ^ α)) (M : ℝ≥0∞)) ^ p ∂P ≤
      ENNReal.ofReal (3 * B) ^ p := by
  have hp0 : 0 < p := by linarith
  have hst : s + 2 ≤ s + t := by linarith
  set ε := min B (B ^ p / ((M : ℝ) ^ p * N + 1))
  have hMN : 0 ≤ (M : ℝ) ^ p * N := by positivity
  have hε : 0 < ε := lt_min hB (by positivity)
  have hgain := fun i : Fin N => torusPlaneGain η d v hd hv s (s + t) hst (r • (z i).1)
    (r • (z i).2) ε hε
  choose L hL using hgain
  set L' := max (max 8 (K * r)) (max 1 (∑ i, |L i|))
  have hL'1 : 1 ≤ L' := (le_max_left _ _).trans (le_max_right _ _)
  set l := ENNReal.ofReal L'
  have hlt : l < ⊤ := ENNReal.ofReal_lt_top
  have h8 : 8 ≤ l := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _))
  have hdl : ENNReal.ofReal d ≤ l := ENNReal.ofReal_le_ofReal (hd1.trans hL'1)
  have hltoReal : l.toReal = L' := ENNReal.toReal_ofReal (by linarith)
  have hKr : K * r ≤ l.toReal := by
    rw [hltoReal]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hLi : ∀ i, ENNReal.ofReal (L i) ≤ l := fun i => ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (L j))
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨Ω₁, m₁, P₁, ξt, ξp, hP₁, hξt, hξp, hcpl⟩ :=
    Foundations.cellCoupling η l (lt_of_lt_of_le (by norm_num) h8) hlt
  let _ : MeasurableSpace Ω₁ := m₁
  have _ := hP₁
  obtain ⟨hXm, hnorm⟩ := hbox l h8 hlt Ω₁ P₁ ξt hξt hKr
  set X := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
    (|twoEndedHeight η d v ξt s (s + t) (r • x) (r • y) ω - c| / (1 + ‖x‖ + ‖y‖) ^ α)
  -- the bad event
  set Gt := fun (i : Fin N) ω => twoEndedHeight η d v ξt s (s + t) (r • (z i).1) (r • (z i).2) ω
  set Gp := fun (i : Fin N) ω => twoEndedHeight η d v ξp s (s + t) (r • (z i).1) (r • (z i).2) ω
  set Bad := ⋃ i, {ω | ε ≤ |Gt i ω - Gp i ω|}
  have hBadm : MeasurableSet Bad := by
    refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
    exact continuous_abs.measurable.comp (((Foundations.twoEndedConvex η d v l hd hv hdl Ω₁ P₁ ξt
      hξt.toIsWhiteNoise s (s + t) hst).2.1 _ _).sub ((Foundations.twoEndedConvex η d v ⊤ hd hv
        le_top Ω₁ P₁ ξp hξp.toIsWhiteNoise s (s + t) hst).2.1 _ _))
  have hBadP : P₁ Bad ≤ N * ENNReal.ofReal ε := by
    refine (measure_iUnion_fintype_le P₁ _).trans ?_
    calc ∑ i, P₁ {ω | ε ≤ |Gt i ω - Gp i ω|} ≤ ∑ _i : Fin N, ENNReal.ofReal ε :=
          Finset.sum_le_sum fun i _ => hL i l (hLi i) hlt hdl Ω₁ P₁ ξt ξp hξt hξp
            (hcpl d v hd hv hdl s (s + t) (by linarith) _ (isActiveSet_Icc _ _) _ _)
      _ = N * ENNReal.ofReal ε := by simp
  -- off the bad event the plane quotients are below `X + ε`
  have hY : ∀ ω ∉ Bad, ∀ i, ENNReal.ofReal (|Gp i ω - c| / (1 + ‖(z i).1‖ + ‖(z i).2‖) ^ α) ≤
      X ω + ENNReal.ofReal ε := by
    intro ω hω i
    simp only [Bad, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hω
    have hw : 1 ≤ (1 + ‖(z i).1‖ + ‖(z i).2‖) ^ α :=
      Real.one_le_rpow (by linarith [norm_nonneg (z i).1, norm_nonneg (z i).2]) hα.le
    refine (quot_le_add hw (by rw [abs_sub_comm]; exact hω i)).trans (add_le_add_left ?_ _)
    exact le_iSup₂_of_le (f := fun x y : Plane => ENNReal.ofReal
      (|twoEndedHeight η d v ξt s (s + t) (r • x) (r • y) ω - c| / (1 + ‖x‖ + ‖y‖) ^ α))
      (z i).1 (z i).2 le_rfl
  have h1 := lintegral_min_rpow_le (Y := fun i ω => ENNReal.ofReal
      (|Gp i ω - c| / (1 + ‖(z i).1‖ + ‖(z i).2‖) ^ α)) hXm.aemeasurable hBadm
    (M := (M : ℝ≥0∞)) hp hY
  -- the law of the maximum does not depend on the noise
  have hΦ : Measurable fun g : Fin N → ℝ => (min (⨆ i, ENNReal.ofReal
      (|g i - c| / (1 + ‖(z i).1‖ + ‖(z i).2‖) ^ α)) (M : ℝ≥0∞)) ^ p := by
    have hq : ∀ i : Fin N, Measurable fun g : Fin N → ℝ => ENNReal.ofReal
        (|g i - c| / (1 + ‖(z i).1‖ + ‖(z i).2‖) ^ α) := fun i =>
      ENNReal.measurable_ofReal.comp
        (by fun_prop : Continuous fun g : Fin N → ℝ =>
          |g i - c| / (1 + ‖(z i).1‖ + ‖(z i).2‖) ^ α).measurable
    exact ((Measurable.iSup hq).min measurable_const).pow_const p
  rw [lintegral_heights_congr hd hv hξ hξp.toIsWhiteNoise hst
    (fun i => (r • (z i).1, r • (z i).2)) hΦ]
  refine h1.trans ?_
  -- the norm of `X`
  have hX : (∫⁻ ω, X ω ^ p ∂P₁) ^ (1 / p) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hXm,
      ENNReal.toReal_ofReal hp0.le] at hnorm
    simpa only [enorm_eq_self] using hnorm
  -- arithmetic
  have hεB : ε ≤ B := min_le_left _ _
  have hfirst : ((∫⁻ ω, X ω ^ p ∂P₁) ^ (1 / p) + ENNReal.ofReal ε) ^ p ≤
      ENNReal.ofReal (2 * B) ^ p := by
    refine ENNReal.rpow_le_rpow ((add_le_add_left hX _).trans ?_) hp0.le
    rw [← ENNReal.ofReal_add hB.le hε.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsecond : (M : ℝ≥0∞) ^ p * P₁ Bad ≤ ENNReal.ofReal B ^ p := by
    refine (mul_le_mul_right hBadP _).trans ?_
    rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_natCast N,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hB.le hp0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hε2 : ε ≤ B ^ p / ((M : ℝ) ^ p * N + 1) := min_le_right _ _
    have hpos : 0 < (M : ℝ) ^ p * N + 1 := by linarith
    rw [le_div_iff₀ hpos] at hε2
    have hBp : 0 ≤ B ^ p := by positivity
    nlinarith
  calc _ ≤ ENNReal.ofReal (2 * B) ^ p + ENNReal.ofReal B ^ p := add_le_add hfirst hsecond
    _ ≤ (ENNReal.ofReal (2 * B) + ENNReal.ofReal B) ^ p := ENNReal.add_rpow_le_rpow_add _ _ hp
    _ = ENNReal.ofReal (3 * B) ^ p := by
        rw [← ENNReal.ofReal_add (by linarith) hB.le]
        ring_nf

/-- **Corollary 7.3 of paper 2, window form.** -/
public theorem boxPlaneWindow : BoxPlaneWindow.Stmt := by
  intro η Cw hCw α p hα hp
  obtain ⟨K, -, hbox⟩ := periodicBoxBounds η Cw hCw
  obtain ⟨C, hC, hbox'⟩ := hbox α p hα hp
  refine ⟨3 * C, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s t ht
  dsimp only
  have hp0 : 0 < p := by linarith
  have hd := hw.d_pos
  have hv := hw.v_pos
  obtain ⟨ξr, hξr, -⟩ := Foundations.regularVersion ⊤ Ω P ξ hξ
  set A := twoEndedGrowthSize η d v P ξ t
  set r := growthRadius η d v P ξ t
  set c := velocity η d v P ξ * t
  have hA : twoEndedGrowthSize η d v P ξr t = A :=
    (twoEndedGrowthSize_congr hd hv.le hξ hξr.toIsWhiteNoise ht).symm
  have hγ : velocity η d v P ξr = velocity η d v P ξ :=
    (velocity_congr hd hv.le hξ hξr.toIsWhiteNoise).symm
  have hr : growthRadius η d v P ξr t = r := by
    simp only [r, growthRadius, hA, A]
  have hA1 : 1 ≤ A := by
    simp only [A, twoEndedGrowthSize]
    linarith [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 t 0 0) P)]
  have hB : 0 < C * A := by positivity
  have hbox2 : ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ →
      ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
        (ξt : NoiseSpace l → Ω₁ → ℝ), IsRegularWhiteNoise l ξt P₁ → K * r ≤ l.toReal →
        AEStronglyMeasurable (fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
          (|twoEndedHeight η d v ξt s (s + t) (r • x) (r • y) ω - c| /
            (1 + ‖x‖ + ‖y‖) ^ α)) P₁ ∧
        eLpNorm (fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
          (|twoEndedHeight η d v ξt s (s + t) (r • x) (r • y) ω - c| /
            (1 + ‖x‖ + ‖y‖) ^ α)) (ENNReal.ofReal p) P₁ ≤ ENNReal.ofReal (C * A) := by
    intro l h8 hlt Ω₁ _ P₁ _ ξt hξt hKr
    have h := hbox' l h8 hlt Ω P ξr hξr Ω₁ P₁ ξt hξt d v hw s t ht (by rw [hr]; exact hKr)
    dsimp only at h
    rw [hr, hγ, hA] at h
    exact ⟨h.1.aestronglyMeasurable, h.2⟩
  have hfin := box_finite η hd hv.le hw.d_le_one ht hα hp hB hbox2 hξ
  -- the quotient at one pair of ends
  set q := fun (z : Plane × Plane) ω => ENNReal.ofReal
    (|twoEndedHeight η d v ξ s (s + t) (r • z.1) (r • z.2) ω - c| / (1 + ‖z.1‖ + ‖z.2‖) ^ α)
  have hconvex := Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ s (s + t)
    (by linarith)
  have hqm : ∀ z, Measurable (q z) := fun z => ENNReal.measurable_ofReal.comp
    ((continuous_abs.measurable.comp ((hconvex.2.1 _ _).sub_const c)).div_const _)
  have hqc : ∀ ω, Continuous fun z => q z ω := by
    intro ω
    have hG := hconvex.2.2.2 ω
    have hpos : ∀ z : Plane × Plane, 0 < 1 + ‖z.1‖ + ‖z.2‖ := fun z => by
      positivity
    refine ENNReal.continuous_ofReal.comp (Continuous.div ?_ ?_ fun z => ?_)
    · exact ((hG.comp (by fun_prop : Continuous fun z : Plane × Plane => (r • z.1, r • z.2))).sub
        continuous_const).abs
    · exact Continuous.rpow_const (by fun_prop) fun z => Or.inl (hpos z).ne'
    · exact (Real.rpow_pos_of_pos (hpos z) α).ne'
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Plane × Plane)
  set f := fun (N : ℕ) ω => (min (⨆ i : Fin N, q (u i) ω) (N : ℝ≥0∞)) ^ p
  have hY : ∀ ω, (⨆ x : Plane, ⨆ y : Plane, q (x, y) ω) ^ p = ⨆ N, f N ω := by
    intro ω
    rw [← iSup_prod (f := fun z => q z ω), iSup_eq_iSup_denseRange hu (hqc ω),
      iSup_eq_iSup_min_fin (fun n => ENNReal.ofReal_ne_top)]
    exact (ENNReal.orderIsoRpow p hp0).map_iSup _
  have hfm : ∀ N, Measurable (f N) := fun N =>
    show Measurable fun ω => (min (⨆ i : Fin N, q (u i) ω) (N : ℝ≥0∞)) ^ p from
      ((Measurable.iSup fun i : Fin N => hqm (u i)).min measurable_const).pow_const p
  have hfmono : Monotone f := by
    intro N N' hNN' ω
    refine ENNReal.rpow_le_rpow (min_le_min (iSup_le fun i => ?_) (by exact_mod_cast hNN')) hp0.le
    exact le_iSup_of_le (Fin.castLE hNN' i) le_rfl
  have hint : ∫⁻ ω, (⨆ x : Plane, ⨆ y : Plane, q (x, y) ω) ^ p ∂P ≤
      ENNReal.ofReal (3 * (C * A)) ^ p := by
    simp_rw [hY]
    rw [lintegral_iSup hfm hfmono]
    exact iSup_le fun N => hfin N (fun i => u i) N
  have hYm : Measurable fun ω => ⨆ x : Plane, ⨆ y : Plane, q (x, y) ω := by
    have : (fun ω => ⨆ x : Plane, ⨆ y : Plane, q (x, y) ω) = fun ω => ⨆ n, q (u n) ω := by
      funext ω
      rw [← iSup_prod (f := fun z => q z ω), iSup_eq_iSup_denseRange hu (hqc ω)]
    rw [this]
    exact Measurable.iSup fun n => hqm (u n)
  have hnorm : eLpNorm (fun ω => ⨆ x : Plane, ⨆ y : Plane, q (x, y) ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (3 * C * A) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hYm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp only [enorm_eq_self]
    calc (∫⁻ ω, (⨆ x : Plane, ⨆ y : Plane, q (x, y) ω) ^ p ∂P) ^ (1 / p)
        ≤ (ENNReal.ofReal (3 * (C * A)) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hint (by positivity)
      _ = ENNReal.ofReal (3 * C * A) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc]
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, hnorm⟩

/-- **Corollary 7.3 of paper 2**, in units of `R_*`, for every `0 < v ≤ V`. -/
public theorem BoxPlane.proof : BoxPlane.Stmt := by
  intro η V _ α p hα hp
  obtain ⟨C, hC, h⟩ := boxPlaneWindow η (max V 1) (le_max_right _ _) α p hα hp
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ v hv hvV t ht
  have h' := h Ω P ξ hξ (starCutoff v) v (starWindow V v hv hvV).2.1 0 t ht
  dsimp only at h' ⊢
  rw [size_eq_twoEndedGrowthSize hξ]
  simpa only [zero_add] using h'

end KPZ.Strong
