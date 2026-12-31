module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.ZeroSourceForm.Identity
import Phi44Eps.Proofs.S10.ZeroSourceForm.Tests
import Phi44Eps.Proofs.S7.Series.Shape
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The weighted form norm of the midpoint error (paper line 3423). -/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ZeroSourceForm

private def closeBox {m : ℕ} (z : Fin m → Space) : Set (Fin m → Space) :=
  Set.univ.pi fun i => Metric.closedBall (z i) 2

private theorem closeBox_measurable {m : ℕ} (z : Fin m → Space) :
    MeasurableSet (closeBox z) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_closedBall

private theorem closeBox_mem {m : ℕ} {a z : Fin m → Space} :
    a ∈ closeBox z ↔ ∀ i, ‖a i - z i‖ ≤ 2 := by
  simp [closeBox, Metric.mem_closedBall, dist_eq_norm]

private theorem box_weight {m : ℕ} {a z : Fin m → Space} (ha : a ∈ closeBox z) :
    ENNReal.ofReal ((1 + configDiam a)^400) ≤
      ENNReal.ofReal ((5 : ℝ)^400) * ENNReal.ofReal ((1 + configDiam z)^400) := by
  have hc := closeBox_mem.mp ha
  have hd : configDiam a ≤ configDiam z + 4 := by
    refine Metric.diam_le_of_forall_dist_le (by have := Metric.diam_nonneg (s := Set.range z); positivity) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [dist_eq_norm]
    have hz : ‖z i - z j‖ ≤ configDiam z :=
      Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded (Set.mem_range_self i) (Set.mem_range_self j)
    calc
      ‖a i - a j‖ = ‖(a i - z i) + (z i - z j) + (z j - a j)‖ := by congr 1; abel
      _ ≤ ‖a i - z i‖ + ‖z i - z j‖ + ‖z j - a j‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by rw [norm_sub_rev (z j)]; linarith [hc i, hc j]
  have hn : 0 ≤ configDiam z := Metric.diam_nonneg
  have hn' : 0 ≤ configDiam a := Metric.diam_nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) _)

private theorem pinned_ae {m : ℕ} (i : Fin m) (hi : i.val = 0) :
    ∀ᵐ a ∂pinnedVolume m, a i = 0 := by
  have instZeroFormPin (j : Fin m) : SigmaFinite (if j.val = 0 then Measure.dirac (0 : Space) else volume) := by
    split <;> infer_instance
  unfold pinnedVolume
  have h : ∀ᵐ b ∂(if i.val = 0 then Measure.dirac (0 : Space) else volume), b = 0 := by simp [hi]
  exact (Measure.tendsto_eval_ae_ae (μ := fun j : Fin m => if j.val = 0 then Measure.dirac (0 : Space) else volume) (i := i)).eventually h

private theorem closeBox_volume {m : ℕ} (z : Fin m → Space) :
    pinnedVolume m (closeBox z) ≤ max 1 (volume (Metric.closedBall (0 : Space) 2)) ^ m := by
  have instZeroFormBox (i : Fin m) : SigmaFinite (if i.val = 0 then Measure.dirac (0 : Space) else volume) := by
    split <;> infer_instance
  rw [pinnedVolume, closeBox, Measure.pi_pi]
  rw [← show (∏ _i : Fin m, max 1 (volume (Metric.closedBall (0 : Space) 2))) = max 1 (volume (Metric.closedBall (0 : Space) 2)) ^ m by simp]
  refine prod_le_prod fun i _ => ?_
  split
  · rw [Measure.dirac_apply' _ measurableSet_closedBall]
    by_cases h : (0 : Space) ∈ Metric.closedBall (z i) 2 <;> simp [h]
  · rw [Measure.addHaar_closedBall_center]
    exact le_max_right _ _

private theorem product_eq_zero_of_far {m : ℕ} {a z : Fin m → Space} {q : Fin m → Space → ℝ}
    (i₀ : Fin m) (ha : a i₀ = 0) (hz : z i₀ = 0) {x : Space}
    (hq : ∀ i, IsUnitTest (x + a i) (q i)) (hfar : a ∉ closeBox z) (t : Space) :
    ∏ j, q j (t + z j) = 0 := by
  classical
  by_contra hn
  have hnear (i : Fin m) : ‖t + z i - (x + a i)‖ ≤ 1 := by
    by_contra h
    exact hn (prod_eq_zero (mem_univ i) ((hq i).eq_zero _ (lt_of_not_ge h)))
  have htx : ‖t - x‖ ≤ 1 := by simpa [ha, hz] using hnear i₀
  apply hfar
  refine closeBox_mem.mpr fun i => ?_
  calc
    ‖a i - z i‖ = ‖(t - x) - (t + z i - (x + a i))‖ := by congr 1; abel
    _ ≤ ‖t - x‖ + ‖t + z i - (x + a i)‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith [hnear i]

private theorem shape_weight_summable {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {g : ℝ≥0∞}
    {lam R : ℝ} (hR : 0 < R) (hS : ShapeSeriesConverge ε g lam R) :
    (∀ p : PinnedFamily Site (2 * n), 0 ≤ shapeWeight ε g lam R p.1) ∧
      Summable (fun p : PinnedFamily Site (2 * n) => shapeWeight ε g lam R p.1) := by
  obtain ⟨hV, c, hc, hsum⟩ := hS.shape n hn
  let A := R ^ (n * alphaExp ε - 3 * (n - 1)) / cutChi ε g lam R ^ (2 * n)
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hS.chi_pos.le _)
  have hs : Summable fun p : PinnedFamily Site (2 * n) => signedCumulant (cutLaw ε g lam R 0) p.1 :=
    Summable.of_norm_bounded hsum fun p => by
      rw [Real.norm_of_nonneg (hV p.1)]
      exact le_mul_of_one_le_right (hV _) (Real.one_le_exp
        (mul_nonneg hc.le (Real.iSup_nonneg fun i => norm_nonneg _)))
  refine ⟨fun p => ?_, (hs.mul_left A).congr fun p => (shapeWeight_fin n p.1).symm⟩
  rw [shapeWeight_fin]
  exact mul_nonneg hA (hV _)

private theorem shape_integrable {n : ℕ} {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}
    (hw : ∀ p : PinnedFamily Site (2 * n), 0 ≤ shapeWeight ε g lam R p.1)
    (hs : Summable fun p : PinnedFamily Site (2 * n) => shapeWeight ε g lam R p.1)
    {F : (Fin (2 * n) → Space) → ℝ} {B : ℝ} (hF : ∀ z, ‖F z‖ ≤ B) :
    Integrable F (runningShape ε g lam R n) := by
  unfold runningShape
  refine integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) ?_
  simp_rw [← shapeWeight_fin n]
  refine Summable.of_norm_bounded (hs.mul_right B) fun p => ?_
  rw [ENNReal.toReal_ofReal (hw p), Real.norm_of_nonneg (mul_nonneg (hw p) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hF _) (hw p)

private theorem midpoint_formSup {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {g : ℝ≥0∞}
    {lam R : ℝ} (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤)
    {D : ℝ} (hD : 0 ≤ D)
    (hmid : ∀ {R : ℝ}, 1 ≤ R → ∀ {a z : Fin (2*n) → Space} {q : Fin (2*n) → Space → ℝ},
      (∀ i, IsUnitTest (a i) (q i)) → (i : Fin (2*n)) →
      ‖R ^ (-3 : ℝ) * ∑' x : Site, ∏ j, q j (scaledSite R x + z j) -
        ∫ t : Space, ∏ j, q j (t + z j)‖ ≤ D * R ^ (-2 : ℝ))
    (a : Fin (2 * n) → Space) (ha : a ⟨0, by omega⟩ = 0) :
    formSup (fun _ q => runningWDeriv ε g lam R 0 q -
        (-1) ^ (n - 1) * scaledChi ε g lam R ^ (2 * n) * ∫ z, (∫ t : Space, ∏ i, q i (t + z i)) ∂runningShape ε g lam R n) a ≤
      ENNReal.ofReal (D * R ^ (-2 : ℝ) * scaledChi ε g lam R ^ (2 * n)) *
      ∑' p : PinnedFamily Site (2 * n),
        ENNReal.ofReal (shapeWeight ε g lam R p.1) *
        (closeBox (fun i => scaledSite R (p.1 i))).indicator (fun _ => (1 : ℝ≥0∞)) a := by
  classical
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  have hS := shapeSeries ε g lam R hp hR0 hχ
  obtain ⟨hw, hs⟩ := shape_weight_summable hn hR0 hS
  have hsc : 0 ≤ scaledChi ε g lam R ^ (2 * n) := pow_nonneg
    (mul_nonneg (Real.rpow_nonneg hR0.le _) hS.chi_pos.le) _
  unfold formSup
  refine iSup_le fun x => iSup_le fun h => iSup_le fun _ => iSup_le fun q => iSup_le fun hq => ?_
  let L : (Fin (2*n) → Space) → ℝ := fun z => R ^ (-3 : ℝ) * ∑' x : Site, ∏ j, q j (scaledSite R x + z j)
  let G : (Fin (2*n) → Space) → ℝ := fun z => ∫ t : Space, ∏ j, q j (t + z j)
  have hG (z : Fin (2*n) → Space) : ‖G z‖ ≤ (volume : Measure Space).real (Metric.closedBall 0 1) :=
    product_integral_le (z := z) hq i₀
  have hL (z : Fin (2*n) → Space) : ‖L z‖ ≤ D * R ^ (-2 : ℝ) + (volume : Measure Space).real (Metric.closedBall 0 1) := calc
    _ = ‖(L z - G z) + G z‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hmid hR hq i₀) (hG z))
  have hLi := shape_integrable hw hs hL
  have hGi := shape_integrable hw hs hG
  have hden : 1 ≤ (1 + ⨆ i : Fin (2*n), c2Amplitude h (x + a i)) ^ (40 * (2*n)) := by
    have hc : 0 ≤ ⨆ i : Fin (2*n), c2Amplitude h (x+a i) :=
      Real.iSup_nonneg fun i => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity
    exact one_le_pow₀ (by linarith) 
  have hidentity := lattice_identity hn hp hR0 hχ q (fun i => unitTest_compact (hq i))
  dsimp only
  rw [hidentity]
  change ENNReal.ofReal (|(-1) ^ (n - 1) * scaledChi ε g lam R ^ (2*n) * (∫ z, L z ∂runningShape ε g lam R n) -
      (-1) ^ (n - 1) * scaledChi ε g lam R ^ (2*n) * (∫ z, G z ∂runningShape ε g lam R n)| / _) ≤ _
  refine (ENNReal.ofReal_le_ofReal (div_le_self (abs_nonneg _) hden)).trans ?_
  rw [← mul_sub, ← integral_sub hLi hGi, abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hsc, ENNReal.ofReal_mul hsc]
  rw [← Real.norm_eq_abs, ofReal_norm]
  have hI := enorm_integral_le_lintegral_enorm (μ := runningShape ε g lam R n) (fun z => L z - G z)
  refine (mul_le_mul_right hI (ENNReal.ofReal (scaledChi ε g lam R ^ (2*n)))).trans ?_
  rw [lintegral_runningShape]
  rw [ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg hR0.le _)), mul_comm (ENNReal.ofReal (D * R ^ (-2 : ℝ))), mul_assoc]
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  let z : Fin (2*n) → Space := fun i => scaledSite R (p.1 i)
  have hz : z i₀ = 0 := by
    change scaledSite R (p.1 i₀) = 0
    rw [p.2 i₀ rfl]
    ext k
    simp [scaledSite, siteToSpace]
  have he : ‖L z - G z‖ₑ ≤ ENNReal.ofReal (D * R ^ (-2 : ℝ)) *
      (closeBox z).indicator (fun _ => (1 : ℝ≥0∞)) a := by
    by_cases hclose : a ∈ closeBox z
    · rw [Set.indicator_of_mem hclose, mul_one, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hmid hR hq i₀)
    · have hzero (t : Space) : ∏ j, q j (t + z j) = 0 :=
        product_eq_zero_of_far i₀ ha hz hq hclose t
      simp only [L, G, hzero, tsum_zero, mul_zero, integral_zero, sub_self, enorm_zero, zero_le]
  apply mul_le_mul_right
  exact (mul_le_mul_right he (ENNReal.ofReal (shapeWeight ε g lam R p.1))).trans_eq (by ac_rfl)

/-- Integrating the midpoint error over the positions of the unit tests. -/
private theorem form_error (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, IsFlowParam ε g lam →
      1 ≤ R → cutSusceptibility ε g lam R < ⊤ →
      formNorm (fun _ q => runningWDeriv ε g lam R 0 q -
          (-1) ^ (n - 1) * scaledChi ε g lam R ^ (2 * n) *
            ∫ z, (∫ t : Space, ∏ i, q i (t + z i)) ∂runningShape ε g lam R n :
              SourceForm (2*n)) ≤
        ENNReal.ofReal (C * R ^ (-2 : ℝ) * scaledChi ε g lam R ^ (2*n)) *
          configNormOne (runningShape ε g lam R n) := by
  classical
  obtain ⟨D, hD, hmid⟩ := exists_product_midpoint (2*n)
  let E := ENNReal.ofReal ((5 : ℝ)^400)
  let B := max 1 (volume (Metric.closedBall (0 : Space) 2)) ^ (2*n)
  have hB : B ≠ ⊤ := ENNReal.pow_ne_top (max_lt_iff.mpr ⟨ENNReal.one_lt_top, measure_closedBall_lt_top⟩).ne
  have hEB : E * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  refine ⟨D * (E * B).toReal, fun {ε g lam R} hp hR hχ => ?_⟩
  let A := ENNReal.ofReal (D * R ^ (-2 : ℝ) * scaledChi ε g lam R ^ (2*n))
  let P := PinnedFamily Site (2*n)
  let z : P → Fin (2*n) → Space := fun p i => scaledSite R (p.1 i)
  let w : P → ℝ≥0∞ := fun p => ENNReal.ofReal (shapeWeight ε g lam R p.1)
  let W : (Fin (2*n) → Space) → ℝ≥0∞ := fun a => ENNReal.ofReal ((1 + configDiam a)^400)
  let J : P → (Fin (2*n) → Space) → ℝ≥0∞ := fun p => (closeBox (z p)).indicator (fun _ => 1)
  let T : SourceForm (2*n) := fun _ q => runningWDeriv ε g lam R 0 q -
          (-1) ^ (n - 1) * scaledChi ε g lam R ^ (2*n) *
            ∫ z, (∫ t : Space, ∏ i, q i (t + z i)) ∂runningShape ε g lam R n
  let i₀ : Fin (2*n) := ⟨0, by omega⟩
  have hpoint : ∀ᵐ a ∂pinnedVolume (2*n), W a * formSup T a ≤
      ∑' p : P, (A * E) * (w p * W (z p)) * J p a := by
    filter_upwards [pinned_ae i₀ rfl] with a ha
    calc
      _ ≤ W a * (A * ∑' p : P, w p * J p a) :=
        mul_le_mul_right (midpoint_formSup hn hp hR hχ hD hmid a ha) _
      _ = ∑' p : P, W a * (A * (w p * J p a)) := by
        simp only [ENNReal.tsum_mul_left]
      _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        by_cases hc : a ∈ closeBox (z p)
        · simp only [J, Set.indicator_of_mem hc, mul_one]
          calc
            _ ≤ (E * W (z p)) * (A * w p) := mul_le_mul_left (box_weight hc) _
            _ = _ := by ac_rfl
        · simp only [J, Set.indicator_of_notMem hc, mul_zero, le_refl]
  have hJ (p : P) : Measurable (J p) := measurable_const.indicator (closeBox_measurable _)
  have hInt : ∫⁻ a, ∑' p : P, (A * E) * (w p * W (z p)) * J p a ∂pinnedVolume (2*n) ≤
      (A * E * B) * configNormOne (runningShape ε g lam R n) := calc
    _ = ∑' p : P, (A * E) * (w p * W (z p)) * pinnedVolume (2*n) (closeBox (z p)) := by
      rw [lintegral_tsum (fun p => ((hJ p).const_mul _).aemeasurable)]
      refine tsum_congr fun p => ?_
      rw [lintegral_const_mul _ (hJ p)]
      congr 1
      exact lintegral_indicator_one (closeBox_measurable (z p))
    _ ≤ ∑' p : P, (A * E) * (w p * W (z p)) * B :=
      ENNReal.tsum_le_tsum fun p => mul_le_mul_right (closeBox_volume (z p)) _
    _ = _ := by
      unfold configNormOne
      rw [lintegral_runningShape]
      simp only [← ENNReal.tsum_mul_left]
      exact tsum_congr fun p => by change _ = (A * E * B) * (w p * W (z p)); ac_rfl
  change (∫⁻ a, W a * formSup T a ∂pinnedVolume (2*n)) ≤ _
  refine ((lintegral_mono_ae hpoint).trans hInt).trans_eq ?_
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hS := shapeSeries ε g lam R hp hR0 hχ
  have hsc : 0 ≤ scaledChi ε g lam R ^ (2*n) := pow_nonneg
    (mul_nonneg (Real.rpow_nonneg hR0.le _) hS.chi_pos.le) _
  have hA : 0 ≤ D * R ^ (-2 : ℝ) * scaledChi ε g lam R ^ (2*n) :=
    mul_nonneg (mul_nonneg hD (Real.rpow_nonneg hR0.le _)) hsc
  have he : A * E * B = ENNReal.ofReal (D * (E * B).toReal * R ^ (-2 : ℝ) * scaledChi ε g lam R ^ (2*n)) := by
    rw [mul_assoc, ← ENNReal.ofReal_toReal hEB, ← ENNReal.ofReal_mul hA]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring
  rw [he]

end Phi44Eps.Proofs.ZeroSourceForm

namespace Phi44Eps.Proofs

/-- The derivatives at zero source, including the uniform midpoint error in the form norm. -/
theorem zeroSourceForm : Phi44Eps.ZeroSourceForm.Stmt := by
  intro n hn
  obtain ⟨C, hC⟩ := ZeroSourceForm.form_error n hn
  refine ⟨C, fun ε g lam R hε hε' hg hR hχ => ⟨?_, hC ⟨hε, hε', hg⟩ hR hχ⟩⟩
  intro q hq
  exact ZeroSourceForm.lattice_identity hn ⟨hε, hε', hg⟩ (zero_lt_one.trans_le hR) hχ q hq

end Phi44Eps.Proofs
