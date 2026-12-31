module

public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Sec10.Boxes.TailMoment
import KPZ.Proofs.Sec10.Boxes.Moments
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts.Times
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec09a.SampledInterval.Height
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels

/-! Free bridge cost and the maximal join error for Lemma 10.2. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Boxes

/-- The sum of the durations of adjacent pieces telescopes. -/
public theorem sum_durations {k : ℕ} (r : Fin (k + 2) → ℝ) :
    (∑ j : Fin (k + 1), (r j.succ - r j.castSucc)) = r (Fin.last (k + 1)) - r 0 := by
  let f (i : ℕ) := r ⟨i % (k + 2), Nat.mod_lt _ (by omega)⟩
  have he (i : Fin (k+2)) : f i.val = r i := by
    dsimp [f]
    exact congrArg r (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  calc
    _ = ∑ j : Fin (k+1), (f (j.val+1) - f j.val) := by
      exact Finset.sum_congr rfl fun j _ => by exact congrArg₂ (· - ·) (he j.succ).symm (he j.castSucc).symm
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i), Finset.sum_range_sub]
      exact congrArg₂ (· - ·) (he (Fin.last (k+1))) (he 0)

/-- Bound the free bridge logarithm by the piecewise quadratic cost and the
normalizing terms at the largest duration. -/
public theorem bridge_log_lower {k : ℕ} {t : ℝ} (r : Fin (k + 2) → ℝ)
    (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ)
    (hmax : ∀ j : Fin (k + 1), r j.succ - r j.castSucc ≤ t)
    (hspan : 2 ≤ r (Fin.last (k+1)) - r 0) (x y : Plane) (xs : Fin k → Plane) :
    -((k : ℝ) + 1) * Real.log (2 * Real.pi * t) -
      (∑ j : Fin (k+1), ‖cutPositions x y xs j.succ - cutPositions x y xs j.castSucc‖ ^ 2 /
        (2 * (r j.succ - r j.castSucc))) ≤ Real.log (bridgeCutDensity r x y xs) := by
  have hpos (j : Fin (k + 1)) : 0 < r j.succ - r j.castSucc := by linarith only [hr j]
  have hp (j : Fin (k + 1)) : 0 < heatKernel (r j.succ - r j.castSucc)
      (cutPositions x y xs j.succ - cutPositions x y xs j.castSucc) :=
    KPZ.Foundations.HeightHeat.kernel_pos (hpos j) _
  have hspan0 : 0 < r (Fin.last (k+1)) - r 0 := by linarith
  have hq : 0 < heatKernel (r (Fin.last (k+1)) - r 0) (y - x) :=
    KPZ.Foundations.HeightHeat.kernel_pos hspan0 _
  rw [bridgeCutDensity, Real.log_div (Finset.prod_ne_zero_iff.mpr fun j _ => (hp j).ne') hq.ne',
    Real.log_prod (fun j _ => (hp j).ne')]
  simp_rw [KPZ.log_heatKernel (hpos _), KPZ.log_heatKernel hspan0]
  have hlog (j : Fin (k + 1)) :
      Real.log (2 * Real.pi * (r j.succ - r j.castSucc)) ≤ Real.log (2 * Real.pi * t) :=
    Real.log_le_log (mul_pos (by positivity) (hpos j)) (mul_le_mul_of_nonneg_left (hmax j) (by positivity))
  have hs : ∑ j : Fin (k + 1), -Real.log (2 * Real.pi * t) ≤
      ∑ j : Fin (k + 1), -Real.log (2 * Real.pi * (r j.succ - r j.castSucc)) :=
    Finset.sum_le_sum fun j _ => neg_le_neg (hlog j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_neg] at hs
  rw [Finset.sum_sub_distrib]
  have hnormal : 0 ≤ Real.log (2 * Real.pi * (r (Fin.last (k + 1)) - r 0)) := by
    apply Real.log_nonneg
    nlinarith only [Real.pi_gt_three, hspan,
      mul_nonneg (show 0 ≤ Real.pi from Real.pi_pos.le) (sub_nonneg.mpr hspan)]
  have hcost : 0 ≤ ‖y - x‖ ^ 2 / (2 * (r (Fin.last (k+1)) - r 0)) := by positivity
  linarith only [hs, hnormal, hcost]

/-- At fixed cuts, the maximum absolute logarithmic join ratio on (n) pairs
costs a logarithm of (n) times the number of cuts. -/
public theorem join_error_norm (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (d v : ℝ), TwoSidedWindow Cw d v → ∀ (l : ℝ≥0∞), 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (k : ℕ), 1 ≤ k → ∀ r : Fin (k+2) → ℝ,
      (∀ j : Fin (k+1), r j.castSucc + 2 ≤ r j.succ) →
    ∀ (n : ℕ), 0 < n → ∀ a : Fin n → Plane × Plane, ∀ p : ℝ, 1 ≤ p →
    let X (i : Fin n) (ω : Ω) :=
      |twoEndedHeight η d v ξ (r 0) (r (Fin.last (k+1))) (a i).1 (a i).2 ω -
        Real.log (cutMass η d v ξ r (a i).1 (a i).2 ω).toReal|
    eLpNorm (fun ω => ⨆ i, X i ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((2 * p * (2 : ℝ) ^ (1 / p) +
        Real.log ((n : ℝ) * C * k)) * k) := by
  obtain ⟨C₀, hC₀, hb⟩ := cutsJoins_partBounds η Cw hCw
  let C := max 1 C₀
  refine ⟨C, le_max_left .., ?_⟩
  intro d v hw l hl hdl Ω _ P _ ξ hξ k hk r hr n hn a p hp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans_le hk1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 1 ≤ C := le_max_left ..
  have hmul : 1 ≤ (n : ℝ) * C * k := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hn1 hC) hk1
  let X (i : Fin n) (ω : Ω) :=
    |twoEndedHeight η d v ξ (r 0) (r (Fin.last (k+1))) (a i).1 (a i).2 ω -
      Real.log (cutMass η d v ξ r (a i).1 (a i).2 ω).toReal|
  let M (ω : Ω) := ⨆ i, X i ω
  let b := Real.log ((n : ℝ) * C * k)
  have hb₀ : 0 ≤ b := Real.log_nonneg hmul
  let Y (ω : Ω) := max (M ω - b * k) 0
  have hspan : r 0 + 2 ≤ r (Fin.last (k+1)) := by
    have hm := CutsProof.strictMono_times r hr
    exact (hr 0).trans (hm.monotone (Fin.le_last _))
  have hX (i : Fin n) : AEMeasurable (X i) P := by
    have h := cutsJoins_partIdentity η d v l hw.d_pos hw.v_pos hdl Ω P ξ hξ k hk r hr (a i).1 (a i).2
    obtain ⟨A, hA, he, _⟩ := h.1
    have hcut : AEMeasurable (cutMass η d v ξ r (a i).1 (a i).2) P :=
      ⟨A, hA.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl, he⟩
    have hF := (Foundations.twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl Ω P ξ hξ.toIsWhiteNoise
      _ _ hspan).2.1 (a i).1 (a i).2
    exact continuous_abs.measurable.comp_aemeasurable (hF.aemeasurable.sub
      (Real.measurable_log.comp_aemeasurable (ENNReal.measurable_toReal.comp_aemeasurable hcut)))
  have hM : AEMeasurable M P := AEMeasurable.iSup hX
  have hY : AEMeasurable Y P := (hM.sub aemeasurable_const).max aemeasurable_const
  have hnM (ω : Ω) : 0 ≤ M ω :=
    show 0 ≤ ⨆ i, X i ω from
      (abs_nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun i => X i ω)) (⟨0, hn⟩ : Fin n))
  have htail (z : ℝ) (hz : 0 ≤ z) : P.real {ω | z * k < Y ω} ≤ Real.exp (-z) := by
    have hsub : {ω | z * k < Y ω} ⊆ ⋃ i, {ω | (z + b) * k < X i ω} := by
      intro ω hω
      have hh : z * k < max (M ω - b * k) 0 := hω
      rw [lt_max_iff] at hh
      have hlt : (z + b) * k < M ω := by
        have h := hh.resolve_right (not_lt_of_ge (mul_nonneg hz hk0.le))
        linarith only [h]
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hlt
      exact mem_iUnion.mpr ⟨i, hi⟩
    have hbd (i : Fin n) : P.real {ω | (z + b) * k < X i ω} ≤ C * k * Real.exp (-(z + b)) := by
      have h := (hb d v hw.toWindow l hl hdl Ω P ξ hξ k hk r hr (a i).1 (a i).2).2
        ((z + b) * k) (by positivity)
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      rw [ENNReal.toReal_ofReal (by positivity), neg_div, mul_div_cancel_right₀ _ hk0.ne'] at hh
      exact hh.trans (by gcongr; exact le_max_right ..)
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    refine (Finset.sum_le_sum fun i _ => hbd i).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_add, Real.exp_add,
      show b = Real.log ((n : ℝ) * C * k) from rfl, Real.exp_neg (Real.log _),
      Real.exp_log (zero_lt_one.trans_le hmul)]
    field_simp
  let Y' := fun ω => max (hY.mk Y ω) 0
  have hY' : Measurable Y' := hY.measurable_mk.max measurable_const
  have hYY' : Y =ᵐ[P] Y' := by
    filter_upwards [hY.ae_eq_mk] with ω hω
    dsimp [Y']
    rw [← hω, max_eq_left (le_max_right ..)]
  have htail' : ∀ z ≥ 0, P.real {ω | z * k < Y' ω} ≤ 1 * Real.exp (-(1 * z)) := by
    intro z hz
    rw [← measureReal_congr (s := {ω | z * k < Y ω}) (by
      filter_upwards [hYY'] with ω he
      simp only [he]), one_mul, one_mul]
    exact htail z hz
  have hmoment := norm_of_tail hY' (fun _ => le_max_right ..) hk0 zero_lt_one
    zero_lt_one (zero_lt_one.trans_le hp) htail'
  rw [← eLpNorm_congr_ae hYY'] at hmoment
  have hdom : eLpNorm M (ENNReal.ofReal p) P ≤ eLpNorm (fun ω => Y ω + b * k) (ENNReal.ofReal p) P :=
    eLpNorm_mono hM.aestronglyMeasurable (fun ω => by
      rw [Real.norm_of_nonneg (hnM _), Real.norm_of_nonneg (add_nonneg (le_max_right ..) (by positivity))]
      exact (sub_le_iff_le_add).mp (le_max_left (M ω - b * k) 0))
  refine hdom.trans ((norm_add_const hp (b * k)).trans ?_)
  refine (add_le_add hmoment le_rfl).trans_eq ?_
  rw [abs_of_nonneg (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  norm_num
  ring

end KPZ.Boxes
