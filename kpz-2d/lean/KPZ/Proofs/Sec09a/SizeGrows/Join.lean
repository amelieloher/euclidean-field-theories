module

public import KPZ.Proofs.Sec09a.SizeGrows.Run
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Additivity.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Joining through prescribed ends at a level

The join at all spatial cut positions gives the comparison with the exterior
suprema in Step 1 of the proof of Proposition 9.17.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SizeGrowsProof

private theorem log_bridgeCutDensity {m : ℕ} (r : Fin (m + 2) → ℝ)
    (hr : ∀ i : Fin (m + 1), r i.castSucc < r i.succ)
    (ht : r 0 < r (Fin.last (m + 1))) (x y : Plane) (z : Fin m → Plane) :
    Real.log (bridgeCutDensity r x y z) =
      (∑ i : Fin (m + 1), Real.log (heatKernel (r i.succ - r i.castSucc)
        (cutPositions x y z i.succ - cutPositions x y z i.castSucc))) -
      Real.log (heatKernel (r (Fin.last (m + 1)) - r 0) (y - x)) := by
  unfold bridgeCutDensity
  rw [Real.log_div (Finset.prod_ne_zero_iff.2 fun i _ =>
      (KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr (hr i)) _).ne')
    (KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr ht) _).ne',
    Real.log_prod fun i _ => (KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr (hr i)) _).ne']

/-- For each admissible cut, a lower bound for any measurable integrable payoff
dominated by the middle height of at least one pair almost surely. -/
theorem join_exterior (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ {N k s sb n : ℕ}, k ∈ levelRun N → 4 ≤ s → s ≤ sb → 16 * sb ≤ N →
    ∀ (x y : Fin n → Ω → Plane) (payoff : Ω → ℝ), Integrable payoff P →
      (∀ᵐ ω ∂P, ∃ j, payoff ω ≤ freeHeight η d v ξ k (k + s : ℕ) (x j ω) (y j ω) ω) →
      Integrable (fun ω => ⨅ j, exteriorValue η d v ξ N k s sb (x j ω) (y j ω) ω) P →
      (∫ ω, (⨅ j, exteriorValue η d v ξ N k s sb (x j ω) (y j ω) ω) ∂P) +
        (∫ ω, payoff ω ∂P) - C ≤ ∫ ω, freeHeight η d v ξ 0 N 0 0 ω ∂P := by
  obtain ⟨K, hK, hb⟩ := cutsJoins_partBounds η Cw hCw
  refine ⟨4 / 6 + 4 * K, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N k s sb n hk hs hsb hN x y payoff hpay htrial hExt
  let r := levelCutTimes N k s sb
  have hr := levelCutTimes_spacing hk hs hsb hN
  have hr0 : r 0 = 0 := by unfold r levelCutTimes; rfl
  have hrN : r (Fin.last 5) = (N : ℝ) := by unfold r levelCutTimes; rfl
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hc := cutsJoins_partIdentity η d v ⊤ hw.d_pos hw.v_pos le_top Ω P ξ hξ 4
    (by norm_num) r hr 0 0
  let F := twoEndedHeight η d v ξ 0 N 0 0
  let X (ω : Ω) := F ω - Real.log (cutMass η d v ξ r 0 0 ω).toReal
  let Ext (ω : Ω) := ⨅ j, exteriorValue η d v ξ N k s sb (x j ω) (y j ω) ω
  let Full := freeHeight η d v ξ 0 N 0 0
  have hF := (Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 N (by simpa only [zero_add] using hN2) 0 0 1
    ENNReal.one_ne_top).integrable le_rfl
  have hFull : Integrable Full P := hF.add (integrable_const _)
  have hcut : AEMeasurable (cutMass η d v ξ r 0 0) P := by
    obtain ⟨A, hA, he, _⟩ := hc.1
    exact ⟨A, hA.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl, he⟩
  have hXm : AEMeasurable X P := hF.aemeasurable.sub
    (Real.measurable_log.comp_aemeasurable (ENNReal.measurable_toReal.comp_aemeasurable hcut))
  have hXb := (hb d v hw.toWindow ⊤ (by simp) le_top Ω P ξ hξ 4 (by norm_num) r hr 0 0).1
  simp only [hr0, hrN, Nat.cast_ofNat] at hXb
  have hXi : Integrable X P :=
    ⟨hXm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm X).2 (by
      simp only [Real.norm_eq_abs]
      exact hXb.trans_lt ENNReal.ofReal_lt_top)⟩
  have hXmin : -(4 * K) ≤ ∫ ω, X ω ∂P := by
    have hu : (∫ ω, |X ω| ∂P) ≤ K * 4 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hXi.abs.aestronglyMeasurable]
      simpa only [ENNReal.toReal_ofReal (show 0 ≤ K * 4 by positivity)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hXb
    have hl := integral_mono hXi.abs.neg hXi (fun ω => neg_abs_le (X ω))
    change (∫ ω, -|X ω| ∂P) ≤ _ at hl
    rw [integral_neg] at hl
    linarith only [hu, hl]
  have hae : (fun ω => Ext ω + payoff ω - 4 / 6 + X ω) ≤ᵐ[P] Full := by
    filter_upwards [hc.2.2.2, htrial] with ω hj ⟨j, hpayj⟩
    let L (a : Plane) := freeHeight η d v ξ 0 (k - sb : ℕ) 0 a ω +
      freeHeight η d v ξ (k - sb : ℕ) k a (x j ω) ω
    let R (b : Plane) := freeHeight η d v ξ (k + s : ℕ) (k + s + sb : ℕ) (y j ω) b ω +
      freeHeight η d v ξ (k + s + sb : ℕ) N b 0 ω
    have hj' (a b : Plane) : L a + R b ≤ Full ω - payoff ω + 4 / 6 - X ω := by
      let z : Fin 4 → Plane := ![a, x j ω, y j ω, b]
      have h := hj z
      rw [log_bridgeCutDensity r (fun i => by linarith only [hr i])
        (by rw [hr0, hrN]; linarith only [hN2]) 0 0 z] at h
      have hsum : (∑ i : Fin 5, freeHeight η d v ξ (r i.castSucc) (r i.succ)
          (cutPositions 0 0 z i.castSucc) (cutPositions 0 0 z i.succ) ω) =
          (∑ i : Fin 5, twoEndedHeight η d v ξ (r i.castSucc) (r i.succ)
            (cutPositions 0 0 z i.castSucc) (cutPositions 0 0 z i.succ) ω) +
          (∑ i : Fin 5, Real.log (heatKernel (r i.succ - r i.castSucc)
            (cutPositions 0 0 z i.succ - cutPositions 0 0 z i.castSucc))) := by
        unfold freeHeight
        exact Finset.sum_add_distrib
      simp only [hr0, hrN, sub_zero, Nat.cast_ofNat] at h
      have hfree : (∑ i : Fin 5, freeHeight η d v ξ (r i.castSucc) (r i.succ)
          (cutPositions 0 0 z i.castSucc) (cutPositions 0 0 z i.succ) ω) -
          Real.log (heatKernel N 0) - 4 / 6 + X ω ≤ F ω := by
        rw [hsum]
        dsimp only [F, X]
        linarith only [h]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hfree
      have hh : L a + freeHeight η d v ξ k (k + s : ℕ) (x j ω) (y j ω) ω + R b
          - 4 / 6 + X ω ≤ Full ω := by
        have h' : freeHeight η d v ξ 0 (k - sb : ℕ) 0 a ω +
            (freeHeight η d v ξ (k - sb : ℕ) k a (x j ω) ω +
            (freeHeight η d v ξ k (k + s : ℕ) (x j ω) (y j ω) ω +
            (freeHeight η d v ξ (k + s : ℕ) (k + s + sb : ℕ) (y j ω) b ω +
            freeHeight η d v ξ (k + s + sb : ℕ) N b 0 ω))) -
            Real.log (heatKernel N 0) - 4 / 6 + X ω ≤ F ω := hfree
        have hFullEq : Full ω = F ω + Real.log (heatKernel N 0) := by
          simp only [Full, freeHeight, F, sub_zero]
        rw [hFullEq]
        dsimp only [L, R]
        linarith only [h']
      linarith only [hh, hpayj]
    have hLR : (⨆ a, L a) + (⨆ b, R b) ≤ Full ω - payoff ω + 4 / 6 - X ω := by
      apply le_sub_iff_add_le.mp
      apply ciSup_le
      intro a
      apply (le_sub_iff_add_le).2
      rw [add_comm]
      apply (le_sub_iff_add_le).1
      exact ciSup_le fun b => (le_sub_iff_add_le).2 (by simpa only [add_comm (R b)] using hj' a b)
    have hm : Ext ω ≤ (⨆ a, L a) + (⨆ b, R b) := by
      exact ciInf_le (Set.finite_range _).bddBelow j
    linarith only [hm, hLR]
  change Integrable Ext P at hExt
  have h := integral_mono_ae (((hExt.add hpay).sub (integrable_const (4 / 6))).add hXi) hFull hae
  change (∫ ω, Ext ω + payoff ω - 4 / 6 + X ω ∂P) ≤ ∫ ω, Full ω ∂P at h
  have hsum : (∫ ω, Ext ω + payoff ω - 4 / 6 + X ω ∂P) =
      (∫ ω, Ext ω + payoff ω - 4 / 6 ∂P) + (∫ ω, X ω ∂P) :=
    integral_add ((hExt.add hpay).sub (integrable_const _)) hXi
  have hsub : (∫ ω, Ext ω + payoff ω - 4 / 6 ∂P) =
      (∫ ω, Ext ω + payoff ω ∂P) - ∫ _ : Ω, (4 / 6 : ℝ) ∂P :=
    integral_sub (hExt.add hpay) (integrable_const _)
  rw [hsum, hsub, integral_add hExt hpay, integral_const, probReal_univ, one_smul] at h
  change (∫ ω, Ext ω ∂P) + (∫ ω, payoff ω ∂P) - (4 / 6 + 4 * K) ≤ ∫ ω, Full ω ∂P
  linarith only [h, hXmin]

end KPZ.SizeGrowsProof
