module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Weights
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Displacements of the points and the norm (paper, line 3620)

"A translation of the points by `v₁,…,v_ℓ` increases the norm at most by the factor `(1 + 2 max |v_i|)^400`." Here one point is displaced, and the factor is `(1 + |v|)^400`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ}

private theorem ballVol_ne_zero : ballVol ≠ 0 := (Metric.measure_closedBall_pos volume (0 : Space) (by norm_num)).ne'

/-- The integral over configurations modulo translations of an invariant function does not change if the points are displaced. -/
private theorem lintegral_pinned_shift (hm : 1 ≤ m) {G : (Fin m → Space) → ℝ≥0∞} (hG : Measurable G) (hGa : ∀ a (x : Space), G (fun i => a i + x) = G a) (d : Fin m → Space) :
    ∫⁻ a, G (a + d) ∂pinnedVolume m = ∫⁻ a, G a ∂pinnedVolume m := by
  let j : Fin m := ⟨0, hm⟩
  have hn (y : Space) : Measurable fun a : Fin m → Space => ENNReal.ofReal (nearOne 0 (a j + y)) := ((measurable_nearOne 0).comp (by fun_prop)).ennreal_ofReal
  have key (G' : (Fin m → Space) → ℝ≥0∞) (hG' : Measurable G') (hGa' : ∀ a (x : Space), G' (fun i => a i + x) = G' a) (y : Space) :
      ∫⁻ a, G' a * ENNReal.ofReal (nearOne 0 (a j + y)) = (∫⁻ a, G' a ∂pinnedVolume m) * ballVol := by
    have hGn : Measurable fun a => G' a * ENNReal.ofReal (nearOne 0 (a j + y)) := hG'.mul (hn y)
    rw [lintegral_eq_pinned hm hGn, ← lintegral_mul_const _ hG']
    refine lintegral_congr fun a => ?_
    simp only [hGa']
    have h1 : Measurable fun x : Space => ENNReal.ofReal (nearOne 0 (a j + x + y)) := ((measurable_nearOne 0).comp (by fun_prop)).ennreal_ofReal
    rw [lintegral_const_mul _ h1]
    simp only [add_right_comm (a j) _ y, lintegral_nearOne]
  have h1 := key (fun a => G (a + d)) (hG.comp (by fun_prop)) (fun a x => by
    rw [← hGa (a + d) x]
    congr 1
    funext i
    simp only [Pi.add_apply]
    abel) 0
  have h2 := key G hG hGa (-d j)
  have h3 : ∫⁻ a : Fin m → Space, G (a + d) * ENNReal.ofReal (nearOne 0 (a j + 0)) = ∫⁻ a, G a * ENNReal.ofReal (nearOne 0 (a j + -d j)) := by
    rw [← lintegral_add_right_eq_self (fun a : Fin m → Space => G a * ENNReal.ofReal (nearOne 0 (a j + -d j))) d]
    simp only [Pi.add_apply, add_neg_cancel_right, add_zero]
  rw [h3, h2] at h1
  exact ((ENNReal.mul_left_inj ballVol_ne_zero ballVol_ne_top).1 h1).symm

private theorem weight_displace_le (a : Fin m → Space) (i : Fin m) (c : Space) : weight a ≤ ENNReal.ofReal ((1 + ‖c‖) ^ 400) * weight (a + Pi.single i (-c)) := by
  have hd := configDiam_nonneg (a + Pi.single i (-c))
  have h1 : configDiam a ≤ configDiam (a + Pi.single i (-c)) + ‖c‖ := by
    refine configDiam_le (add_nonneg hd (norm_nonneg c)) fun k l => ?_
    have h2 := dist_le_configDiam (a + Pi.single i (-c)) k l
    simp only [Pi.add_apply] at h2
    by_cases hk : k = i
    · by_cases hl : l = i
      · rw [hk, hl, sub_self, norm_zero]
        exact add_nonneg hd (norm_nonneg c)
      · subst hk
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hl, add_zero] at h2
        have h3 := norm_add_le (a k + -c - a l) c
        rw [show a k + -c - a l + c = a k - a l by abel] at h3
        linarith only [h2, h3]
    · by_cases hl : l = i
      · subst hl
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hk, add_zero] at h2
        have h3 := norm_sub_le (a k - (a l + -c)) c
        rw [show a k - (a l + -c) - c = a k - a l by abel] at h3
        linarith only [h2, h3]
      · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hk, add_zero, add_zero] at h2
        linarith only [h2, norm_nonneg c]
  refine (weight_le (X := 1 + configDiam (a + Pi.single i (-c))) (add_nonneg zero_le_one (norm_nonneg c)) ?_).trans_eq (by rw [← weight_eq])
  have h2 := mul_nonneg (norm_nonneg c) hd
  linarith only [h1, h2]

/-- A displacement of one point increases the norm at most by the factor `(1 + |c|)^400` (line 3620). -/
public theorem lintegral_displace_le (hm : 1 ≤ m) (μ : SignedMeasure (Fin m → Space)) (i : Fin m) (c : Space) :
    ∫⁻ a, weight a * testSup μ (a + Pi.single i (-c)) ∂pinnedVolume m ≤ ENNReal.ofReal ((1 + ‖c‖) ^ 400) * configNorm μ := by
  have hS := measurable_testSup hm μ
  have hG : Measurable fun a => weight a * testSup μ a := measurable_weight.mul hS
  have h1 := lintegral_pinned_shift hm hG (fun a x => by rw [weight_add, testSup_add]) (Pi.single i (-c))
  rw [configNorm_eq, ← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_left (weight_displace_le a i c) _

end Phi44Eps.Proofs.KernelEvolution
