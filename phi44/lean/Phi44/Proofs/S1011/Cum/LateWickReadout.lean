module

public import Phi44.Proofs.S1011.Cum.ScheduledReadout

/-!
# The summed Wick bound for a window of length m

Evaluating the scheduled recursion and summing the forcing terms
in Lemma 11.7, paper lines 3738–3748.
-/

public section

open scoped Matrix

namespace Phi44.Proofs.Cum

theorem late_wick_readout (hRef : GaussianReference.Stmt) (hComp : ReferenceChain.compose.Stmt) :
    ∃ B > (0 : ℝ), ∃ U > (0 : ℝ),
    ∀ (b Q M m : ℕ) [NeZero b] [NeZero Q], 3 ≤ b → Odd b → Even Q →
    ∀ (hm : 0 < m) (hmM : m + m ≤ M) (ν θ : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 → 0 < θ →
    (∀ j ≤ m, schedAt b M θ (m + j) ∈ Set.Ioc (0 : ℝ) 1) →
    (∀ j ≤ m, 1 ≤ schedAt b M θ (m + j) * (levelSide Q b M (m + j) : ℝ) ^ 2) →
    let S (i : ℕ) := levelSide Q b M (m + i)
    let C i := refCov b (m + i) (S i) ν (schedAt b M θ (m + i))
    let P i := quarticProfile b (m + i) (S i) ν (schedAt b M θ (m + i))
    ∀ (d R : (i : ℕ) → (Fin 4 → TorusSite (S i)) → ℝ) (q : ℕ → ℝ)
      {g s L D Qmax : ℝ},
    0 ≤ g → g ≤ 1 → 0 ≤ s → 0 ≤ L → 0 ≤ D → 0 ≤ Qmax →
    (∀ y, |d m y| ≤ D) → (∀ i < m, |q (i + 1) - q i| ≤ L * (g ^ 3 + s)) → |q m| ≤ Qmax →
    (∀ (i : ℕ) (hi : i < m), ∀ y,
      let J := scheduledMean b Q M (m + i) (m + (i + 1)) (by omega) (by omega) ν θ
      d i y = contract (fun _ => Jᵀ) (d (i + 1)) y + R i y) →
    (∀ (i : ℕ) (hi : i < m), ∀ y,
      let J := scheduledMean b Q M (m + i) (m + (i + 1)) (by omega) (by omega) ν θ
      let Θ := contract (fun _ => C i) (P i) y - contract (fun _ => J * C (i + 1) * Jᵀ) (P i) y
      |R i y + 6 * q i * Θ| ≤ L * (g ^ 3 + s + (1 / 2 : ℝ) ^ m + g * (1 / 2 : ℝ) ^ (m - i))) →
    |d 0 (fun _ => 0) + 6 * q 0 * latticeBlockIntegral b m (S 0) ν (schedAt b M θ m)| ≤
      (B * D + 12 * Qmax * U + 4 * B * L + 12 * L * U) * (g ^ 3 + s + (1 / 2 : ℝ) ^ m) := by
  obtain ⟨B, hB, U, hU, hsum⟩ := scheduled_recursion_readout hRef hComp
  refine ⟨B, hB, U, hU, ?_⟩
  intro b Q M m _ _ hb ho hQ hm hmM ν θ hν hθ ht hsize S C P d R q g s L D Qmax
    hg hg₁ hs hL hD hQm hDterm hq hqmax hRec hErr
  let w := (1 / 2 : ℝ) ^ m
  let E := L * (g ^ 3 + s + w)
  let G := L * g
  let δ := L * (g ^ 3 + s)
  have he (i : ℕ) (hi : i < m) (y : Fin 4 → TorusSite (S i)) :
      let J := scheduledMean b Q M (m + i) (m + (i + 1)) (by omega) (by omega) ν θ
      let Θ := contract (fun _ => C i) (P i) y - contract (fun _ => J * C (i + 1) * Jᵀ) (P i) y
      |R i y + 6 * q i * Θ| ≤ E + G * (1 / 2 : ℝ) ^ (m - i) := by
    simpa only [E, G, w, mul_add, mul_assoc] using hErr i hi y
  have hh := hsum b Q M m m hb ho hQ hm hmM ν θ hν hθ ht hsize d R q 0
    (D := D) (E := E) (G := G) (Qmax := Qmax) (δ := δ) hD
    (by dsimp only [E, w]; positivity) (by dsimp only [G]; positivity)
    (by dsimp only [δ]; positivity) hDterm hq hqmax hRec he
  refine hh.trans ?_
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hbase : 0 ≤ g ^ 3 + s := by positivity
  have hGw : G * w ≤ L * (g ^ 3 + s + w) := calc
    _ ≤ L * w := by
      unfold G
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hL hg₁) hw
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hbase) hL
  have hδE : δ ≤ E := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw) hL
  have hstep : (B * D + 12 * Qmax * U) * w + 2 * (B * (E + G * w) + 6 * δ * U) ≤
      (B * D + 12 * Qmax * U) * (g ^ 3 + s + w) + 2 * (B * (E + E) + 6 * E * U) :=
    add_le_add (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left hbase) (show 0 ≤ B * D + 12 * Qmax * U by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hGw) hB.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδE (by norm_num : (0 : ℝ) ≤ 6)) hU.le))
      (by norm_num : (0 : ℝ) ≤ 2))
  refine hstep.trans_eq ?_
  dsimp only [E, w]
  ring

end Phi44.Proofs.Cum
