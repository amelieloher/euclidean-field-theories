module

public import SigmaModel.Proofs.Replace.Annular.LocalData
public import SigmaModel.Statements.Replace.Annular
public import SigmaModel.Statements.Replace.Spread

/-! Combining the quadratic saving and penalty on the filled square,
P2:L1421–1436. -/

public section

namespace SigmaModel.Replace

open Compact

theorem energy_chord_eq {R : ℕ} [NeZero R] (q : Config (Site R R) 3)
    (lam : ℝ) (S : Finset (Bond R)) :
    energy lam (Replace.ambient q) S = ∑ e ∈ S, W lam (chord q e) := by
  unfold energy
  exact Finset.sum_congr rfl (fun e _ => by rw [diff_norm])

theorem annular_F_mono {R : ℕ} [NeZero R] (P : Problem R) (h : P.Local) :
    Monotone P.F := by
  intro l t hlt
  have hlam := lambda_nonneg h.1
  have hs : 0 < scale (Replace.lambda P.d) P.u := by unfold scale; positivity
  unfold Problem.F Replace.F E energy
  apply div_le_div_of_nonneg_right _ hs.le
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (annular_insideBonds_mono (ball_mono_radius P.x (Nat.floor_mono hlt)))
    (fun e _ _ => by unfold W; positivity)

theorem energy_sq_power {R : ℕ} [NeZero R] (q : Config (Site R R) 3)
    (lam : ℝ) (S : Finset (Bond R)) :
    energy lam (Replace.ambient q) S =
      (∑ e ∈ S, chord q e^2) + lam*(∑ e ∈ S, chord q e^p) := by
  rw [energy_chord_eq]
  simp only [W, Finset.sum_add_distrib, Finset.mul_sum]

private theorem penalty_difference {R : ℕ} [NeZero R] (P : Problem R) {m : ℕ}
    (hm : 1 ≤ m) (v : Config (Site R R) 3)
    (hv : ∀ y ∉ ball P.x (m-1), v y = P.q y) :
    P.d.V P.q - P.d.V v =
      P.d.ζ*((∑ e ∈ insideBonds (ball P.x m), P.d.B P.d.δ (chord P.q e)) -
        ∑ e ∈ insideBonds (ball P.x m), P.d.B P.d.δ (chord v e)) := by
  unfold Tests.V
  rw [← mul_sub]
  congr 1
  apply sdiff_sum_eq
  intro e he
  rw [chord_eq_outside_inner P.x m hm P.q v hv e he]

theorem energy_saving {a b a' b' : ℝ}
    {R : ℕ} [NeZero R] (P : Problem R)
    {m : ℕ} (hm : 1 ≤ m) (v : Config (Site R R) 3)
    (hv : ∀ y ∉ ball P.x (m-1), v y = P.q y)
    (hgq : ∀ z : Amb 3, a' * W (Replace.lambda P.d) ‖z‖ ≤ Xi P.d (2*a) z)
    (hgv : ∀ z : Amb 3, Xi P.d (2*b) z ≤ b' * W (Replace.lambda P.d) ‖z‖)
    {T e : ℝ}
    (hs : a*(∑ e ∈ insideBonds (ball P.x m), chord P.q e^2) -
        b*(∑ e ∈ insideBonds (ball P.x m), chord v e^2) - T ≤
          spinQuadratic P.K P.q-spinQuadratic P.K v)
    (hrem : |remainder P.K P.U v-remainder P.K P.U P.q| ≤ e)
    (hno : spinEnergy P.d P.U P.q-spinEnergy P.d P.U v ≤ P.d.δ^20) :
    a'*energy (Replace.lambda P.d) (Replace.ambient P.q) (insideBonds (ball P.x m)) ≤
      b'*energy (Replace.lambda P.d) (Replace.ambient v) (insideBonds (ball P.x m)) +
        T + e + P.d.δ^20 := by
  let S := insideBonds (ball P.x m)
  have hq :
      a' * energy (Replace.lambda P.d) (Replace.ambient P.q) S ≤
        a*(∑ e ∈ S, chord P.q e^2)+P.d.ζ*(∑ e ∈ S, P.d.B P.d.δ (chord P.q e)) := by
    rw [energy_chord_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    have h := hgq (diff (Replace.ambient P.q) e)
    rw [Xi, diff_norm] at h
    linarith
  have hv' :
      b*(∑ e ∈ S, chord v e^2)+P.d.ζ*(∑ e ∈ S, P.d.B P.d.δ (chord v e)) ≤
        b' * energy (Replace.lambda P.d) (Replace.ambient v) S := by
    rw [energy_chord_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    have h := hgv (diff (Replace.ambient v) e)
    rw [Xi, diff_norm] at h
    linarith
  have hp := penalty_difference P hm v hv
  unfold remainder at hrem
  have hh := (abs_le.mp hrem).2
  unfold spinEnergy at hno
  dsimp [S] at hq hv'
  linarith

end SigmaModel.Replace
