module

public import Phi44.Proofs.S8b.Exports.Grid
public import Phi44.Defs.S8a.Stop

/-! The finite-grid averaging and absorption at paper lines 2640–2650. -/

namespace Phi44.Proofs

/-- The box size and the scheduled mass control the single zero mode,
as in paper line 2646. -/
public theorem exports_zero_mode_weight {b Q M m : ℕ} [NeZero b] [NeZero Q] {θ : ℝ}
    (s : Stop b θ M) (hQ : IsDepthRatio b θ Q) (hm : m ≤ s.n) :
    (((levelSide Q b M m : ℕ) : ℝ) ^ 4)⁻¹ ≤ s.sched m ^ 2 := by
  let L : ℝ := levelSide Q b M m
  have hL : 0 < L := Nat.cast_pos.mpr (NeZero.pos _)
  have hL₁ : 1 ≤ L ^ 2 * s.sched m := by
    simpa only [L, mul_comm] using s.one_le_sched_mul_sq hQ (hm.trans s.n_le)
  have hi : (L ^ 2)⁻¹ ≤ s.sched m := by
    rw [inv_eq_one_div, div_le_iff₀ (sq_pos_of_pos hL), mul_comm]
    exact hL₁
  have hs := pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg L)) hi 2
  rw [inv_pow, ← pow_mul] at hs
  exact hs

private theorem abs_covariance_diff_le {A V W : ℝ} (hV : 0 < V) (hW : 0 < W)
    (h : |V⁻¹ - W⁻¹| ≤ A) : |V - W| ≤ A * (V * W) := by
  have he : V - W = -(V⁻¹ - W⁻¹) * (V * W) := by
    field_simp [hV.ne', hW.ne']
    ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hV.le hW.le)]
  exact mul_le_mul_of_nonneg_right h (mul_nonneg hV.le hW.le)

/-- Convert reciprocal covariance bounds to the finite-grid average of
the covariance error, including the zero mode. -/
public theorem exports_covariance_average_le {L : ℕ} [NeZero L] {A B d t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 ≤ d) (ht : 0 < t)
    (hsize : ((L : ℝ) ^ 4)⁻¹ ≤ t ^ 2)
    (V W : TorusSite L → ℝ)
    (hV : ∀ q, 0 < V q) (hW : ∀ q, 0 < W q)
    (hcompare : ∀ q, |(V q)⁻¹ - (W q)⁻¹| ≤ A * d)
    (hzero : V 0 ≤ B / t ∧ W 0 ≤ B / t)
    (hnonzero : ∀ q ≠ 0, V q ≤ B * (momNorm q ^ 2)⁻¹ ∧ W q ≤ B * (momNorm q ^ 2)⁻¹) :
    ((L : ℝ) ^ 4)⁻¹ * ∑ q, |V q - W q| ≤ A * B ^ 2 * d +
      max (2 * B) (A * B ^ 2) * Real.sqrt d * 48 ^ 4 := by
  classical
  let E (q : TorusSite L) := |V q - W q|
  let C := max (2 * B) (A * B ^ 2)
  have hC : 0 ≤ C := (by positivity : 0 ≤ 2 * B).trans (le_max_left _ _)
  have hE (q : TorusSite L) : E q ≤ A * d * (V q * W q) :=
    abs_covariance_diff_le (hV q) (hW q) (hcompare q)
  have hE₀ : E 0 ≤ A * d * (B / t) ^ 2 := by
    exact (hE 0).trans (mul_le_mul_of_nonneg_left
      (by rw [pow_two]; exact mul_le_mul hzero.1 hzero.2 (hW 0).le (div_nonneg hB ht.le))
      (mul_nonneg hA hd))
  have hE₁ (q : TorusSite L) (hq : q ≠ 0) :
      E q ≤ C * min ((momNorm q ^ 2)⁻¹) (d * (momNorm q ^ 4)⁻¹) := by
    obtain ⟨hv, hw⟩ := hnonzero q hq
    rw [mul_min_of_nonneg _ _ hC]
    refine le_min ?_ ?_
    · calc
        E q ≤ V q + W q := by
          exact (abs_sub _ _).trans (by rw [abs_of_pos (hV q), abs_of_pos (hW q)])
        _ ≤ 2 * B * (momNorm q ^ 2)⁻¹ := by linarith only [hv, hw]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hprod : V q * W q ≤ (B * (momNorm q ^ 2)⁻¹) ^ 2 := by
        rw [pow_two]
        exact mul_le_mul hv hw (hW q).le (by positivity)
      calc
        E q ≤ A * d * (B * (momNorm q ^ 2)⁻¹) ^ 2 :=
          (hE q).trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg hA hd))
        _ = A * B ^ 2 * (d * (momNorm q ^ 4)⁻¹) := by
          rw [mul_pow, inv_pow, ← pow_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hz : ((L : ℝ) ^ 4)⁻¹ * E 0 ≤ A * B ^ 2 * d := by
    calc
      _ ≤ t ^ 2 * (A * d * (B / t) ^ 2) :=
        mul_le_mul hsize hE₀ (abs_nonneg _) (sq_nonneg _)
      _ = _ := by field_simp [ht.ne']
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : TorusSite L)), mul_add]
  exact (add_le_add (exports_grid_covariance_error hd hC E hE₁) hz).trans_eq (add_comm _ _)

/-- Close the covariance comparison at a retained level once the
differentiated-energy bound and the transported-variance bound are available. -/
public theorem exports_covariance_average_absorb {L : ℕ} [NeZero L] {A B D e g t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (he₀ : 0 ≤ e)
    (hg : 0 < g) (hg₁ : g ≤ 1) (ht : 0 < t)
    (hsize : ((L : ℝ) ^ 4)⁻¹ ≤ t ^ 2)
    (V W : TorusSite L → ℝ)
    (hV : ∀ q, 0 < V q) (hW : ∀ q, 0 < W q)
    (hcompare : ∀ q, |(V q)⁻¹ - (W q)⁻¹| ≤ A * (g * (e + g)))
    (hzero : V 0 ≤ B / t ∧ W 0 ≤ B / t)
    (hnonzero : ∀ q ≠ 0, V q ≤ B * (momNorm q ^ 2)⁻¹ ∧ W q ≤ B * (momNorm q ^ 2)⁻¹)
    (he : e ≤ D * (((L : ℝ) ^ 4)⁻¹ * ∑ q, |V q - W q|)) :
    let K := max (D * A * B ^ 2) (D * max (2 * B) (A * B ^ 2) * 48 ^ 4)
    K * g ≤ 1 / 2 →
    e ≤ max 1 (32 * K ^ 2) * g ∧
      ∀ q, |(V q)⁻¹ - (W q)⁻¹| ≤ (A * (max 1 (32 * K ^ 2) + 1)) * g ^ 2 := by
  intro K hKg
  let d := g * (e + g)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have havg := exports_covariance_average_le hA hB hd ht hsize V W hV hW hcompare hzero hnonzero
  have hK : 0 ≤ K := (by positivity : 0 ≤ D * A * B ^ 2).trans (le_max_left _ _)
  have hE : e ≤ K * (d + Real.sqrt d) := by
    calc
      _ ≤ D * (A * B ^ 2 * d + max (2 * B) (A * B ^ 2) * Real.sqrt d * 48 ^ 4) :=
        he.trans (mul_le_mul_of_nonneg_left havg hD)
      _ = (D * A * B ^ 2) * d + (D * max (2 * B) (A * B ^ 2) * 48 ^ 4) *
          Real.sqrt d := by ring
      _ ≤ K * d + K * Real.sqrt d :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
      _ = _ := by ring
  have heb := exports_covariance_error_absorb_sqrt hK hg hg₁ hKg he₀ hE
  refine ⟨heb, fun q => (hcompare q).trans ?_⟩
  calc
    _ ≤ A * (g * (max 1 (32 * K ^ 2) * g + g)) := by gcongr
    _ = _ := by ring

end Phi44.Proofs
