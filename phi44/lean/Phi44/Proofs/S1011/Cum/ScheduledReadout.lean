module

public import Phi44.Proofs.S1011.Cum.ScheduledColumns
import Phi44.Proofs.S1011.Cum.RecursionReadout
import Mathlib.Tactic.Ring

/-!
# Summing on the actual scheduled sides

The multilevel Wick moment readout of Lemma 11.7, paper lines 3738–3748.
-/

public section

open scoped Matrix BigOperators

namespace Phi44.Proofs.Cum

theorem scheduled_recursion_readout (hRef : GaussianReference.Stmt) (hComp : ReferenceChain.compose.Stmt) :
    ∃ B > (0 : ℝ), ∃ U > (0 : ℝ),
    ∀ (b Q M m n : ℕ) [NeZero b] [NeZero Q], 3 ≤ b → Odd b → Even Q →
    ∀ (hn : 0 < n) (hnM : m + n ≤ M) (ν θ : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 → 0 < θ →
    (∀ j ≤ n, schedAt b M θ (m + j) ∈ Set.Ioc (0 : ℝ) 1) →
    (∀ j ≤ n, 1 ≤ schedAt b M θ (m + j) * (levelSide Q b M (m + j) : ℝ) ^ 2) →
    let S (i : ℕ) := levelSide Q b M (m + i)
    let C i := refCov b (m + i) (S i) ν (schedAt b M θ (m + i))
    let P i := quarticProfile b (m + i) (S i) ν (schedAt b M θ (m + i))
    ∀ (d R : (i : ℕ) → (Fin 4 → TorusSite (S i)) → ℝ) (q : ℕ → ℝ)
      (x : TorusSite (S 0)) {D E G Qmax δ : ℝ},
    0 ≤ D → 0 ≤ E → 0 ≤ G → 0 ≤ δ →
    (∀ y, |d n y| ≤ D) → (∀ i < n, |q (i + 1) - q i| ≤ δ) → |q n| ≤ Qmax →
    (∀ (i : ℕ) (hi : i < n), ∀ y,
      let J := scheduledMean b Q M (m + i) (m + (i + 1)) (by omega) (by omega) ν θ
      d i y = contract (fun _ => Jᵀ) (d (i + 1)) y + R i y) →
    (∀ (i : ℕ) (hi : i < n), ∀ y,
      let J := scheduledMean b Q M (m + i) (m + (i + 1)) (by omega) (by omega) ν θ
      let Θ := contract (fun _ => C i) (P i) y - contract (fun _ => J * C (i + 1) * Jᵀ) (P i) y
      |R i y + 6 * q i * Θ| ≤ E + G * (1 / 2 : ℝ) ^ (n - i)) →
    |d 0 (fun _ => x) + 6 * q 0 *
      ∑ u, ((condMean b 0 m (S 0) ν (schedAt b M θ m) * C 0) u x) ^ 4| ≤
      (B * D + 12 * Qmax * U) * (1 / 2 : ℝ) ^ n +
      2 * (B * (E + G * (1 / 2 : ℝ) ^ n) + 6 * δ * U) := by
  obtain ⟨L, hL, hRow⟩ := scheduled_row_bound hRef
  obtain ⟨W, hW, hCol⟩ := scheduled_column_mass hRef
  let B := L ^ 4
  let U := B * W
  have hB : 0 < B := pow_pos hL _
  have hU : 0 < U := mul_pos hB hW
  obtain ⟨_, _, _, _, hCov⟩ := hRef
  refine ⟨B, hB, U, hU, fun b Q M m n _ _ hb ho hQ hn hnM ν θ hν hθ hmass hsize => ?_⟩
  intro S C P d R q x D E G Qmax δ hD hE hG hδ hTerminal hq hqn hRec hErr
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  let J (i : ℕ) : Matrix (TorusSite (S i)) (TorusSite (S (i + 1))) ℝ :=
    if hi : i < n then scheduledMean b Q M (m + i) (m + (i + 1)) (by omega) (by omega) ν θ else 0
  let K (i : ℕ) : Matrix (TorusSite (S 0)) (TorusSite (S i)) ℝ :=
    if hi : i ≤ n then scheduledMean b Q M m (m + i) (by omega) (by omega) ν θ else 0
  let K₀ := scheduledMean b Q M 0 m (Nat.zero_le m) (by omega) ν θ
  have hK₀ : K 0 = 1 := by
    simp only [K, dite_eq_left (Nat.zero_le n), Nat.add_zero]
    exact scheduledMean_self hComp b Q M m ho (by omega) hνpos hθ
  have hK (i : ℕ) (hi : i < n) : K (i + 1) = K i * J i := by
    simp only [K, J, dite_eq_left (show i + 1 ≤ n from hi), dite_eq_left hi.le, dite_eq_left hi]
    exact scheduledMean_compose hComp b Q M m (m + i) (m + (i + 1)) ho (by omega) (by omega)
      (by omega) hνpos hθ
  have hCs (i : ℕ) (hi : i ≤ n) : (C i)ᵀ = C i := by
    exact ((hCov b hb ho).1 (S i) (hQ.mul_right _) (m + i) ν hν (schedAt b M θ (m + i))
      (hmass i hi)).1.isHermitian.isSymm.eq
  -- Outside the summation range only symmetry of the covariance is used.
  let C₀ (i : ℕ) : Matrix (TorusSite (S i)) (TorusSite (S i)) ℝ := if i ≤ n then C i else 0
  have hC₀ (i : ℕ) : (C₀ i)ᵀ = C₀ i := by
    by_cases hi : i ≤ n
    · simp only [C₀, ite_eq_left hi, hCs i hi]
    · simp only [C₀, ite_eq_right hi, Matrix.transpose_zero]
  have hRows (i : ℕ) (hi : i ≤ n) : (∑ z, |K i x z|) ^ 4 ≤ B * (1 / 4 : ℝ) ^ i := by
    have hh := hRow b Q M m (m + i) hb ho hQ (by omega) (by omega) ν θ hν (hmass i hi) x
    simp only [K, dite_eq_left hi]
    rw [Nat.add_sub_cancel_left] at hh
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hh 4).trans ?_
    have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
    have hbase : ((b : ℝ)⁻¹) ^ 4 ≤ 1 / 4 := by
      have hh' : (b : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hb'
      exact (pow_le_pow_left₀ (by positivity) hh' 4).trans (by norm_num)
    rw [mul_pow, inv_pow, pow_right_comm, ← inv_pow, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase i) hB.le
  have hcol (i : ℕ) (hi : i < n) :
      |∑ u, (((K (i + 1) * C₀ (i + 1) * (K (i + 1))ᵀ) * K₀ᵀ) x u) ^ 4| ≤ U * (1 / 2 : ℝ) ^ i := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    have hh := scheduled_transported_column_mass hComp b Q M m (m + (i + 1)) ho
      (by omega) (by omega) hνpos hθ (hCs (i + 1) hi)
      (hCol b Q M (m + (i + 1)) hb ho hQ (by omega) ν θ hν (hmass (i + 1) hi) (hsize (i + 1) hi)) x
    have he : (∑ u, (((K (i + 1) * C₀ (i + 1) * (K (i + 1))ᵀ) * K₀ᵀ) x u) ^ 4) ≤
        (∑ y, |K (i + 1) x y|) ^ 4 * W := by
      rw [show K (i + 1) = scheduledMean b Q M m (m + (i + 1)) (by omega) (by omega) ν θ from
        dite_eq_left (show i + 1 ≤ n from hi), show C₀ (i + 1) = C (i + 1) from ite_eq_left (show i + 1 ≤ n from hi)]
      exact hh
    refine he.trans ((mul_le_mul_of_nonneg_right (hRows (i + 1) hi) hW.le).trans ?_)
    rw [mul_right_comm B]
    change U * (1 / 4 : ℝ) ^ (i + 1) ≤ U * (1 / 2 : ℝ) ^ i
    apply mul_le_mul_of_nonneg_left _ hU.le
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have he (i : ℕ) (hi : i < n) (y : Fin 4 → TorusSite (S i)) :
      |R i y + 6 * q i *
        (contract (fun _ => C₀ i) (fun u => ∑ z, ∏ j, (K₀ * K i) z (u j)) y -
          contract (fun _ => J i * C₀ (i + 1) * (J i)ᵀ)
            (fun u => ∑ z, ∏ j, (K₀ * K i) z (u j)) y)| ≤ E + G * (1 / 2 : ℝ) ^ (n - i) := by
    have hK' : K₀ * K i = scheduledMean b Q M 0 (m + i) (Nat.zero_le _) (by omega) ν θ := by
      simp only [K₀, K, dite_eq_left hi.le]
      exact (scheduledMean_compose hComp b Q M 0 m (m + i) ho (Nat.zero_le m) (by omega)
        (by omega) hνpos hθ).symm
    rw [hK']
    have hprofile (u : Fin 4 → TorusSite (S i)) :
        (∑ z, ∏ j, scheduledMean b Q M 0 (m + i) (Nat.zero_le _) (by omega) ν θ z (u j)) = P i u := by
      let e := level_side_split b Q M 0 (m + i) (Nat.zero_le _) (by omega)
      rw [← (siteCast e).sum_comp]
      unfold scheduledMean P quarticProfile
      refine Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun j _ => ?_
      have hc {L M : ℕ} (e' : L = M) (z : TorusSite L) :
          siteCast e'.symm (siteCast e' z) = z := by subst M; rfl
      rw [hc e]
    simp_rw [hprofile]
    simpa only [C₀, ite_eq_left hi.le, ite_eq_left (show i + 1 ≤ n from hi), J, dite_eq_left hi] using
      (hErr i hi y)
  have hh := wick_recursion_readout J K C₀ K₀ d R q x n hn hK₀ hK hC₀
    (fun i hi y => by simpa only [J, dite_eq_left hi] using hRec i hi y) hB.le hD hE hG hU.le hδ
    hRows hTerminal hq hqn hcol he
  have hsum : (∑ u, ((C₀ 0 * K₀ᵀ) x u) ^ 4) =
      ∑ u, ((condMean b 0 m (S 0) ν (schedAt b M θ m) * C 0) u x) ^ 4 := by
    have h : (C₀ 0 * K₀ᵀ)ᵀ = K₀ * C 0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hC₀]
      simp only [C₀, ite_eq_left (Nat.zero_le n)]
    have he (u) : (C₀ 0 * K₀ᵀ) x u = (K₀ * C 0) u x := congrFun (congrFun h u) x
    simp_rw [he]
    exact scheduled_column_eq b Q M m (by omega) ν θ x
  rwa [hsum] at hh

end Phi44.Proofs.Cum
