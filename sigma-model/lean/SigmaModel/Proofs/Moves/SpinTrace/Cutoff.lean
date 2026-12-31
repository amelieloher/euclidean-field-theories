module

public import SigmaModel.Statements.Moves.Selection
public import SigmaModel.Proofs.Join.Cutoff.BoxShells

/-! Logarithmic cutoff and Dirichlet energy for CompactInitialTrace, P2:L1586–1590. -/

public section

namespace SigmaModel.MoveSpinTrace
open Compact

noncomputable section

private def taper (k r : ℕ) : ℝ :=
  max 0 (min 1 (1 - Real.log (max 1 r : ℕ) / Real.log k))

private theorem taper_bounds (k r : ℕ) : 0 ≤ taper k r ∧ taper k r ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem taper_inner {k r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k) :
    taper k r = 1 - Real.log (max 1 r : ℕ) / Real.log k := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hl := Real.log_pos hk'
  have hm : (1 : ℝ) ≤ (max 1 r : ℕ) := by exact_mod_cast (le_max_left 1 r)
  have hmk : ((max 1 r : ℕ) : ℝ) ≤ k := by exact_mod_cast (max_le (by omega) hr)
  have hlog := Real.log_nonneg hm
  have hlog' := Real.log_le_log (by linarith) hmk
  unfold taper
  rw [min_eq_right (by linarith [div_nonneg hlog hl.le]),
    max_eq_right (by linarith [(div_le_one hl).mpr hlog'])]

private theorem taper_one {k r : ℕ} (hk : 2 ≤ k) (hr : r ≤ 1) : taper k r = 1 := by
  rw [taper_inner hk (by omega), max_eq_left hr]
  simp

private theorem taper_zero {k r : ℕ} (hk : 2 ≤ k) (hr : k ≤ r) : taper k r = 0 := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hl := Real.log_pos hk'
  have hkr : (k : ℝ) ≤ (max 1 r : ℕ) := by exact_mod_cast (hr.trans (le_max_right _ _))
  have hh := Real.log_le_log (by linarith) hkr
  unfold taper
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith [(one_le_div hl).mpr hh])

private def weight (k r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r < k then ((r : ℝ) * Real.log k)⁻¹ ^ 2 else 0

private theorem weight_nonneg (k r : ℕ) : 0 ≤ weight k r := by
  unfold weight
  split <;> positivity

private theorem log_step_upper {r : ℕ} (hr : 1 ≤ r) :
    Real.log ((r : ℝ) + 1) - Real.log r ≤ (r : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hh := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (r : ℝ) + 1) hp)
  rw [Real.log_div (by positivity) hp.ne'] at hh
  have he : ((r : ℝ) + 1) / r - 1 = (r : ℝ)⁻¹ := by field_simp; ring
  rwa [he] at hh

private theorem taper_step_ordered {k a b : ℕ} (hk : 2 ≤ k)
    (hab : a ≤ b) (hba : b ≤ a + 1) :
    (taper k b - taper k a)^2 ≤ weight k a + weight k b := by
  by_cases ha : a = 0
  · rw [ha, taper_one hk (r := 0) (by omega), taper_one hk (r := b) (by omega)]
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
  by_cases hka : k ≤ a
  · rw [taper_zero hk hka, taper_zero hk (hka.trans hab)]
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
  by_cases he : a = b
  · rw [he, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
  have hb : b = a + 1 := by omega
  subst b
  have ha1 : 1 ≤ a := by omega
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  rw [taper_inner hk (by omega), taper_inner hk (by omega),
    max_eq_right ha1, max_eq_right (by omega : 1 ≤ a + 1)]
  have hlog : 0 ≤ Real.log ((a : ℝ) + 1) - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log hapos (by linarith))
  have hu := log_step_upper ha1
  have hdiv := div_le_div_of_nonneg_right hu hl.le
  have hz : 0 ≤ (Real.log ((a : ℝ) + 1) - Real.log a) / Real.log k :=
    div_nonneg hlog hl.le
  have hsq := pow_le_pow_left₀ hz hdiv 2
  have hsq' : ((1 - Real.log ((a : ℝ) + 1) / Real.log k) -
        (1 - Real.log a / Real.log k))^2 ≤ ((a : ℝ) * Real.log k)⁻¹ ^ 2 := by
    convert hsq using 1 <;> ring_nf
  push_cast
  exact hsq'.trans (by
    rw [weight, ite_eq_left ⟨ha1, by omega⟩]
    exact le_add_of_nonneg_right (weight_nonneg _ _))

private theorem taper_step {k a b : ℕ} (hk : 2 ≤ k)
    (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    (taper k b - taper k a)^2 ≤ weight k a + weight k b := by
  rcases le_total a b with h | h
  · exact taper_step_ordered hk h hba
  · rw [show (taper k b - taper k a)^2 = (taper k a - taper k b)^2 by ring,
      add_comm]
    exact taper_step_ordered hk h hab

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
theorem log_cutoff_bounds (y : Site R R) (k : ℕ) (hk : 2 ≤ k) :
    (∀ x, 0 ≤ logMoveCutoff y k x ∧ logMoveCutoff y k x ≤ 1) ∧
    (∀ x, siteMaxDist x y ≤ 1 → logMoveCutoff y k x = 1) ∧
    ∀ x ∉ ball y k, logMoveCutoff y k x = 0 := by
  refine ⟨fun x => taper_bounds k _, fun x hx => taper_one hk hx, ?_⟩
  intro x hx
  apply taper_zero hk
  have h := mt (JoinCutoff.mem_ball_iff y x k).mpr hx
  rw [JoinCutoff.radius_eq_maxDist] at h
  omega

private theorem weight_sum_bound (y : Site R R) {k : ℕ} (hk : 2 ≤ k)
    (hfit : JoinFits R k) :
    ∑ x : Site R R, weight k (joinRadius y x) ≤ 16 / Real.log k := by
  classical
  have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  let S := Finset.univ.filter fun x : Site R R => 1 ≤ joinRadius y x ∧ joinRadius y x < k
  have hS : ∑ x : Site R R, weight k (joinRadius y x) =
      ∑ x ∈ S, weight k (joinRadius y x) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : 1 ≤ joinRadius y x ∧ joinRadius y x < k
    · simp [h]
    · simp [weight, h]
  rw [hS, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range k)
    (g := joinRadius y) (fun x hx => by
      exact Finset.mem_range.mpr ((Finset.mem_filter.mp hx).2.2))]
  have hterm (r : ℕ) (hr : r ∈ Finset.range k) :
      (∑ x ∈ S with joinRadius y x = r, weight k (joinRadius y x)) ≤
      16 * (Real.log (max 1 (r + 1) : ℕ) - Real.log (max 1 r : ℕ)) /
        Real.log k ^ 2 := by
    by_cases hr0 : r = 0
    · subst r
      have he : S.filter (fun x => joinRadius y x = 0) = ∅ := by
        ext x
        simp [S]
        omega
      simp [he]
    have hr1 : 1 ≤ r := by omega
    have hrk := Finset.mem_range.mp hr
    have hf : S.filter (fun x => joinRadius y x = r) = joinRing y r := by
      ext x
      rw [JoinCutoff.mem_ring_iff y x hr1]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ ⟨hr1, hrk⟩, h⟩
    rw [Finset.sum_congr rfl (g := fun _ => weight k r) (by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]), hf, Finset.sum_const, nsmul_eq_mul]
    have hfitr : JoinFits R r := hfit.imp id fun h => by omega
    rw [(JoinBoxShells.proof R r hfitr y).2.2.1 hr1, weight, ite_eq_left ⟨hr1, hrk⟩,
      max_eq_right hr1, max_eq_right (by omega : 1 ≤ r + 1)]
    have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hh := Real.log_le_sub_one_of_pos (div_pos hp (by positivity : 0 < (r : ℝ) + 1))
    rw [Real.log_div hp.ne' (by positivity)] at hh
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hh' : (r : ℝ)⁻¹ ≤ 2 * (Real.log ((r : ℝ) + 1) - Real.log r) := by
      have h₁ : ((r : ℝ) + 1)⁻¹ ≤ Real.log ((r : ℝ) + 1) - Real.log r := by
        have he : (r : ℝ) / (r + 1) - 1 = -((r : ℝ) + 1)⁻¹ := by field_simp; ring
        rw [he] at hh
        linarith
      have h₂ : (r : ℝ)⁻¹ ≤ 2 * ((r : ℝ) + 1)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div]
        apply (div_le_iff₀ hp).mpr
        rw [show 2 * (1 / ((r : ℝ) + 1)) * r = 2 * r / (r + 1) by ring]
        apply (le_div_iff₀ (by positivity : 0 < (r : ℝ) + 1)).mpr
        nlinarith
      linarith
    push_cast
    calc
      8 * (r : ℝ) * ((r : ℝ) * Real.log k)⁻¹ ^ 2 =
          8 * (r : ℝ)⁻¹ / Real.log k ^ 2 := by
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_range_sub (fun r : ℕ => Real.log
    (max 1 r : ℕ)), max_eq_right (by omega : 1 ≤ k)]
  simp only [Nat.max_zero, Nat.cast_one, Real.log_one, sub_zero]
  field_simp
  norm_num

theorem log_dirichlet_le (y : Site R R) {k : ℕ} (hk : 2 ≤ k) (hfit : JoinFits R k) :
    dirichlet (logMoveCutoff y k) ≤ 64 / Real.log k := by
  classical
  have hb (e : Bond R) :
      (logMoveCutoff y k e.tip - logMoveCutoff y k e.1)^2 ≤
        weight k (joinRadius y e.1) + weight k (joinRadius y e.tip) := by
    obtain ⟨h₁, h₂⟩ := JoinCutoff.radius_step y e.1 e.2
    exact taper_step hk h₂ h₁
  unfold dirichlet
  refine (Finset.sum_le_sum fun e _ => hb e).trans ?_
  rw [Finset.sum_add_distrib]
  have ht : ∑ e : Bond R, weight k (joinRadius y e.tip) =
      ∑ e : Bond R, weight k (joinRadius y e.1) := by
    rw [Fintype.sum_prod_type (fun e : Bond R => weight k (joinRadius y e.tip)),
      Fintype.sum_prod_type (fun e : Bond R => weight k (joinRadius y e.1))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Site R R))),
      Finset.sum_comm (s := (Finset.univ : Finset (Site R R)))]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp (Equiv.addRight (step R R i))
      (fun x : Site R R => weight k (joinRadius y x))
  rw [ht, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  norm_num
  have h := weight_sum_bound y hk hfit
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end
end SigmaModel.MoveSpinTrace

