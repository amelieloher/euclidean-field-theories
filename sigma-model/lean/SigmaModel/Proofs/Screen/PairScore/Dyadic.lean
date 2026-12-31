module

public import SigmaModel.Proofs.Screen.PairScore.Geometry
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Dyadic summation of the squared profile increments at L5956. -/

public section

namespace SigmaModel.ScreenPairScore

/-- Summation over clipped dyadic shells, with a uniform quadratic volume factor. -/
theorem dyadic_shell_sum {t w : ℕ} (X : Finset (Site t w)) (y : Site t w)
    {R M : ℕ} (hR : 0 < R)
    (e : Site t w → ℝ)
    (hsupp : ∀ x, siteMaxDist y x < R ∨ M < siteMaxDist y x → e x = 0)
    (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hle : ∀ x k, R * 2^k ≤ siteMaxDist y x → siteMaxDist y x < R * 2^(k+1) →
      e x ≤ b k) :
    let N := Nat.log 2 (M / R)
    ∑ x ∈ X, e x ≤ ∑ k ∈ Finset.range (N+1), 25 * (R * 2^k : ℕ)^2 * b k := by
  classical
  intro N
  let S (k : ℕ) := X.filter fun x => siteMaxDist y x < R * 2^(k+1)
  have hcard (k : ℕ) : (S k).card ≤ 25 * (R * 2^k)^2 := by
    let a := R * 2^k
    have ha : 0 < a := by dsimp [a]; positivity
    have hsub : S k ⊆ X.filter (fun x => siteMaxDist y x ≤ 2*a) := by
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      rw [pow_succ, ← mul_assoc, mul_comm (R * 2^k)] at hh
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hh.le⟩
    refine ((Finset.card_le_card hsub).trans (clipped_ball_card X y (2*a))).trans ?_
    exact (Nat.pow_le_pow_left (show 2*(2*a)+1 ≤ 5*a by omega) 2).trans_eq (by ring)
  have hpoint (x : Site t w) (hx : x ∈ X) :
      e x ≤ ∑ k ∈ Finset.range (N+1), if x ∈ S k then b k else 0 := by
    by_cases h : siteMaxDist y x < R ∨ M < siteMaxDist y x
    · rw [hsupp x h]
      exact Finset.sum_nonneg fun k _ => by split; exact hb _; exact le_rfl
    have hd : R ≤ siteMaxDist y x ∧ siteMaxDist y x ≤ M := by omega
    let k := Nat.log 2 (siteMaxDist y x / R)
    have hq : 0 < siteMaxDist y x / R := Nat.div_pos hd.1 hR
    have hk : k ≤ N := Nat.log_mono_right (Nat.div_le_div_right hd.2)
    have h₁ : R * 2^k ≤ siteMaxDist y x := by
      simpa [k, mul_comm] using (Nat.le_div_iff_mul_le hR).mp
        (Nat.pow_log_le_self 2 hq.ne')
    have h₂ : siteMaxDist y x < R * 2^(k+1) := by
      have h' := (Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
        (siteMaxDist y x / R))
      simpa [mul_comm, k] using h'
    refine (hle x k h₁ h₂).trans ?_
    have hs : x ∈ S k := Finset.mem_filter.mpr ⟨hx,h₂⟩
    calc
      b k = (if x ∈ S k then b k else 0) := by simp [hs]
      _ ≤ _ := Finset.single_le_sum (f := fun j => if x ∈ S j then b j else 0)
        (fun j _ => by split; exact hb _; exact le_rfl)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  calc
    _ ≤ ∑ x ∈ X, ∑ k ∈ Finset.range (N+1), if x ∈ S k then b k else 0 :=
      Finset.sum_le_sum hpoint
    _ = ∑ k ∈ Finset.range (N+1), ∑ x ∈ X, if x ∈ S k then b k else 0 :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.sum_filter]
      have heq : X.filter (fun x => x ∈ S k) = S k := by
        ext x
        simp [S]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hb k)
      exact_mod_cast hcard k

end SigmaModel.ScreenPairScore

