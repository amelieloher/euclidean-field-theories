module

public import Phi44.Proofs.S8a.Expand.Envelope
import Phi44.Proofs.S8a.Expand.Average
import Phi44.Proofs.S8a.Expand.Jets
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Tactic.Linarith

/-! Recover the derivatives at zero from the reference averages, as in line 1846. -/

open Finset MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.Expand

variable {N : ℕ} [NeZero N] {r : ℝ} {H : TorusField N → ℝ}

private noncomputable def taylorCost (r : ℝ) : ℝ := 80 * (max 1 (convexExpMass r)) ^ 8

private theorem taylorCost_nonneg (r : ℝ) : 0 ≤ taylorCost r := by
  unfold taylorCost
  positivity

private theorem segment_difference (hH : ContDiff ℝ 8 H) (hr : 0 < r)
    {k : ℕ} (hk : k < 8) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (htop : DerivBound r 8 H ε)
    (hval : ∀ j, k < j → j < 8 → ∀ ys : Fin j → TorusSite N, |derivEntry j H 0 ys| ≤ B * env r 1 ys)
    (φ : TorusField N) (xs : Fin k → TorusSite N) :
    |derivEntry k H φ xs - derivEntry k H 0 xs| ≤
      taylorCost r * (B + ε) * envGrowth r 1 xs φ := by
  let n := 7 - k
  have hn : k + (n + 1) = 8 := by dsimp [n]; omega
  let V := envGrowth r 1 xs φ
  have hV : 0 ≤ V := by
    unfold V envGrowth
    simp only [Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ => Real.exp_nonneg _)
  let M := max 1 (convexExpMass r)
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hpow (j : ℕ) (hj : j ≤ 8) : convexExpMass r ^ j ≤ M ^ 8 :=
    (pow_le_pow_left₀ (convexExpMass_pos hr).le (le_max_right _ _) _).trans (pow_le_pow_right₀ hM hj)
  have hpoly (j : ℕ) (hj : j < n) :
      |(↑(j + 1).factorial : ℝ)⁻¹ * segmentJet H xs φ (j + 1) 0| ≤ B * (8 * M ^ 8) * V := by
    refine (segment_coeff_bound hr hB (hval _ (by omega) (by omega)) xs φ).trans ?_
    have hj' : (j + 1 : ℝ) ≤ 8 := by exact_mod_cast (show j + 1 ≤ 8 by omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hj' (hpow j (by omega)) (pow_nonneg (convexExpMass_pos hr).le _) (by norm_num)) hB) hV
  have hrem := segment_remainder_bound hH hn.le hr hε (show DerivBound r (k + (n + 1)) H ε by rwa [hn]) xs φ
  have hrem' : |∫ s in (0 : ℝ)..1, (1 - s) ^ n / n.factorial * segmentJet H xs φ (n + 1) s| ≤
      ε * (9 * M ^ 8) * V := by
    refine hrem.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε) hV)
    have h9 : (n + 2 : ℝ) ≤ 9 := by exact_mod_cast (show n + 2 ≤ 9 by dsimp [n]; omega)
    exact mul_le_mul h9 (hpow (n + 1) (by omega)) (pow_nonneg (convexExpMass_pos hr).le _) (by norm_num)
  have hsum : |∑ j ∈ range n, (↑(j + 1).factorial : ℝ)⁻¹ * segmentJet H xs φ (j + 1) 0| ≤
      n * (B * (8 * M ^ 8) * V) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum fun j hj => hpoly j (mem_range.mp hj)).trans_eq (by simp)
  have ht := segment_taylor hH hn.le xs φ
  rw [sum_range_succ', show (↑(0 : ℕ).factorial : ℝ)⁻¹ * segmentJet H xs φ 0 0 =
      derivEntry k H 0 xs by simp [segmentJet, segmentIndices]] at ht
  have heq : derivEntry k H φ xs - derivEntry k H 0 xs =
      (∑ j ∈ range n, (↑(j + 1).factorial : ℝ)⁻¹ * segmentJet H xs φ (j + 1) 0) +
        ∫ s in (0 : ℝ)..1, (1 - s) ^ n / n.factorial * segmentJet H xs φ (n + 1) s := by
    linarith only [ht]
  rw [heq]
  refine (abs_add_le ..).trans ((add_le_add hsum hrem').trans ?_)
  have hn8 : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by dsimp [n]; omega)
  have hnb : n * (B * (8 * M ^ 8) * V) ≤ 8 * (B * (8 * M ^ 8) * V) :=
    mul_le_mul_of_nonneg_right hn8 (by positivity)
  have hf : n * (B * (8 * M ^ 8) * V) + ε * (9 * M ^ 8) * V ≤
      (80 * M ^ 8) * (B + ε) * V := by
    refine (add_le_add hnb (le_refl _)).trans ?_
    have hp : 0 ≤ M ^ 8 * V := mul_nonneg (pow_nonneg hM0 _) hV
    have hc : 8 * (B * 8) + ε * 9 ≤ 80 * (B + ε) := by linarith only [hB, hε]
    convert mul_le_mul_of_nonneg_right hc hp using 1 <;> ring
  exact hf

/-- Uniform recovery of all entries from the three even averages and the order-eight bound. -/
public theorem derivatives_of_averages {r D E : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (μ : Measure (TorusField N)) [IsProbabilityMeasure μ],
      (∀ z, Integrable (fun φ => Real.exp |φ z|) μ) →
      (∀ z, (∫ φ, Real.exp |φ z| ∂μ) ≤ E) →
      ∀ (H : TorusField N → ℝ), ContDiff ℝ 8 H → (∀ φ, H (-φ) = H φ) →
      ∀ ε : ℝ, 0 ≤ ε → DerivBound r 8 H ε →
      (∀ k, 1 ≤ k → k < 8 → Even k → ∀ xs : Fin k → TorusSite N,
        Integrable (fun φ => derivEntry k H φ xs) μ ∧
        |∫ φ, derivEntry k H φ xs ∂μ| ≤ D * ε * env r 1 xs) →
      ∀ k, 1 ≤ k → k ≤ 8 → DerivBound r k H (C * ε) := by
  let A := taylorCost r
  let M := convexExpMass r
  let P := max 1 M
  let L := 1 + D + 2 * A * (1 + E * M)
  have hA : 0 ≤ A := taylorCost_nonneg _
  have hM : 0 ≤ M := (convexExpMass_pos hr).le
  have hL : 1 ≤ L := by
    dsimp [L]
    linarith only [hD, show 0 ≤ 2 * A * (1 + E * M) by positivity]
  have hL0 := zero_le_one.trans hL
  refine ⟨L ^ 8 * P, mul_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro N _ μ _ he hm H hH heven ε hε htop havg k hk hk8
  have hPε : 0 ≤ P * ε := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hε
  have hεP : ε ≤ P * ε := le_mul_of_one_le_left hε (le_max_left _ _)
  have hb (s : ℕ) (hs : s ≤ 7) :
      ∀ j, 1 ≤ j → j ≤ 8 → 8 - j ≤ s →
        (∀ xs : Fin j → TorusSite N, |derivEntry j H 0 xs| ≤ L ^ s * (P * ε) * env r 1 xs) ∧
        DerivBound r j H (L ^ s * (P * ε)) := by
    induction s with
    | zero =>
      intro j hj hj8 hsj
      have heq : j = 8 := by omega
      subst j
      simp only [pow_zero, one_mul]
      refine ⟨fun xs => (htop 0 xs).trans ?_, fun φ xs => (htop φ xs).trans ?_⟩
      · calc
          _ ≤ ε * (M * env r 1 xs) := mul_le_mul_of_nonneg_left (convex_growth_zero_le r hr xs) hε
          _ = (M * ε) * env r 1 xs := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
            (convex_env_nonneg _ _)
      · exact mul_le_mul_of_nonneg_right hεP
          ((convex_env_nonneg _ _).trans (convex_env_le_growth _ _ _))
    | succ s ih =>
      intro j hj hj8 hsj
      by_cases hlt : 8 - j ≤ s
      · obtain ⟨h0, hall⟩ := ih (by omega) j hj hj8 hlt
        have hle : L ^ s * (P * ε) ≤ L ^ (s + 1) * (P * ε) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (Nat.le_succ _)) hPε
        refine ⟨fun xs => (h0 xs).trans ?_, fun φ xs => (hall φ xs).trans ?_⟩
        · exact mul_le_mul_of_nonneg_right hle (convex_env_nonneg _ _)
        · exact mul_le_mul_of_nonneg_right hle ((convex_env_nonneg _ _).trans (convex_env_le_growth _ _ _))
      · have hjlt : j < 8 := by omega
        let B := L ^ s * (P * ε)
        have hB : 0 ≤ B := mul_nonneg (pow_nonneg hL0 _) hPε
        have hεB : ε ≤ B := hεP.trans (le_mul_of_one_le_left hPε (one_le_pow₀ hL))
        have hdiff (φ : TorusField N) (xs : Fin j → TorusSite N) :
            |derivEntry j H φ xs - derivEntry j H 0 xs| ≤ (2 * A * B) * envGrowth r 1 xs φ := by
          refine (segment_difference hH hr hjlt hB hε htop (fun i hi hi8 =>
            (ih (by omega) i (by omega) hi8.le (by omega)).1) φ xs).trans ?_
          apply mul_le_mul_of_nonneg_right _ ((convex_env_nonneg _ _).trans (convex_env_le_growth _ _ _))
          change A * (B + ε) ≤ 2 * A * B
          nlinarith only [mul_le_mul_of_nonneg_left hεB hA]
        have h0 (xs : Fin j → TorusSite N) :
            |derivEntry j H 0 xs| ≤ (D + 2 * A * (E * M)) * B * env r 1 xs := by
          rcases Nat.even_or_odd j with hjEven | hjOdd
          · obtain ⟨hi, ha⟩ := havg j hj hjlt hjEven xs
            let F := fun φ => derivEntry j H φ xs - derivEntry j H 0 xs
            have hiF : Integrable F μ := hi.sub (integrable_const _)
            have hFa := average_envelope hr (by positivity : 0 ≤ 2 * A * B) hE xs he hm hiF (fun φ => hdiff φ xs)
            have hFeq : (∫ φ, F φ ∂μ) = (∫ φ, derivEntry j H φ xs ∂μ) - derivEntry j H 0 xs := by
              rw [show (∫ φ, F φ ∂μ) = ∫ φ, derivEntry j H φ xs - derivEntry j H 0 xs ∂μ from rfl,
                integral_sub hi (integrable_const _)]
              simp
            rw [hFeq] at hFa
            calc
              _ ≤ |∫ φ, derivEntry j H φ xs ∂μ| +
                  |(∫ φ, derivEntry j H φ xs ∂μ) - derivEntry j H 0 xs| := by
                simpa only [sub_zero, zero_sub, abs_neg] using
                  (abs_sub_le (0 : ℝ) (∫ φ, derivEntry j H φ xs ∂μ) (derivEntry j H 0 xs))
              _ ≤ D * ε * env r 1 xs + (2 * A * B) * (E * M) * env r 1 xs := add_le_add ha hFa
              _ ≤ _ := by
                have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεB hD) (convex_env_nonneg r xs)
                linarith only [h1]
          · rw [even_entry_odd_zero hH hj8 heven hjOdd, abs_zero]
            exact mul_nonneg (by positivity) (convex_env_nonneg _ _)
        have hcost : (D + 2 * A * (E * M)) * B + 2 * A * B ≤ L ^ (s + 1) * (P * ε) := by
          rw [pow_succ]
          have hp : 0 ≤ B := hB
          dsimp only [L, B] at *
          nlinarith only [hp]
        refine ⟨fun xs => (h0 xs).trans ?_, fun φ xs => ?_⟩
        · apply mul_le_mul_of_nonneg_right _ (convex_env_nonneg _ _)
          linarith only [hcost, show 0 ≤ 2 * A * B by positivity]
        · calc
            _ ≤ |derivEntry j H φ xs - derivEntry j H 0 xs| + |derivEntry j H 0 xs| := by
              simpa only [sub_add_cancel] using
                (abs_add_le (derivEntry j H φ xs - derivEntry j H 0 xs) (derivEntry j H 0 xs))
            _ ≤ (2 * A * B) * envGrowth r 1 xs φ +
                ((D + 2 * A * (E * M)) * B) * envGrowth r 1 xs φ :=
              add_le_add (hdiff φ xs)
                ((h0 xs).trans (mul_le_mul_of_nonneg_left (convex_env_le_growth r xs φ) (by positivity)))
            _ ≤ _ := by
              rw [← add_mul]
              exact mul_le_mul_of_nonneg_right (by linarith only [hcost])
                ((convex_env_nonneg _ _).trans (convex_env_le_growth _ _ _))
  intro φ xs
  refine ((hb 7 le_rfl k hk hk8 (by omega)).2 φ xs).trans ?_
  rw [mul_assoc (L ^ 8) P ε]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) hPε)
    ((convex_env_nonneg _ _).trans (convex_env_le_growth _ _ _))

end Phi44.Proofs.Expand
