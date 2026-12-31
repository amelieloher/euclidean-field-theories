module

public import Phi44Eps.Proofs.S9.LogZ.BoxFlow
public import Phi44Eps.Proofs.S9.LogZ.Box
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S5.Sources.Test

/-!
# Convergent majorants of the two sums in the flow equation

Paper `paper/phi44eps.tex`, line 3171: "For `R` in a compact interval the cumulants at a source decay uniformly". The terms of the loop decay in both sites. A product of two cumulants decays in both sites if
both factors contain a direction `q_i`. If one factor is a mean, which can grow with the site, the decay of the kernel in `x - y` and that of the other factor give the convergence.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LogZ

private theorem summable_exp {κ : ℝ} (hκ : 0 < κ) : Summable fun x : Site => Real.exp (-(κ * siteNorm x)) :=
  (SourceLimit.summable_exp_mul_pow hκ 0).congr fun x => by rw [pow_zero, mul_one]

private theorem summable_exp_prod {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ') (C : ℝ) :
    Summable fun p : Site × Site => C * (Real.exp (-(κ * siteNorm p.1)) * Real.exp (-(κ' * siteNorm p.2))) :=
  ((summable_exp hκ).mul_of_nonneg (summable_exp hκ') (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le).mul_left C

/-- A growing factor at `x`, a decaying one at `y`, and the decay in `x - y`. -/
private theorem exp_le {k κ : ℝ} (x y : Site) {s : ℝ} (hs0 : 0 ≤ s) (hsk : s ≤ k) (hsκ : s ≤ κ / 2) :
    Real.exp (-(k * siteNorm (x - y))) * (Real.exp (s / 2 * siteNorm x) * Real.exp (-(κ * siteNorm y))) ≤
      Real.exp (-(s / 2 * siteNorm x)) * Real.exp (-(κ / 2 * siteNorm y)) := by
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := Sources.siteNorm_add_le (x - y) y
  rw [sub_add_cancel] at h1
  have h2 := mul_le_mul_of_nonneg_right hsk (FiniteSet.siteNorm_nonneg (x - y))
  have h3 := mul_le_mul_of_nonneg_left h1 hs0
  have h4 := mul_le_mul_of_nonneg_right hsκ (FiniteSet.siteNorm_nonneg y)
  linarith

variable {c D k A : ℝ} {l : ℕ} {q : Fin l → Field}

/-- The bound of a kernel. -/
private theorem kernel_le_const (hk : 0 < k) (hA : 0 ≤ A) {K : Site → ℝ} (hK : ∀ z, |K z| ≤ A * Real.exp (-(k * siteNorm z))) (z : Site) : |K z| ≤ A :=
  (hK z).trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk.le (FiniteSet.siteNorm_nonneg z)))))

/-- **The majorant of the loop.** -/
theorem exists_trace_majorant (hc : 0 < c) (hD : 0 ≤ D) (hk : 0 < k) (hA : 0 ≤ A) (hl : 1 ≤ l) (hq : ∀ i, (q i).support.Finite) :
    ∃ M : Site × Site → ℝ, Summable M ∧ ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D →
      ∀ K : Site → ℝ, (∀ z, |K z| ≤ A * Real.exp (-(k * siteNorm z))) → ∀ p, |traceTerm K (boxLaw g b J Λ h) q p| ≤ M p := by
  obtain ⟨κ, hκ, C, hC, H⟩ := exists_decay_two hc hD hl hq
  refine ⟨_, summable_exp_prod hκ hκ (A * C), fun g b J Λ h hJ K hK p => ?_⟩
  rw [traceTerm, abs_mul, mul_assoc]
  exact mul_le_mul (kernel_le_const hk hA hK _) (H g b J Λ h hJ p.1 p.2) (abs_nonneg _) hA

/-- **The majorants of the products.** -/
theorem exists_drift_majorant (hc : 0 < c) (hD : 0 ≤ D) (hk : 0 < k) (hA : 0 ≤ A) (hl : 1 ≤ l) (hq : ∀ i, (q i).support.Finite) (a : ℝ) (I : Finset (Fin l)) :
    ∃ M : Site × Site → ℝ, Summable M ∧ ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D → HasGrowth a 1 h →
      ∀ K : Site → ℝ, (∀ z, |K z| ≤ A * Real.exp (-(k * siteNorm z))) → ∀ p, |driftTerm K (boxLaw g b J Λ h) q I p| ≤ M p := by
  have hcard : #I + #Iᶜ = l := by rw [card_add_card_compl, Fintype.card_fin]
  -- the rate for a factor that is a mean
  have rate {κ : ℝ} (hκ : 0 < κ) : ∃ s : ℝ, 0 < s ∧ s ≤ k ∧ s ≤ κ / 2 ∧ s / 2 ≤ c :=
    ⟨min (min k c) (κ / 2), lt_min (lt_min hk hc) (half_pos hκ), (min_le_left _ _).trans (min_le_left _ _), min_le_right _ _, by
      have h1 : min (min k c) (κ / 2) ≤ c := (min_le_left _ _).trans (min_le_right _ _)
      linarith⟩
  rcases Nat.eq_zero_or_pos #I with h0 | h0
  · obtain ⟨κ, hκ, C, hC, H⟩ := exists_decay_one hc hD (m := #Iᶜ) (by omega) (u := fun j => q (Iᶜ.orderEmbOfFin rfl j)) fun j => hq _
    obtain ⟨s, hs, hsk, hsκ, hsc⟩ := rate hκ
    obtain ⟨B, hB, H'⟩ := exists_mean_bound (c := c) hD (half_pos hs) hsc a h0 fun j => q (I.orderEmbOfFin rfl j)
    refine ⟨_, summable_exp_prod (half_pos hs) (half_pos hκ) (A * B * C), fun g b J Λ h hJ hh K hK p => ?_⟩
    have h1 := mul_le_mul (mul_le_mul (hK (p.1 - p.2)) (H' g b J Λ h hJ hh p.1) (abs_nonneg _) (by positivity)) (H g b J Λ h hJ p.2) (abs_nonneg _) (by positivity)
    rw [← abs_mul, ← abs_mul] at h1
    refine h1.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (exp_le p.1 p.2 hs.le hsk hsκ) (by positivity : 0 ≤ A * B * C)))
  rcases Nat.eq_zero_or_pos #Iᶜ with h0' | h0'
  · obtain ⟨κ, hκ, C, hC, H⟩ := exists_decay_one hc hD (m := #I) h0 (u := fun j => q (I.orderEmbOfFin rfl j)) fun j => hq _
    obtain ⟨s, hs, hsk, hsκ, hsc⟩ := rate hκ
    obtain ⟨B, hB, H'⟩ := exists_mean_bound (c := c) hD (half_pos hs) hsc a h0' fun j => q (Iᶜ.orderEmbOfFin rfl j)
    refine ⟨_, summable_exp_prod (half_pos hκ) (half_pos hs) (A * B * C), fun g b J Λ h hJ hh K hK p => ?_⟩
    have h1 := mul_le_mul (mul_le_mul (hK (p.1 - p.2)) (H g b J Λ h hJ p.1) (abs_nonneg _) (by positivity)) (H' g b J Λ h hJ hh p.2) (abs_nonneg _) (by positivity)
    rw [← abs_mul, ← abs_mul, Sources.siteNorm_sub_comm] at h1
    refine h1.trans ((le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (exp_le p.2 p.1 hs.le hsk hsκ) (by positivity : 0 ≤ A * B * C)).trans_eq (by ring)))
  · obtain ⟨κ, hκ, C, hC, H⟩ := exists_decay_one hc hD (m := #I) h0 (u := fun j => q (I.orderEmbOfFin rfl j)) fun j => hq _
    obtain ⟨κ', hκ', C', hC', H'⟩ := exists_decay_one hc hD (m := #Iᶜ) h0' (u := fun j => q (Iᶜ.orderEmbOfFin rfl j)) fun j => hq _
    refine ⟨_, summable_exp_prod hκ hκ' (A * C * C'), fun g b J Λ h hJ _ K hK p => ?_⟩
    have h1 := mul_le_mul (mul_le_mul (kernel_le_const hk hA hK (p.1 - p.2)) (H g b J Λ h hJ p.1) (abs_nonneg _) hA) (H' g b J Λ h hJ p.2) (abs_nonneg _) (by positivity)
    rw [← abs_mul, ← abs_mul] at h1
    exact h1.trans_eq (by ring)

end Phi44Eps.Proofs.LogZ
