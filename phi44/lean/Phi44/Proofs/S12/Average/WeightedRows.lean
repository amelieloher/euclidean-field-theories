module

public import Phi44.Proofs.S12.Average.WeightCommute
import Phi44.Proofs.S12.Average.MixedStart

/-!
# Weighted rows up to the response scale

The diagonal spin step commutes with the weight. The remaining commutators
enter the finite expansion of paper lines 4269–4288. At the response scale
the resulting bound controls the mixed row norm (line 4290).
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

public theorem matching_scale_mixed :
    ∃ B > (0 : ℝ), ∀ (Ch : ObservationChain) (j : ℕ) (_hj : j ≤ Ch.M)
    (x : TorusSite (Ch.side 0)) (F : rowSpace Ch (j + 1)),
    (∑ u, cubicNorm (Ch.extLaw (j + 1)) (fun z => F.1 z u)) ≤ B *
      (instantaneousRowNorm Ch (j + 1) F +
        instantaneousRowNorm Ch (j + 1) (spatialWeight Ch (j + 1)
          (fun y => max (torusDist x y / Ch.extEll (j + 1) - 1) 0 ^ 4) F)) := by
  obtain ⟨B, hB, hsum⟩ := coarse_mixed_row_bound
  refine ⟨B, hB, ?_⟩
  intro Ch j hj x F
  let s := Ch.extEllNat (j + 1)
  let N := Ch.extSide (j + 1)
  let h := side_zero_eq Ch (j + 1) (Nat.succ_le_succ hj)
  let : NeZero s := ⟨pow_ne_zero _ Ch.b_pos.ne'⟩
  have he' {s N L : ℕ} (h : L = s * N) (u : TorusSite N) :
      levelEmbed s u = castSite h.symm (scaleSite s u) := by
    subst L
    funext k
    simp only [levelEmbed, scaleSite, castSite, Nat.mul_comm]
  have hd {l l' : ℕ} [NeZero l] [NeZero l'] (h : l = l') (u v : TorusSite l) :
      torusDist (castSite h u) (castSite h v) = torusDist u v := by
    subst l'
    rfl
  have hcast {A B : ℕ} (h : A = B) (u : TorusSite B) : castSite h (castSite h.symm u) = u := by
    subst B
    rfl
  have hs : (s : ℝ) = Ch.extEll (j + 1) := Nat.cast_pow _ _
  have hx (u : TorusSite N) :
      torusDist x (levelEmbed s u) = torusDist (castSite h x) (scaleSite s u) := by
    rw [← hd h, he' h u, hcast]
  have hsum₁ := hsum s N (Ch.extLaw (j + 1)) (castSite h x) F.1 F.2
  have hw (z : TorusField N) (u : TorusSite N) :
      ((max (torusDist (castSite h x) (scaleSite s u) / (s : ℝ) - 1) 0 ^ 4 : ℝ) : ℂ) * F.1 z u =
      (spatialWeight Ch (j + 1)
        (fun y => max (torusDist x y / Ch.extEll (j + 1) - 1) 0 ^ 4) F).1 z u := by
    change _ = ((max (torusDist x (levelEmbed s u) / Ch.extEll (j + 1) - 1) 0 ^ 4 : ℝ) : ℂ) * F.1 z u
    rw [hx, hs]
  simp_rw [hw] at hsum₁
  exact hsum₁

private theorem commutator_absorb {B K d t W V : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hW : 0 ≤ W) (hV : V ≤ K * d) :
    B * (t ^ 3 * W + t ^ 7 * V) ≤ B * (1 + K) * (t ^ 3 * W + t ^ 7 * d) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have ha := mul_nonneg (pow_nonneg ht 3) hW
  have hb := mul_nonneg (pow_nonneg ht 7) hd
  calc
    _ ≤ t ^ 3 * W + t ^ 7 * (K * d) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hV (pow_nonneg ht 7)) _
    _ ≤ _ := by nlinarith only [ha, hb, mul_nonneg hK ha]

public theorem weighted_rows_mixed_at_scale (hS : SchurTest.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (hb : 1 < (b : ℝ)) :
    let Ch := depthChain b Q M mass g
    ∀ J : Ch.LinkFamily, ∀ C ρ D K : ℝ, 0 ≤ C → 0 < ρ → 1 ≤ D → 0 ≤ K →
    ∀ P : ∀ e, rowSpace Ch e →+ rowSpace Ch (e + 1),
    (∀ e (he : e ≤ M) F s y, (P e F).1 s y =
      Ch.linkStepExt J e he (fun z (_ : Unit) u => F.1 z u) s () y) →
    (∀ s z u y, u ≠ y → J 0 s z u y = 0) →
    (∀ j (hj : j < M) s z u y,
      |J (j + 1) s z u y| ≤ C * Real.exp (-ρ * torusDist (castSite (Ch.side_step j hj) u) (scaleSite b y))) →
    (∀ j < M, ∀ s u y, Measurable (fun z => J (j + 1) s z u y)) →
    (∀ i n (hin : i ≤ n) (_hn : n ≤ M + 1) (F : rowSpace Ch i),
      instantaneousRowNorm Ch n (propagate (fun e => rowSpace Ch e) P i n hin F) ≤
        D * (b : ℝ) ^ (n - i) * instantaneousRowNorm Ch i F) →
    ∀ j ≤ M, ∀ (x : TorusSite (Ch.side 0)) (G : ∀ e, rowSpace Ch e),
    (∀ e ≤ M, G (e + 1) = P e (G e)) →
    (∀ e, 0 < e → e ≤ j + 1 → ∀ u, Measurable (fun z => (G e).1 z u)) →
    ∀ δ > (0 : ℝ),
    (∀ e, 0 < e → e ≤ j + 1 → instantaneousRowNorm Ch e (G e) ≤ K * δ) →
    instantaneousRowNorm Ch 0 (spatialWeight Ch 0
      (fun y => max (torusDist x y / Ch.extEll (j + 1) - 1) 0 ^ 4) (G 0)) ≤ δ / (b : ℝ) ^ j →
    let q := Real.sqrt (Real.sqrt ((b : ℝ)⁻¹))
    instantaneousRowNorm Ch (j + 1) (spatialWeight Ch (j + 1)
      (fun y => max (torusDist x y / Ch.extEll (j + 1) - 1) 0 ^ 4) (G (j + 1))) ≤
        (1 + D * (b : ℝ)) * Real.exp ((D * (commutatorKernelBound C ρ * (1 + K))) *
          (1 - q ^ 3)⁻¹) * δ := by
  intro Ch J C ρ D K hC hρ hD hK P hP hdiag hlink hmeas hgrow j hj x G hrec hG δ hδ hnorm h0 q
  let R := Ch.extEll (j + 1)
  let w (y : TorusSite (Ch.side 0)) := max (torusDist x y / R - 1) 0 ^ 4
  let W e := spatialWeight Ch e w (G e)
  let E e := W (e + 1) - P e (W e)
  let B₀ := commutatorKernelBound C ρ
  have hB₀ : 0 ≤ B₀ := (commutatorKernelBound_pos hC hρ).le
  have hb₀ : 0 < (b : ℝ) := zero_lt_one.trans hb
  have hq : 0 < q := Real.sqrt_pos.2 (Real.sqrt_pos.2 (inv_pos.mpr hb₀))
  have hq₁ : q < 1 := by
    have h₁ : Real.sqrt ((b : ℝ)⁻¹) < 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (inv_nonneg.mpr hb₀.le) (inv_lt_one_of_one_lt₀ hb)
    simpa only [q, Real.sqrt_one] using Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h₁
  have hq4 : q ^ 4 = (b : ℝ)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    dsimp only [q]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.mpr hb₀.le)]
  have hp (n : ℕ) : q ^ (4 * n) = ((b : ℝ) ^ n)⁻¹ := by rw [pow_mul, hq4, inv_pow]
  have hRq (k : ℕ) (hk : k ≤ j) :
      Ch.extEll (k + 1) = R * (q ^ (j - k)) ^ 4 := by
    rw [← pow_mul, Nat.mul_comm (j - k), hp]
    change (b : ℝ) ^ k = (b : ℝ) ^ j * ((b : ℝ) ^ (j - k))⁻¹
    rw [← (show k + (j - k) = j by omega), Nat.add_sub_cancel_left, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_pos hb₀ _).ne', mul_one]
  have he (e : ℕ) (hej : e < j + 1) :
      instantaneousRowNorm Ch (e + 1) (E e) ≤ (B₀ * (1 + K)) *
        (q ^ (3 * (j + 1 - e)) * instantaneousRowNorm Ch e (W e) +
          q ^ (7 * (j + 1 - e)) * δ) := by
    cases e with
    | zero =>
      have hz : E 0 = 0 := by
        change W 1 - P 0 (W 0) = 0
        dsimp only [W]
        rw [hrec 0 (Nat.zero_le M), spin_weight_commute Ch J (P 0) (hP 0 (Nat.zero_le M)) hdiag, sub_self]
      rw [hz, show instantaneousRowNorm Ch 1 0 = 0 by simp [instantaneousRowNorm, cubicFieldNorm, sqNormField]]
      exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (pow_nonneg hq.le _) (Real.sqrt_nonneg _)) (by positivity))
    | succ k =>
      have hk : k < j := by omega
      have hkM : k < M := hk.trans_le hj
      have ht₁ := pow_le_one₀ hq.le hq₁.le (n := j - k)
      have hh := block_weight_commutator hS hCons hDom b Q M mass g hg k hkM J (P (k + 1)) (hP _ hkM)
        C ρ hC hρ (hlink k hkM) (hmeas k hkM) R (q ^ (j - k))
        (pow_pos hb₀ j) (pow_pos hq _) ht₁ (hRq k hk.le) x (G (k + 1)) (hG _ (by omega) (by omega))
      change instantaneousRowNorm Ch (k + 2)
        (spatialWeight Ch (k + 2) w (P (k + 1) (G (k + 1))) - P (k + 1) (W (k + 1))) ≤ _ at hh
      rw [← hrec (k + 1) (by omega)] at hh
      change instantaneousRowNorm Ch (k + 2) (E (k + 1)) ≤ _ at hh
      rw [show j + 1 - (k + 1) = j - k by omega,
        Nat.mul_comm 3 (j - k), Nat.mul_comm 7 (j - k), pow_mul q (j - k) 3, pow_mul q (j - k) 7]
      change _ ≤ B₀ * ((q ^ (j - k)) ^ 3 * instantaneousRowNorm Ch (k + 1) (W (k + 1)) +
        (q ^ (j - k)) ^ 7 * instantaneousRowNorm Ch (k + 1) (G (k + 1))) at hh
      exact hh.trans (commutator_absorb hB₀ hK hδ.le (pow_nonneg hq.le _) (Real.sqrt_nonneg _)
        (hnorm (k + 1) (by omega) (by omega)))
  have hw := weighted_rows_le Ch P W E (j + 1) (fun n _ => (add_sub_cancel _ _).symm)
    (A := (b : ℝ)) (B := B₀ * (1 + K)) (D := D) hb₀.le (by positivity) (zero_le_one.trans hD)
    hq hq₁ hδ (by
      refine h0.trans_eq ?_
      rw [hp, pow_succ, mul_inv, div_eq_mul_inv]
      field_simp [hb₀.ne']
    ) he (fun i n hin hn F => by
      rw [hp, div_inv_eq_mul, mul_right_comm]
      exact hgrow i n hin (hn.trans (Nat.succ_le_succ hj)) F)
    (j + 1) le_rfl
  rw [Nat.sub_self, Nat.mul_zero, pow_zero, mul_one] at hw
  exact hw

end Phi44.Proofs.Average
