module

public import Phi44.Proofs.S1011.Cov.PositionAnnularBound
public import Phi44.Proofs.S1011.Cov.PositionDecomposition
public import Phi44.Proofs.S1011.Cov.PositionFourier
public import Phi44.Proofs.S1011.Cov.PositionSeries
import Phi44.Proofs.S1011.Cov.LiftIntegral

/-! The Fourier sum in lines 3219–3234 of the paper. -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Finset Set
open scoped Topology

/-- The spatial estimate after the momentum estimate and the directional
slice representations. Its constant is uniform in the critical coupling
and in the Fourier site. -/
public theorem covariance_position_estimate {b : ℕ} (hb : 8 ≤ b)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ B > (0 : ℝ), ∀ {g : ℝ}, g ≤ 1 →
      ∀ {u v : ℕ → ℝ}, (∀ i, 0 ≤ u i) → (∀ i, |v i - 1| ≤ 1 / 4) →
      (∀ j i : ℕ, u j ≤ (1 + K * g * |(j : ℝ) - i|) * u i ∧
        |(v j)⁻¹ - (v i)⁻¹| ≤ K * (1 + |(j : ℝ) - i|) ^ 2 * u i ^ 2) →
      ∀ {G : (Fin 4 → ℝ) → ℝ}, Measurable G → IsCriticalSpectralDensity g G →
      (∀ j : Fin 4, ∀ᵐ q : Fin 3 → ℝ,
        IsPoissonSlice (fun t => G (covariance_directionCoordinates j (q, t))) (j = 0)) →
      IntegrableOn (fun p : Fin 4 → ℝ => (latticeSymbol p)⁻¹) brillouinZone →
      (∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone →
        let i := momentumLevel b (euclidNorm p)
        |latticeSymbol p * G p - (v i)⁻¹| ≤ C * u i ^ 2) →
      ∀ (m : ℕ) (x : Site), (∀ i, 0 ≤ x i) → siteNorm x ≤ 2 * (x 0 : ℝ) →
        (b : ℝ) ^ m ≤ siteNorm x → siteNorm x < (b : ℝ) ^ (m + 1) →
        |twoPoint g x - latticeGreen x / v m| ≤ B * u m ^ 2 / siteNorm x ^ 2 := by
  let β := (b : ℝ)
  have hβ : 8 ≤ β := by
    change (8 : ℝ) ≤ (b : ℝ)
    exact_mod_cast hb
  have hβ₁ : 1 < β := by linarith only [hβ]
  have hβ₀ : 0 < β := zero_lt_one.trans hβ₁
  obtain ⟨θ, hθ, hθI, hθ₁, hθz, _⟩ := covariance_radial_cutoff hβ₁
  obtain ⟨lift, hL, hLI, hLz, hL₁, hLper⟩ := covariance_lift_cutoff
  obtain ⟨h0, hs0, h1, hs1⟩ := covariance_reference_cutoffs hβ₁ hL hθ hLz hθ₁ hθz
  obtain ⟨B0, hB0, hb0⟩ := covariance_position_annular_bound hβ false
    (covariance_referenceSupport_compact β false) (fun _ hp => hp.1)
    (fun h => Bool.noConfusion h) (fun _ _ hp => hp.2.2 rfl) h0 hs0
  obtain ⟨B1, hB1, hb1⟩ := covariance_position_annular_bound hβ true
    (covariance_referenceSupport_compact β true) (fun _ hp => hp.1)
    (fun _ _ hp => hp.2.1 rfl) (fun h => Bool.noConfusion h) h1 hs1
  obtain ⟨S, hS, hseries⟩ := covariance_position_series hβ₁
  let A := C * (1 + 2 * K) ^ 2 + 9 * K
  let D := A * (1 + K) ^ 2 + K
  let M := max B0 B1
  let B := M * D * S + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 ≤ M := hB0.le.trans (le_max_left _ _)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro g hg u v hu hv hflow G hGm hG hP hfree hmom m x hx hx₀ hlo hhi
  let r := siteNorm x
  have hr : 0 < r := (pow_pos hβ₀ _).trans_le hlo
  let l (i : ℕ) := (β ^ i)⁻¹
  have hl (i : ℕ) : 0 < l i := inv_pos.mpr (pow_pos hβ₀ _)
  have hl₁ (i : ℕ) : l i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hβ₁.le)
  have hlh (i : ℕ) (hi : i ≠ 0) : l i ≤ β⁻¹ := by
    apply inv_anti₀ hβ₀
    simpa only [pow_one] using pow_le_pow_right₀ hβ₁.le (Nat.one_le_iff_ne_zero.mpr hi)
  have hvl (i : ℕ) : 3 / 4 ≤ v i := by linarith only [(abs_le.mp (hv i)).1]
  have hvu (i : ℕ) : v i ≤ 5 / 4 := by linarith only [(abs_le.mp (hv i)).2]
  have hanno := covariance_periodic_annulus (by omega : 3 ≤ b) hG
    (covariance_position_annulus (by omega : 3 ≤ b) hC hK hg hu hflow hmom)
  have htest (i : ℕ) : ∀ᵐ p : Fin 4 → ℝ,
      β⁻¹ ^ 6 < (l i)⁻¹ ^ 2 * latticeSymbol p →
      (i ≠ 0 → (l i)⁻¹ ^ 2 * latticeSymbol p < β ^ 4 / 4) →
      |latticeSymbol p * G p - (v i)⁻¹| ≤ A * u i ^ 2 := by
    filter_upwards [hanno] with p hp
    simpa only [l, inv_inv, ← pow_mul, Nat.mul_comm i 2] using hp i
  let a := (v m)⁻¹
  let F (p : Fin 4 → ℝ) := exp (I * (momentumDot p x : ℂ)) * ((G p - a * (latticeSymbol p)⁻¹ : ℝ) : ℂ)
  let f (i : ℕ) (p : Fin 4 → ℝ) := (covariance_scaleCutoff β lift θ i p : ℂ) * F p
  have hphase (i : ℕ) (p : Fin 4 → ℝ) : f i p =
      exp (I * (momentumDot p x : ℂ)) *
        ((covariance_scaleCutoff β lift θ i p * (G p - a * (latticeSymbol p)⁻¹) : ℝ) : ℂ) := by
    simp only [f, F, ofReal_mul]
    ring
  have hdecay (i : ℕ) :
      l i ^ 2 * min 1 ((l i * r)⁻¹ ^ 3) = covariance_annulusDecay β r i := by
    rw [covariance_annulusDecay]
    simp only [l, mul_inv, inv_inv, div_eq_mul_inv]
  have hscale (i : ℕ) :
      Integrable (f i) ∧ ‖∫ p, f i p‖ ≤ M * (A * u i ^ 2 + |(v i)⁻¹ - a|) * covariance_annulusDecay β r i := by
    let W := A * u i ^ 2 + |(v i)⁻¹ - a|
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have hdec : 0 ≤ covariance_annulusDecay β r i := by
      rw [← hdecay]
      exact mul_nonneg (sq_nonneg _) (le_min zero_le_one (by positivity))
    have hE : 0 ≤ A * u i ^ 2 := by positivity
    by_cases hi : i = 0
    · subst i
      have hh := hb0 (hl 0) (hl₁ 0) (fun h => Bool.noConfusion h)
        (fun _ => by simp [l]) hGm hP (a := a) (hvl 0) (hvu 0) hE
        (by simpa only [Bool.false_eq_true, false_implies, ne_eq, not_true_eq_false] using htest 0)
        x hx hx₀ hr
      have hh' : Integrable (f 0) ∧
          ‖∫ p, f 0 p‖ ≤ B0 * W * covariance_annulusDecay β r 0 := by
        simpa only [show f 0 = _ from funext (hphase 0), covariance_scaleCutoff, ite_true, l, pow_zero, inv_one, one_smul,
          ← mul_assoc, ← hdecay, W, r] using hh
      exact ⟨hh'.1, hh'.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hW) hdec)⟩
    · have hh := hb1 (hl i) (hl₁ i) (fun _ => hlh i hi) (fun h => Bool.noConfusion h)
        hGm hP (a := a) (hvl i) (hvu i) hE
        (by filter_upwards [htest i] with p hp hlo hhi; exact hp hlo (fun _ => hhi rfl)) x hx hx₀ hr
      have hh' : Integrable (f i) ∧
          ‖∫ p, f i p‖ ≤ B1 * W * covariance_annulusDecay β r i := by
        simpa only [show f i = _ from funext (hphase i), covariance_scaleCutoff, ite_eq_right hi, l, inv_inv,
          ← mul_assoc, ← hdecay, W, r] using hh
      exact ⟨hh'.1, hh'.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hW) hdec)⟩
  have hweight (i : ℕ) :
      A * u i ^ 2 + |(v i)⁻¹ - a| ≤ D * u m ^ 2 * (1 + |(i : ℝ) - m|) ^ 2 := by
    let d := |(i : ℝ) - m|
    have hd : 0 ≤ d := abs_nonneg _
    have hgd : g * d ≤ d := mul_le_of_le_one_left hd hg
    have hcoef : 1 + K * g * d ≤ (1 + K) * (1 + d) := by
      have hk := mul_le_mul_of_nonneg_left hgd hK
      nlinarith only [hk, hd, hK]
    have hcoupl := (hflow i m).1.trans (mul_le_mul_of_nonneg_right hcoef (hu m))
    have hsq := pow_le_pow_left₀ (hu i) hcoupl 2
    calc
      _ ≤ A * (((1 + K) * (1 + d)) * u m) ^ 2 + K * (1 + d) ^ 2 * u m ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hsq hA) (hflow i m).2
      _ = _ := by dsimp only [D, d]; ring
  obtain ⟨hI, hper, hfourier⟩ := covariance_position_fourier hG hfree a x
  obtain ⟨hliftI, hliftEq⟩ := covariance_lift_integral hL.continuous hLI hLz hLper hI hper
  have hlim := covariance_scale_integrals_tendsto hβ₁ hθ.continuous hθI hL₁ hθz hliftI
  have hlim' : Tendsto (fun N => ∑ i ∈ range (N + 1), ∫ p, f i p) atTop
      (𝓝 (∫ p in brillouinZone, F p)) := by
    rw [← hliftEq]
    convert hlim using 1
    funext N
    rw [← integral_finsetSum _ (fun i _ => (hscale i).1)]
    congr 1
    funext p
    simp only [f, sum_mul, F]
  let w (i : ℕ) := (1 + |(i : ℝ) - m|) ^ 2 * covariance_annulusDecay β r i
  obtain ⟨hw, hwB⟩ := hseries m r hlo hhi
  have hw₀ (i : ℕ) : 0 ≤ w i := by
    dsimp only [w]
    rw [← hdecay]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (le_min zero_le_one (by positivity)))
  have hsum (N : ℕ) : ‖∑ i ∈ range (N + 1), ∫ p, f i p‖ ≤ B * u m ^ 2 / r ^ 2 := by
    calc
      _ ≤ ∑ i ∈ range (N + 1), ‖∫ p, f i p‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range (N + 1), (M * D * u m ^ 2) * w i := by
        apply sum_le_sum
        intro i _
        refine (hscale i).2.trans ?_
        have hdi : 0 ≤ covariance_annulusDecay β r i := by
          rw [← hdecay]
          exact mul_nonneg (sq_nonneg _) (le_min zero_le_one (by positivity))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hweight i) hM) hdi).trans_eq
          (by dsimp only [w]; ring)
      _ ≤ (M * D * u m ^ 2) * (S / r ^ 2) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((hw.sum_le_tsum _ (fun i _ => hw₀ i)).trans hwB) (by positivity)
      _ = (M * D * S) * u m ^ 2 / r ^ 2 := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
  have hnorm := le_of_tendsto hlim'.norm (Eventually.of_forall hsum)
  rw [div_eq_mul_inv, mul_comm (latticeGreen x)]
  exact hfourier.trans hnorm

end Phi44.Proofs
