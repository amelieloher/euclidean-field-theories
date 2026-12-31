module

public import SigmaModel.Proofs.Range.SlowWave.Pairings

/-!
# SlowSpinWave from SlowAverageSpin (P2:L141; Paper 1, L154)

Distinct momenta are orthogonal at all times, so the normalised autocorrelation of the average spin is a convex
combination of those of the spin waves. Some wave keeps the same fraction at the final time, and by monotonicity
at all earlier times.
-/

public section

open MeasureTheory
open scoped InnerProductSpace
open SigmaModel.MobUpperProfile

namespace SigmaModel

namespace SlowWave

variable {R n : ℕ} [NeZero R]

/-- The autocorrelation of the average is a combination of those of the spin waves. The weights are nonnegative
and do not depend on the time. -/
theorem average_waves (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hR : 3 ≤ R) (o : Site R R) (m : ℕ) :
    ∃ w : Site R R → ℝ, (∀ k, 0 ≤ w k) ∧ ∀ t : ℝ,
      autoCorrelation (torusLaw β R R n) (averageSpinMap o m ⟨0, by omega⟩) t =
        ∑ k, w k * autoCorrelation (torusLaw β R R n) (spinWaveMap k) t := by
  classical
  let μ := torusLaw β R R n
  let i₀ : Fin n := ⟨0, by omega⟩
  let v (x : Site R R) := coordL2 μ x i₀
  let c (x : Site R R) : ℂ := if x ∈ square o m then ((square o m).card : ℂ)⁻¹ else 0
  have hS : toL2 μ (averageSpinMap o m i₀) = ∑ x, c x • v x := by
    rw [averageSpin_eq, Finset.smul_sum]
    simp only [c, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  let N : ℝ := ((R * R : ℕ) : ℝ) ^ 2
  let s := waveScale R n
  have hs : 0 < s := waveScale_pos (by omega)
  have hN : 0 < N := by
    have h : 0 < R * R := Nat.mul_pos (by omega) (by omega)
    exact pow_pos (by exact_mod_cast h) 2
  refine ⟨fun k => ‖∑ x, c x * star (wavePhase k x)‖ ^ 2 / (N * s ^ 2), fun k => by positivity, ?_⟩
  intro t
  have hw (k : Site R R) : autoCorrelation μ (spinWaveMap k) t =
      s ^ 2 * (⟪mode v k, heat μ t (mode v k)⟫_ℂ).re := by
    rw [autoCorrelation_eq, spinWave_eq (by omega : 0 < n), map_smul, inner_smul_left,
      inner_smul_right, ← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, ← pow_two]
  have hp := pairing_modes v c (heat μ t) (pairing_translate hn hβ hR i₀ t)
  change autoCorrelation μ (averageSpinMap o m i₀) t = _
  simp only [autoCorrelation_eq μ (averageSpinMap o m i₀), hS]
  refine mul_left_cancel₀ hN.ne' (hp.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hw]
  field_simp

end SlowWave

open SlowWave

/-- `SlowSpinWave.Stmt` from the slow average spin. -/
theorem SlowSpinWave.proof_of (hS : SlowAverageSpin.Stmt) : SlowSpinWave.Stmt := by
  intro n hn a ha
  obtain ⟨c, ε, β₀, hc, hε, _, hβ₀, h⟩ := hS n hn a ha
  refine ⟨min c (4 * ε ^ 2), β₀, lt_min hc (by positivity), hβ₀, ?_⟩
  intro β hβ R _ hR μ
  have hβp : 0 < β := hβ₀.trans_le hβ
  obtain ⟨h3, _, _, hav⟩ := h β hβ R hR
  obtain ⟨_, hmean, hpos, hslow⟩ := hav 0 ⟨0, by omega⟩
  refine ⟨h3, ?_⟩
  have hT : 0 ≤ tBeta n β := by unfold tBeta; positivity
  let T := 4 * ε ^ 2 * tBeta n β
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hfin := hslow T hT₀ le_rfl
  rw [varL2_eq hn hβp h3 _ hmean] at hpos hfin
  obtain ⟨w, hw, hsum⟩ := average_waves hn hβp h3 0 ⌊ε * rBeta n β⌋₊
  rw [hsum] at hpos hfin
  rw [hsum] at hfin
  obtain ⟨k, hk, hkT⟩ := exists_term hw
    (fun k => autoCorrelation_nonneg hn hβp h3 (spinWaveMap k) 0)
    (fun k => autoCorrelation_antitone hn hβp h3 (spinWaveMap k) hT₀) hpos hfin
  have hkmean := spinWave_mean (R := R) (by omega : 0 < n) β k
  have hvar : varL2 μ (spinWave k) = autoCorrelation μ (spinWaveMap k) 0 :=
    varL2_eq hn hβp h3 (spinWaveMap k) hkmean
  refine ⟨k, hkmean, hvar ▸ hk, fun t _ ht => ?_⟩
  rw [hvar]
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hk.le).trans (hkT.trans ?_)
  exact autoCorrelation_antitone hn hβp h3 (spinWaveMap k)
    (ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hT))

end SigmaModel
