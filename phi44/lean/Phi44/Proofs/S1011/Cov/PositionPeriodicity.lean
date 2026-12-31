module

public import Phi44.Defs.S1011.Spectral
public import Phi44.Proofs.S1011.Cov.PositionAnnulus
import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds

/-! Periodicity and the annulus estimate on real lifts of the torus. This
keeps the localization valid on both sides of a reciprocal-zone face. -/

namespace Phi44.Proofs

open Filter MeasureTheory Set Finset Complex

/-- An integral period shift of a real momentum. -/
@[expose] public noncomputable def covariance_periodShift (k : Site) : Fin 4 → ℝ :=
  fun i => (k i : ℝ) * (2 * Real.pi)

/-- Coordinate periods give an arbitrary lattice period of the Brillouin torus. -/
public theorem covariance_periodic_lattice {α : Type*} {f : (Fin 4 → ℝ) → α}
    (h : ∀ i p, f (p + (2 * Real.pi) • momentumUnit i) = f p) (k : Site) :
    Function.Periodic f (covariance_periodShift k) := by
  let T (i : Fin 4) := k i • ((2 * Real.pi) • momentumUnit i)
  have he : covariance_periodShift k = ∑ i, T i := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp [T, covariance_periodShift, momentumUnit, zsmul_eq_mul, mul_comm]
    · intro i _ hij
      simp only [T, momentumUnit, Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  rw [he]
  have hp (s : Finset (Fin 4)) : Function.Periodic f (∑ i ∈ s, T i) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      intro p
      rw [add_zero]
    | insert i s hi ih =>
      rw [sum_insert hi]
      exact (Function.Periodic.zsmul (h i) (k i)).add_period ih
  exact hp univ

/-- Every momentum has a representative in the Brillouin zone after a
period shift. -/
public theorem covariance_exists_zone_shift (p : Fin 4 → ℝ) :
    ∃ k : Site, p - covariance_periodShift k ∈ brillouinZone := by
  have ha : 0 < 2 * Real.pi := by positivity
  let k (i : Fin 4) := toIcoDiv ha (-Real.pi) (p i)
  use k
  have h (i : Fin 4) : (p - covariance_periodShift k) i ∈ Ico (-Real.pi) Real.pi := by
    have hh := sub_toIcoDiv_zsmul_mem_Ico ha (-Real.pi) (p i)
    simpa only [k, covariance_periodShift, Pi.sub_apply, zsmul_eq_mul,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] using hh
  exact ⟨fun i => (h i).1, fun i => (h i).2.le⟩

/-- An almost-everywhere bound for a periodic proposition on the Brillouin
zone holds on every lift. -/
public theorem covariance_ae_periodic_of_zone {P : (Fin 4 → ℝ) → Prop}
    (hP : ∀ k : Site, Function.Periodic P (covariance_periodShift k))
    (h : ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone → P p) :
    ∀ᵐ p : Fin 4 → ℝ, P p := by
  have hh (k : Site) : ∀ᵐ p : Fin 4 → ℝ, p + covariance_periodShift k ∈ brillouinZone →
      P (p + covariance_periodShift k) :=
    (measurePreserving_add_right volume (covariance_periodShift k)).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hh] with p hp
  obtain ⟨k, hk⟩ := covariance_exists_zone_shift p
  have hneg : covariance_periodShift (-k) = -covariance_periodShift k := by
    funext i
    simp only [covariance_periodShift, Pi.neg_apply, Int.cast_neg, neg_mul]
  have he := hp (-k) (by rwa [hneg, ← sub_eq_add_neg])
  rwa [hP (-k) p] at he

/-- Periodicity of the lattice dispersion. -/
public theorem covariance_latticeSymbol_periodic (k : Site) :
    Function.Periodic latticeSymbol (covariance_periodShift k) := by
  intro p
  unfold latticeSymbol
  congr 1
  apply sum_congr rfl
  intro i _
  change 1 - Real.cos (p i + (k i : ℝ) * (2 * Real.pi)) = _
  rw [← zsmul_eq_mul, Real.cos_periodic.zsmul]

/-- The Fourier character is periodic in every coordinate of the momentum. -/
public theorem covariance_fourier_phase_periodic (x : Site) (k : Site) :
    Function.Periodic (fun p => exp (I * (momentumDot p x : ℂ))) (covariance_periodShift k) := by
  intro p
  have he : momentumDot (p + covariance_periodShift k) x =
      momentumDot p x + (2 * Real.pi) * ((∑ i, k i * x i : ℤ) : ℝ) := by
    unfold momentumDot
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change (p i + (k i : ℝ) * (2 * Real.pi)) * (x i : ℝ) =
      p i * (x i : ℝ) + 2 * Real.pi * ((k i : ℝ) * (x i : ℝ))
    ring
  dsimp only
  rw [he, ofReal_add, mul_add, exp_add]
  push_cast
  let j : ℤ := ∑ i, k i * x i
  have hj : (∑ i, (k i : ℂ) * (x i : ℂ)) = (j : ℂ) := by dsimp only [j]; push_cast; rfl
  rw [hj, show I * (2 * (Real.pi : ℂ) * (j : ℂ)) =
    (j : ℂ) * (2 * (Real.pi : ℂ) * I) by ring, exp_int_mul, exp_two_pi_mul_I, one_zpow, mul_one]

/-- A dispersion-based annulus can be tested on every real lift of the
Brillouin torus. -/
public theorem covariance_periodic_annulus {b : ℕ} (hb : 3 ≤ b) {g : ℝ}
    {u v : ℕ → ℝ} {G : (Fin 4 → ℝ) → ℝ} (hG : IsCriticalSpectralDensity g G) {A : ℝ}
    (h : ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone → ∀ i : ℕ,
      (b : ℝ)⁻¹ ^ 3 < (b : ℝ) ^ i * euclidNorm p →
      (i ≠ 0 → (b : ℝ) ^ i * euclidNorm p < (b : ℝ) ^ 2) →
      |latticeSymbol p * G p - (v i)⁻¹| ≤ A * u i ^ 2) :
    ∀ᵐ p : Fin 4 → ℝ, ∀ i : ℕ,
      (b : ℝ)⁻¹ ^ 6 < (b : ℝ) ^ (2 * i) * latticeSymbol p →
      (i ≠ 0 → (b : ℝ) ^ (2 * i) * latticeSymbol p < (b : ℝ) ^ 4 / 4) →
      |latticeSymbol p * G p - (v i)⁻¹| ≤ A * u i ^ 2 := by
  let P (p : Fin 4 → ℝ) := ∀ i : ℕ,
    (b : ℝ)⁻¹ ^ 6 < (b : ℝ) ^ (2 * i) * latticeSymbol p →
    (i ≠ 0 → (b : ℝ) ^ (2 * i) * latticeSymbol p < (b : ℝ) ^ 4 / 4) →
    |latticeSymbol p * G p - (v i)⁻¹| ≤ A * u i ^ 2
  apply covariance_ae_periodic_of_zone (P := P)
  · intro k p
    have hg := covariance_periodic_lattice hG.2.1 k p
    have hw := covariance_latticeSymbol_periodic k p
    simp only [P, hg, hw]
  · filter_upwards [h] with p hp hzone i hlo hhi
    apply hp hzone i
    · have h₀ : 0 ≤ (b : ℝ) ^ i * euclidNorm p :=
        mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      have h₁ : (b : ℝ)⁻¹ ^ 6 < ((b : ℝ) ^ i * euclidNorm p) ^ 2 := by
        rw [mul_pow, pow_right_comm _ i 2, ← pow_mul]
        exact hlo.trans_le (mul_le_mul_of_nonneg_left (by
          rw [covariance_latticeSymbol_eq]; exact covariance_dispersion_upper p) (by positivity))
      apply (sq_lt_sq₀ (by positivity) h₀).mp
      rwa [← pow_mul]
    · intro hi
      have hconst : (1 / 4 : ℝ) ≤ 4 / Real.pi ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
        have hh := pow_le_pow_left₀ Real.pi_nonneg Real.pi_lt_four.le 2
        linarith only [hh]
      have hlow : (1 / 4 : ℝ) * ((b : ℝ) ^ i * euclidNorm p) ^ 2 ≤
          (b : ℝ) ^ (2 * i) * latticeSymbol p := by
        rw [covariance_latticeSymbol_eq, mul_pow, mul_left_comm, pow_right_comm _ i 2, ← pow_mul]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hconst (sq_nonneg _)).trans (covariance_dispersion_lower hzone))
          (by positivity)
      apply (sq_lt_sq₀ (by exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (by positivity)).mp
      have h := hlow.trans_lt (hhi hi)
      rw [← pow_mul, show 2 * 2 = 4 by decide]
      linarith only [h]

end Phi44.Proofs
