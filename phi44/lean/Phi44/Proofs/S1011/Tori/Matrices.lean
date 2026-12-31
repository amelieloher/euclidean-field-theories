module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ConsecutiveLevels
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two Gaussian matrix comparisons of (e.twomatrix), paper lines 3616–3622. -/

open scoped Matrix

namespace Phi44.Proofs

private theorem tori_castDist {b s N : ℕ} (e : b = s) (h : b * N = s * N)
    (x : TorusSite (b * N)) (y : TorusSite N) :
    torusDist (siteCast h x) (scaleSite s y) = torusDist x (scaleSite b y) := by
  subst s
  rfl

private theorem tori_interpolate {u A B L c d ρ : ℝ}
    (hu : 0 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 < L)
    (hd : 0 ≤ d) (hρ : ρ ≤ c / 2) {k : ℝ}
    (h₁ : u ≤ A * L ^ (-(2 * k))) (h₂ : u ≤ B * Real.exp (-c * d)) :
    u ≤ (1 + A * B) * L ^ (-k) * Real.exp (-ρ * d) := by
  have hp : (L ^ (-k)) ^ 2 = L ^ (-(2 * k)) := by
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    ring
  have he : (Real.exp (-(c / 2) * d)) ^ 2 = Real.exp (-c * d) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hs : u ^ 2 ≤ ((1 + A * B) * L ^ (-k) * Real.exp (-(c / 2) * d)) ^ 2 := by
    calc
      u ^ 2 ≤ (A * L ^ (-(2 * k))) * (B * Real.exp (-c * d)) := by
        simpa only [pow_two] using mul_le_mul h₁ h₂ hu (by positivity)
      _ ≤ _ := by
        rw [← hp, ← he]
        have hab : 0 ≤ A * B := mul_nonneg hA hB
        have hsq : A * B ≤ (1 + A * B) ^ 2 := by nlinarith only [hab, sq_nonneg (A * B)]
        calc
          _ = (A * B) * ((L ^ (-k)) ^ 2 * (Real.exp (-(c / 2) * d)) ^ 2) := by ring
          _ ≤ (1 + A * B) ^ 2 * ((L ^ (-k)) ^ 2 * (Real.exp (-(c / 2) * d)) ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = _ := by ring
  exact (le_of_sq_le_sq hs (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hρ hd]))
      (by positivity))

/-- The covariance and mean bounds on arbitrary even sides. -/
public theorem tori_matrixBounds (hLev : ConsecutiveLevels.Stmt) (hRef : GaussianReference.Stmt) :
    ∃ c > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Set.Ioc (0 : ℝ) ρ₀,
      ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ C > (0 : ℝ),
        ∀ (N : ℕ) [NeZero N], Even N → ∀ i, 1 ≤ i →
          ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, (b : ℝ) ^ 2 * t ≤ 1 →
           (∀ x y : TorusSite (b * N),
            |(refCov b i (b * N) ν t)⁻¹ x y - (refCov b (i - 1) (b * N) ν t)⁻¹ x y| ≤
              C * ((b : ℝ) ^ i) ^ (-c) * Real.exp (-ρ * torusDist x y)) ∧
           ∀ (x : TorusSite (b * N)) (y : TorusSite N),
            |refJ b i N ν t x y - refJ b (i - 1) N ν t x y| ≤
              C * ((b : ℝ) ^ i) ^ (-c) * Real.exp (-ρ * torusDist x (scaleSite b y) / b) := by
  rcases hRef with ⟨a, ha, A, hA, hR⟩
  obtain ⟨k, hk, ρ₀, hρ₀, hL⟩ := hLev
  refine ⟨k / 2, by positivity, min ρ₀ (a / 2), lt_min hρ₀ (by positivity), ?_⟩
  intro ρ hρ b _ hb ho
  obtain ⟨B, hB, hL, -⟩ := hL ρ ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩ b hb ho
  have hρa := hρ.2.trans (min_le_right ρ₀ (a / 2))
  refine ⟨1 + (2 * B) * (2 * A), by positivity, fun N _ hN i hi ν hv t ht hbt => ?_⟩
  have hbN := hN.mul_left b
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hlevel (x y : TorusSite (b * N)) (z : TorusSite N) :=
    hL N hN i hi ν hv t ht x y z
  have hd (x y : TorusSite (b * N)) : 0 ≤ torusDist x y := Real.sqrt_nonneg _
  have hweak (x y : TorusSite (b * N)) (z : TorusSite N) :
      B * ((b : ℝ) ^ i) ^ (-k) *
        (Real.exp (-k * torusDist x y / b) +
          Real.exp (-k * torusDist x (scaleSite b z) / b)) ≤ 2 * B * ((b : ℝ) ^ i) ^ (-k) := by
    have e (w : TorusSite (b * N)) : Real.exp (-k * torusDist x w / b) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hk.le) (hd x w)) hb₀.le)
    calc
      _ ≤ B * ((b : ℝ) ^ i) ^ (-k) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add (e y) (e (scaleSite b z))) (by positivity)
      _ = _ := by ring
  have hinv (j : ℕ) (x y : TorusSite (b * N)) :
      |(refCov b j (b * N) ν t)⁻¹ x y| ≤ A * Real.exp (-a * torusDist x y) := by
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))).trans
      (((hR b hb ho).1 (b * N) hbN j ν hv t ht).2.2.2.2.2.1 x y)
  have hlink (j : ℕ) (x : TorusSite (b * N)) (y : TorusSite N) :
      |refJ b j N ν t x y| ≤ A * Real.exp (-a * torusDist x (scaleSite b y) / b) := by
    -- Apply (e.profile) with one level between its two indices.
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hcst : b * N = b ^ (j + 1 - j) * N := by simp
    have hp := ((hR b hb ho).1 N hN (j + 1) ν hv ((b : ℝ) ^ 2 * t)
      ⟨mul_pos (pow_pos hb₀ _) ht.1, hbt⟩).2.2.2.2.2.2.1 j (Nat.le_succ j) (siteCast hcst x) y
    have hd' : torusDist (siteCast hcst x) (scaleSite (b ^ (j + 1 - j)) y) =
        torusDist x (scaleSite b y) := by
      exact tori_castDist (by simp) hcst x y
    rw [hd', show (b : ℝ) ^ (j + 1 - j) = b by simp] at hp
    rw [(referenceChainCompose b ho N ν t (by linarith [hv.1]) ht.1).2.2 j x y]
    refine ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))).trans (hp.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hA.le (inv_le_one_of_one_le₀ hb₁)) (Real.exp_nonneg _)
  have hk' : -(2 * (k / 2)) = -k := by ring
  constructor
  · intro x y
    have hw := (hlevel x y 0).trans (hweak x y 0)
    apply tori_interpolate (abs_nonneg _) (by positivity) (by positivity) (by positivity) (hd x y) hρa
    · rw [hk']
      exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))).trans hw
    · calc
        _ ≤ _ := (abs_sub _ _).trans (add_le_add (hinv i x y) (hinv (i - 1) x y))
        _ = _ := by ring
  · intro x y
    have hw := (hlevel x x y).trans (hweak x x y)
    rw [show -ρ * torusDist x (scaleSite b y) / b = -ρ * (torusDist x (scaleSite b y) / b) by ring]
    apply tori_interpolate (abs_nonneg _) (by positivity) (by positivity) (by positivity)
      (div_nonneg (hd x (scaleSite b y)) hb₀.le) hρa
    · rw [hk']
      exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hw
    · calc
        _ ≤ _ := (abs_sub _ _).trans (add_le_add (hlink i x y) (hlink (i - 1) x y))
        _ = _ := by ring_nf

end Phi44.Proofs
