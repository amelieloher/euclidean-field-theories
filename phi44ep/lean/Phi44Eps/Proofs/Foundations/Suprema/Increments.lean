module

public import Phi44Eps.Defs.Lattice
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith

/-!
# Increments of a field with sub-Gaussian differences of neighbours

A field on `ℤ³` whose differences over neighbours are sub-Gaussian with the constant `r²` has over `n` steps differences which are sub-Gaussian with the constant `(nr)²`.
This is Hölder's inequality for the exponentials (Mathlib: `HasSubgaussianMGF.add`). It is applied to the dyadic points `2ᵏm` and `2ᵏ⁺¹⌊m/2⌋`, which are at most `3·2ᵏ`
steps apart (`paper/phi44eps.tex`, line 6114: "nested grids").
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps.Proofs.Suprema

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem subgaussian_mono {X : Ω → ℝ} {c c' : ℝ≥0} (h : HasSubgaussianMGF X c P) (hc : c ≤ c') : HasSubgaussianMGF X c' P where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.2 (by gcongr))

private theorem subgaussian_add {X Y : Ω → ℝ} {a b : ℝ≥0} (hX : HasSubgaussianMGF X (a ^ 2) P) (hY : HasSubgaussianMGF Y (b ^ 2) P) :
    HasSubgaussianMGF (fun ω => X ω + Y ω) ((a + b) ^ 2) P := by
  simpa only [NNReal.sqrt_sq] using hX.add hY

/-- The two-sided tail bound. -/
theorem subgaussian_tail {X : Ω → ℝ} {c : ℝ≥0} [IsFiniteMeasure P] (h : HasSubgaussianMGF X c P) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * c))) := by
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := h.measure_ge_le hu
  have h2 := h.neg.measure_ge_le hu
  have hsub : {ω | u ≤ |X ω|} ⊆ {ω | u ≤ X ω} ∪ {ω | u ≤ (-X) ω} := fun ω hω => (le_abs (a := u) (b := X ω)).1 hω
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith only [h1, h2]

variable {W : Site → Ω → ℝ} {r : ℝ≥0}

private theorem steps_one [IsProbabilityMeasure P] (h : ∀ x i, HasSubgaussianMGF (fun ω => W x ω - W (x + Pi.single i 1) ω) (r ^ 2) P)
    (x : Site) (i : Fin 3) (n : ℕ) : HasSubgaussianMGF (fun ω => W x ω - W (x + Pi.single i (n : ℤ)) ω) ((n * r) ^ 2) P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := subgaussian_add ih (h (x + Pi.single i (n : ℤ)) i)
    rw [show ((n + 1 : ℕ) : ℝ≥0) * r = n * r + r by push_cast; ring]
    convert h1 using 2 with ω
    rw [add_assoc x, ← Pi.single_add]
    push_cast
    ring

private theorem steps [IsProbabilityMeasure P] (h : ∀ x i, HasSubgaussianMGF (fun ω => W x ω - W (x + Pi.single i 1) ω) (r ^ 2) P)
    (x : Site) (n : Fin 3 → ℕ) :
    HasSubgaussianMGF (fun ω => W x ω - W (x + fun i => (n i : ℤ)) ω) (((n 0 + n 1 + n 2 : ℕ) * r) ^ 2) P := by
  have h0 := steps_one h x 0 (n 0)
  have h1 := steps_one h (x + Pi.single 0 (n 0 : ℤ)) 1 (n 1)
  have h2 := steps_one h (x + Pi.single 0 (n 0 : ℤ) + Pi.single 1 (n 1 : ℤ)) 2 (n 2)
  have h3 := subgaussian_add (subgaussian_add h0 h1) h2
  rw [show ((n 0 + n 1 + n 2 : ℕ) : ℝ≥0) * r = n 0 * r + n 1 * r + n 2 * r by push_cast; ring]
  convert h3 using 2 with ω
  have e : (x + fun i => (n i : ℤ)) = x + Pi.single 0 (n 0 : ℤ) + Pi.single 1 (n 1 : ℤ) + Pi.single 2 (n 2 : ℤ) := by
    funext i
    fin_cases i <;> simp
  rw [e]
  ring

/-- The point `2ᵏ m`. -/
@[expose] def dyadicPoint (k : ℕ) (m : Site) : Site := fun i => 2 ^ k * m i

/-- The increment between a point `2ᵏm` and the point `2ᵏ⁺¹⌊m/2⌋` of the next coarser grid. -/
theorem dyadic_increment [IsProbabilityMeasure P] (h : ∀ x i, HasSubgaussianMGF (fun ω => W x ω - W (x + Pi.single i 1) ω) (r ^ 2) P)
    (k : ℕ) (m : Site) :
    HasSubgaussianMGF (fun ω => W (dyadicPoint k m) ω - W (dyadicPoint (k + 1) fun i => m i / 2) ω) ((3 * 2 ^ k * r) ^ 2) P := by
  have h1 := (steps h (dyadicPoint (k + 1) fun i => m i / 2) fun i => 2 ^ k * (m i % 2).toNat).neg
  have hb (i : Fin 3) : (m i % 2).toNat ≤ 1 := by omega
  have e : (dyadicPoint (k + 1) (fun i => m i / 2) + fun i => ((2 ^ k * (m i % 2).toNat : ℕ) : ℤ)) = dyadicPoint k m := by
    funext i
    have h2 : (((m i % 2).toNat : ℕ) : ℤ) = m i % 2 := Int.toNat_of_nonneg (by omega)
    have h3 := Int.mul_ediv_add_emod (m i) 2
    simp only [dyadicPoint, Pi.add_apply]
    push_cast
    rw [← Int.toNat_of_nonneg (show 0 ≤ m i % 2 by omega)] at h3
    rw [pow_succ]
    linear_combination (2 : ℤ) ^ k * h3
  rw [e] at h1
  refine subgaussian_mono (X := _) (h1.congr (Filter.Eventually.of_forall fun ω => by simp)) ?_
  gcongr
  have hn : 2 ^ k * (m 0 % 2).toNat + 2 ^ k * (m 1 % 2).toNat + 2 ^ k * (m 2 % 2).toNat ≤ 3 * 2 ^ k := by
    have h0 := Nat.mul_le_mul_left (2 ^ k) (hb 0)
    have h1 := Nat.mul_le_mul_left (2 ^ k) (hb 1)
    have h2 := Nat.mul_le_mul_left (2 ^ k) (hb 2)
    omega
  exact_mod_cast hn

end Phi44Eps.Proofs.Suprema
