module

public import Phi44Eps.Proofs.S18A.Stationary.Partition
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Size.TorusHeat

/-!
# The bounds of the window and of the wave along `crit ε`

Paper `paper/phi44eps.tex`, lines 7799–7806 (Step 4). The matrix `D_{r,rℓ}` has row sums of the order `r^{-α}`, also with the weight `1 + |x|/r`, and entries of the order `r^{-3-α}`; both change little if the row moves by a small multiple of
`r`. The constants depend on `ε` and `ℓ` only.
-/

public section

open Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.FrozenLimit

/-- The window of the data `i`. -/
@[expose] noncomputable def win (ε ℓ : ℝ) (i : Data) : Matrix (TorusSite i.2.2.2) (TorusSite i.2.2.2) ℝ := blockWindow i.2.2.2 ε i.2.1 (i.2.1 * ℓ)

/-- Row sums and entries of the window, and the size of the wave. -/
structure Ker (ε ℓ A : ℝ) (i : Data) : Prop where
  row : ∀ x, ∑ y, |win ε ℓ i x y| * (1 + torusNorm (y - x) / i.2.1) ≤ A * (i.2.1 ^ alphaExp ε)⁻¹
  sup : ∀ x y, |win ε ℓ i x y| ≤ A * (rho ε i.2.1 * rho ε i.2.1)⁻¹
  heat : ∑ x, |farWave i.2.2.2 (i.2.1 * ℓ) x| * weightAt i.2.1 i.2.2.2 x ≤ A

/-- The differences between two rows of the window. -/
structure Shift (ε ℓ η δ : ℝ) (i : Data) : Prop where
  row : ∀ x x', torusNorm (x - x') ≤ δ * i.2.1 → ∑ y, |win ε ℓ i x y - win ε ℓ i x' y| ≤ η * (i.2.1 ^ alphaExp ε)⁻¹
  sup : ∀ x x', torusNorm (x - x') ≤ δ * i.2.1 → ∀ y, |win ε ℓ i x y - win ε ℓ i x' y| ≤ η * (rho ε i.2.1 * rho ε i.2.1)⁻¹

variable {ε ℓ : ℝ}

private theorem folds_heat' (ℓ : ℝ) : ∀ᶠ r in atTop, ∀ n : ℕ+, Folds n (fun w => smoothingKernel (r * ℓ) w) (torusSmoothingKernel n (r * ℓ)) := Eventually.of_forall fun r n => folds_heat n (r * ℓ)

theorem exists_ker (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in crit ε, Ker ε ℓ A i := by
  obtain ⟨A₁, hA₁, h1⟩ := (isShape_window hε hℓ).torus_sum_le (folds_windowK hε hℓ)
  obtain ⟨A₂, hA₂, h2⟩ := (isShape_window hε hℓ).torus_abs_le (folds_windowK hε hℓ)
  obtain ⟨A₃, hA₃, h3⟩ := (isShape_heat hℓ).torus_sum_le (folds_heat' ℓ)
  refine ⟨A₁ + A₂ + A₃, by positivity, ?_⟩
  filter_upwards [eventually_crit_of_side (h1.mono fun r h => Eventually.of_forall h), eventually_crit_of_side h2, eventually_crit_of_side (h3.mono fun r h => Eventually.of_forall h), eventually_crit_of_length (eventually_gt_atTop 0)]
    with i h1 h2 h3 hr
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  refine ⟨fun x => ?_, fun x y => ?_, ?_⟩
  · have e : ∑ y, |win ε ℓ i x y| * (1 + torusNorm (y - x) / i.2.1) = (i.2.1 ^ alphaExp ε)⁻¹ * ∑ z, (1 + torusNorm z / i.2.1) * |windowK ε ℓ i.2.1 i.2.2.2 z| := by
      rw [← Equiv.sum_comp (Equiv.subLeft x), mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [Equiv.subLeft_apply, win, blockWindow_apply hr hℓ, abs_mul, abs_of_pos (inv_pos.2 ha), show x - (x - y) = y by abel, show x - y - x = -y by abel, ObsSize.torusNorm_neg]
      ring
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans (by linarith only [hA₂, hA₃])) (inv_pos.2 ha).le
  · rw [win, blockWindow_apply hr hℓ, abs_mul, abs_of_pos (inv_pos.2 ha), rho_mul_self ε hr, mul_inv]
    calc _ ≤ (i.2.1 ^ alphaExp ε)⁻¹ * (A₂ * (i.2.1 ^ 3)⁻¹) := mul_le_mul_of_nonneg_left (h2 _) (inv_pos.2 ha).le
      _ = A₂ * ((i.2.1 ^ 3)⁻¹ * (i.2.1 ^ alphaExp ε)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hA₁, hA₃]) (by positivity)
  · refine le_trans (le_of_eq (sum_congr rfl fun x _ => mul_comm _ _)) (h3.trans (by linarith only [hA₁, hA₂]))

theorem exists_shift (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in crit ε, Shift ε ℓ η δ i := by
  obtain ⟨δ₁, hδ₁, h1⟩ := (isShape_window hε hℓ).torus_sum_shift_le (folds_windowK hε hℓ) hη
  obtain ⟨δ₂, hδ₂, h2⟩ := (isShape_window hε hℓ).torus_shift_le (folds_windowK hε hℓ) hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  filter_upwards [eventually_crit_of_side (h1.mono fun r h => Eventually.of_forall h), eventually_crit_of_side h2, eventually_crit_of_length (eventually_gt_atTop 0)] with i h1 h2 hr
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  have e (x x' y : TorusSite i.2.2.2) : |win ε ℓ i x y - win ε ℓ i x' y| = (i.2.1 ^ alphaExp ε)⁻¹ * |windowK ε ℓ i.2.1 i.2.2.2 (x - y) - windowK ε ℓ i.2.1 i.2.2.2 (x - y + (x' - x))| := by
    rw [win, blockWindow_apply hr hℓ, blockWindow_apply hr hℓ, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ha), show x - y + (x' - x) = x' - y by abel]
  have hn (x x' : TorusSite i.2.2.2) (h : torusNorm (x - x') ≤ min δ₁ δ₂ * i.2.1) : torusNorm (x' - x) ≤ δ₁ * i.2.1 ∧ torusNorm (x' - x) ≤ δ₂ * i.2.1 := by
    rw [← ObsSize.torusNorm_neg, neg_sub] at h
    exact ⟨h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le), h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)⟩
  refine ⟨fun x x' h => ?_, fun x x' h y => ?_⟩
  · simp only [e, ← mul_sum]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 ha).le
    exact (Equiv.sum_comp (Equiv.subLeft x) fun z => |windowK ε ℓ i.2.1 i.2.2.2 z - windowK ε ℓ i.2.1 i.2.2.2 (z + (x' - x))|).trans_le (h1 _ (hn x x' h).1)
  · rw [e, rho_mul_self ε hr, mul_inv]
    calc _ ≤ (i.2.1 ^ alphaExp ε)⁻¹ * (η * (i.2.1 ^ 3)⁻¹) := mul_le_mul_of_nonneg_left (h2 _ _ (hn x x' h).2) (inv_pos.2 ha).le
      _ = _ := by ring

/-- The wave, in natural units, is close to functions of compact support. -/
theorem approximable_wave (ε : ℝ) (hℓ : 1 ≤ ℓ) : Approximable ε fun i x => i.2.1 ^ 3 / rho ε i.2.1 * farWave i.2.2.2 (i.2.1 * ℓ) x := by
  have h := (isShape_heat hℓ).approximable (folds_heat' ℓ) ε 0
  intro η hη
  obtain ⟨q, hq, h1⟩ := h η hη
  refine ⟨q, hq, h1.mono fun i h1 => ?_⟩
  have e (x : TorusSite i.2.2.2) : torusSmoothingKernel i.2.2.2 (i.2.1 * ℓ) (torusProj i.2.2.2 (grid i.2.1 0) - x) = farWave i.2.2.2 (i.2.1 * ℓ) x := by
    have h2 : torusProj i.2.2.2 (grid i.2.1 0) = 0 := by
      funext k
      simp [torusProj, grid]
    rw [h2, zero_sub]
    exact ObsSize.torusFamily.even _ _
  simpa only [e] using h1

end Phi44Eps.Proofs.FrozenLimit
