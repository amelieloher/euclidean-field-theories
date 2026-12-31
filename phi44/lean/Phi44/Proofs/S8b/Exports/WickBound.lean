module

public import Phi44.Proofs.S8b.Exports.WickThird
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S7.Levels.ProfileDecay
import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Ref.TorusDistance

/-!
# Uniform bound of the third derivative of the wave Wick cube

The profile bound in paper line 2612, using the reference-profile
decay of `e.profile`.
-/

namespace Phi44.Proofs

/-- At admissible rates the third derivative is bounded by the normalized envelope. -/
public theorem exports_wickCube_third_bound (hRef : GaussianReference.Stmt) :
    ∃ r₀ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N],
      3 ≤ b → Odd b → Even N → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ r ≤ r₀, ∀ j (φ : TorusField N) (xs : Fin 3 → TorusSite N),
        ‖derivEntryC 3 (wickCube b m N ν t j) φ xs‖ ≤
          K * ((N : ℝ) ^ 2)⁻¹ * envGrowth r 1 xs φ := by
  obtain ⟨c, hc, C, hC, hRef⟩ := hRef
  let L : ℝ := C ^ 4 * (2 * (1 + (c / 2 / 2)⁻¹)) ^ 4
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨c / 2 / 6, by positivity, 6 * L, by positivity, ?_⟩
  intro b N _ _ hb ho hN m ν hν t ht r hr j φ xs
  have hJ' := ((hRef b hb ho).1 N hN m ν hν t ht).2.2.2.2.2.2.1
  have hs : 0 < (b : ℝ) ^ m := by positivity
  have hJ (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
      |condMean b 0 m N ν t x y| ≤
        C / (b : ℝ) ^ m * Real.exp (-(c / 2) * torusDist1 x (scaleSite (b ^ m) y) / (b : ℝ) ^ m) := by
    have hh := hJ' 0 (Nat.zero_le m) x y
    simp only [Nat.sub_zero] at hh
    calc
      _ ≤ C * ((b : ℝ) ^ m)⁻¹ * Real.exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m) := by
        exact (le_add_of_nonneg_right (by positivity)).trans
          ((le_add_of_nonneg_right (by positivity)).trans hh)
      _ ≤ _ := by
        rw [div_eq_mul_inv C]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        apply div_le_div_of_nonneg_right _ hs.le
        nlinarith only [mul_le_mul_of_nonneg_left (torusDist1_le_two_dist x (scaleSite (b ^ m) y)) hc.le]
  have hprof (y : TorusSite N) : |quarticProfile b m N ν t (Fin.cons y xs)| ≤
      L * Real.exp (-r * ∑ i, torusDist y (xs i)) := by
    have he : Fin.cons y xs = ![y, xs 0, xs 1, xs 2] := by funext i; fin_cases i <;> rfl
    rw [he]
    refine (levels_quarticProfile_decay m ν t (c / 2) C (by positivity) hJ y (xs 0) (xs 1) (xs 2)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL.le
    have hdist : ∑ i, torusDist y (xs i) ≤
        (torusDist1 y (xs 0) : ℝ) + torusDist1 y (xs 1) + torusDist1 y (xs 2) := by
      rw [Fin.sum_univ_three]
      exact add_le_add (add_le_add (torusDist_le_dist1 _ _) (torusDist_le_dist1 _ _)) (torusDist_le_dist1 _ _)
    have hnon : 0 ≤ ∑ i, torusDist y (xs i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hdist (show 0 ≤ c / 2 / 6 by positivity),
      mul_le_mul_of_nonneg_right hr hnon]
  have hgrowth (y : TorusSite N) : 1 ≤ ∑ u, Real.exp (-r * torusDist y u + |φ u|) := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ y))
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hy : torusDist y y = 0 := by simp [torusDist, convex_cdist_eq]
    rw [hy, mul_zero, zero_add]
    exact abs_nonneg _
  rw [exports_wickCube_third, norm_mul]
  simp only [Complex.norm_ofNat]
  have hc' (y : TorusSite N) : ‖waveCoeff j y‖ = ((N : ℝ) ^ 2)⁻¹ := by
    simp only [waveCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  let F (y : TorusSite N) := waveCoeff j y * (quarticProfile b m N ν t (Fin.cons y xs) : ℂ)
  have hnorm : ‖∑ y, F y‖ ≤ L * ((N : ℝ) ^ 2)⁻¹ * envGrowth r 1 xs φ := by
    refine (norm_sum_le _ F).trans ?_
    simp only [F, envGrowth, Pi.one_apply, one_mul, norm_mul, hc', Complex.norm_real, Real.norm_eq_abs]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    calc
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * (L * Real.exp (-r * ∑ i, torusDist y (xs i))) :=
        mul_le_mul_of_nonneg_left (hprof y) (by positivity)
      _ = (L * ((N : ℝ) ^ 2)⁻¹) * Real.exp (-r * ∑ i, torusDist y (xs i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.exp_pos _).le (hgrowth y))
        (show 0 ≤ L * ((N : ℝ) ^ 2)⁻¹ by positivity)
  have h6 := mul_le_mul_of_nonneg_left hnorm (show (0 : ℝ) ≤ 6 by norm_num)
  simpa only [F, ← mul_assoc] using h6

end Phi44.Proofs
