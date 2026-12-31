module

public import SigmaModel.Proofs.Cost.LiftOne.ScaleCore

/-! The torus patch margin for the one-label lift, L4802. -/

public section

namespace SigmaModel.CostLiftOne

theorem rectangular_side {φ : ℝ → ℝ} {L J : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    (hc : (rectChain t t).IsCompatible (fun _ => ordinaryGrid φ L) J)
    (i : ℕ) (hi : i ≤ J) : t 0 = L^i * t i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ih (by omega), (rectChain_sides φ L t t J hc i (by omega)).1, pow_succ, mul_assoc]

theorem period_size (n L : ℕ) (hL : 2 ≤ L) (M : ℝ) (hM : 0 ≤ M) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (j m₀ : ℕ) (β : ℝ) (b B : ℕ → ℝ),
      ScaleBounds n L j β M b B → m₀ ≤ j → T ≤ B j →
      ∀ Pper : ℝ, 31 ≤ Pper → B m₀ ^ Pper ≤ (L : ℝ)^(j-m₀) →
      ∀ i ≤ m₀, Real.log (b i)^30 ≤ (L : ℝ)^(j-i) := by
  obtain ⟨G, hG, hgeom⟩ := geometric_lag_sum 30
  let A := 1+increment n L+M
  have hc : 0 ≤ increment n L := le_max_left _ _
  have hA : 1 ≤ A := by dsimp [A]; linarith
  let T := G*A^30
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hA)
  refine ⟨T, hT, ?_⟩
  intro j m₀ β b B S hm hbig Pper hP hmargin i hi
  have hBm := S.strength m₀ hm
  have hBmT := hbig.trans (S.monotone m₀ j hm le_rfl)
  let d := m₀-i
  have hd : (1+(d : ℝ))^30 ≤ G * (L : ℝ)^d := by
    by_cases h : d = 0
    · simpa [h] using hG
    · have hs := hgeom L d hL
      have hs' := Finset.single_le_sum
        (f := fun l => (L : ℝ)^l * (1+(d-l : ℕ))^30)
        (fun l _ => by positivity) (Finset.mem_range.mpr (show 0 < d by omega))
      simpa only [pow_zero, one_mul, Nat.sub_zero] using hs'.trans hs
  have hlog := S.log_bound hM hi hm
  have hle : Real.log (b i) ≤ A * B m₀ * (1+(d : ℝ)) := by
    apply hlog.trans
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show 0 < B m₀ by linarith)]
  calc
    _ ≤ (A * B m₀ * (1+(d : ℝ)))^30 :=
      pow_le_pow_left₀ (Real.log_nonneg (S.nominal i (hi.trans hm))) hle _
    _ ≤ A^30 * (B m₀)^30 * (G * (L : ℝ)^d) := by
      rw [mul_pow, mul_pow]; gcongr
    _ = T * (B m₀)^30 * (L : ℝ)^d := by dsimp only [T]; ac_rfl
    _ ≤ (B m₀)^31 * (L : ℝ)^d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ B m₀ * (B m₀)^30 := mul_le_mul_of_nonneg_right hBmT (by positivity)
        _ = _ := by rw [show (B m₀)^31 = (B m₀)^30 * B m₀ by rfl, mul_comm]
    _ ≤ (L : ℝ)^(j-m₀) * (L : ℝ)^d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have he : (B m₀)^31 ≤ B m₀ ^ Pper := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hBm (by simpa using hP)
      exact he.trans hmargin
    _ = _ := by rw [← pow_add]; congr 1; dsimp [d]; omega

end SigmaModel.CostLiftOne

