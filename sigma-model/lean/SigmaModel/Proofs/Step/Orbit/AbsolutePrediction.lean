module

public import SigmaModel.Proofs.Step.Orbit.PredictionPath

/-! Small absolute predicted spin jets (L1831–L1840). -/

public section

namespace SigmaModel.Orbit

open MovedLongAux
open scoped Matrix

/-- The positive jets have a common small absolute bound when the coarse displacement
is at most D and the far comparison error is small. -/
theorem prediction_absolute (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type} [AddCommGroup G] (T : Periods G)
      (P : G → ℝ) (o y : G) (u ρ D : ℝ) (m : ℕ) (A : Fin m → G → Skew n)
      (V : Config G n) (p : Config G n → Amb n),
      0 ≤ u → 0 ≤ ρ → m ≤ 8 → 1 ≤ D →
      1 + (T.graphDist y o : ℝ) ≤ D → u * D ^ 8 ≤ 1 → ρ * D ^ 64 ≤ u →
      (∀ k : ℕ, Summable fun z => |P z| * (1 + (T.graphDist z y : ℝ)) ^ k) →
      (∀ k ≤ 64, (∑' z, |P z| * (1 + (T.graphDist z y : ℝ)) ^ k) ≤ B) →
      (∀ i z v, ‖Matrix.toEuclideanLin (A i z : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist z o : ℝ)) ^ 8 * ‖v‖) →
      PolynomialJetAt T y 8 u (fun U => p U - ∑' z, P z • (U z : Amb n)) V ρ →
      ContDiffAt ℝ 8 (fun t => p (rotateSpins A t V)) 0 ∧
      ∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j (fun t => p (rotateSpins A t V)) 0‖ ≤
        C * u * D ^ 8 := by
  obtain ⟨C, hC, h⟩ := predicted_path_orders n
  let R := 1 + C * B + 8 ^ 8
  refine ⟨R, by dsimp [R]; linarith [mul_nonneg (zero_le_one.trans hC) hB], ?_⟩
  intro G _ T P o y u ρ D m A V p hu hρ hm hD hd huD hρD hs hb hA hf
  have hpath := h T P o y u B ρ m A V p hu hB hm hs hb hA hf
  refine ⟨hpath.1, fun j hj hjp => (hpath.2 j hj).trans ?_⟩
  have h₁ : (u * (1 + (T.graphDist y o : ℝ)) ^ 8) ^ j ≤ u * D ^ 8 := by
    calc
      _ ≤ (u * D ^ 8) ^ j := by gcongr
      _ ≤ (u * D ^ 8) ^ 1 := pow_le_pow_of_le_one (by positivity) huD hjp
      _ = _ := pow_one _
  have h₂ : (m * (1 + (T.graphDist y o : ℝ)) ^ 8) ^ j * ρ ≤ 8 ^ 8 * u := by
    rw [mul_pow, ← pow_mul]
    have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    calc
      _ ≤ 8 ^ 8 * D ^ 64 * ρ := by
        gcongr
        · exact (pow_le_pow_left₀ (by positivity) hm' j).trans
            (pow_le_pow_right₀ (by norm_num) hj)
        · exact (pow_le_pow_left₀ (by positivity) hd _).trans
            (pow_le_pow_right₀ hD (by omega))
      _ = 8 ^ 8 * (ρ * D ^ 64) := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂).trans ?_
  have hD8 : 1 ≤ D ^ 8 := one_le_pow₀ hD
  dsimp [R]
  nlinarith [mul_nonneg (show 0 ≤ (8 : ℝ) ^ 8 * u by positivity)
    (sub_nonneg.mpr hD8)]

end SigmaModel.Orbit

