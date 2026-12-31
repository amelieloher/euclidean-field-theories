module

public import Phi44.Proofs.S1011.Qdiff.StepError
import Phi44.Proofs.S1011.Qdiff.SourceBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic of the quartic source in the matched recursion
(paper lines 3660–3666). -/

namespace Phi44.Proofs

public theorem qdiff_remainder_row {b N : ℕ} [NeZero b] [NeZero N]
    {ρ y y' w w' U E Nbound Ndiff Z ε : ℝ}
    {A A' : Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    {f f' : (Fin 4 → TorusSite (b * N)) → ℝ}
    {F F' P P' : (Fin 4 → TorusSite N) → ℝ}
    (hU : 1 ≤ U) (hE : E ≤ U) (hND : 0 ≤ Ndiff) (_hNC : 0 ≤ Nbound)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1)
    (hyR : y' ≤ U * y)
    (hw : w ∈ Set.Icc (0 : ℝ) 2) (hw' : w' ∈ Set.Icc (0 : ℝ) 2)
    (hZ : 0 ≤ Z) (hε : 0 ≤ ε)
    (hdis : |w - w'| + |y - y'| ≤ U * (y ^ 2 + Z))
    (hhalf : norm4 ρ (contract (fun _ => A) (fun xs => f xs - f' xs)) ≤
      1 / 2 * norm4 ρ (fun xs => f xs - f' xs))
    (hinc : norm4 ρ (fun xs => contract (fun _ => A) f' xs - contract (fun _ => A') f' xs) ≤
      (4 * U ^ 10) * (y ^ 2 * (y ^ 2 + Z + ε)))
    (hsA : norm4 ρ (fun xs => F xs - contract (fun _ => A) f xs - w ^ 4 * y ^ 2 * P xs) ≤ E * y ^ 3)
    (hsB : norm4 ρ (fun xs => F' xs - contract (fun _ => A') f' xs - w' ^ 4 * y' ^ 2 * P' xs) ≤ E * y' ^ 3)
    (hnormPD : norm4 ρ (fun xs => P xs - P' xs) ≤ Ndiff * (y ^ 2 + Z + ε))
    (hnormP : norm4 ρ P' ≤ Nbound) :
    norm4 ρ (fun xs => F xs - F' xs) ≤
      1 / 2 * norm4 ρ (fun xs => f xs - f' xs) +
        (U * (1 + U ^ 3) + 4 * U ^ 10 + 16 * Ndiff + 32 * U ^ 2 * Nbound) * (y ^ 3 + Z + ε) := by
  let δ := y ^ 2 + Z + ε
  let η := y ^ 3 + Z + ε
  have hU₀ := zero_le_one.trans hU
  have hy₀ := hy.1
  have hy'₀ := hy'.1
  have hδ : 0 ≤ δ := add_nonneg (add_nonneg (sq_nonneg _) hZ) hε
  have hrx : y ^ 2 * δ ≤ η := by
    dsimp only [δ, η]
    have h₁ : y ^ 2 ≤ 1 := pow_le_one₀ hy.1 hy.2
    have h₂ : y ^ 2 * y ^ 2 ≤ y ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hy.2 (pow_nonneg hy.1 3)]
    nlinarith only [h₂, mul_le_of_le_one_left hZ h₁, mul_le_of_le_one_left hε h₁]
  have hry : y * δ ≤ η := by
    dsimp only [δ, η]
    nlinarith only [mul_le_of_le_one_left hZ hy.2, mul_le_of_le_one_left hε hy.2]
  have hu : |w ^ 4 * y ^ 2| ≤ 16 * y ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hw.1 _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hw.1 hw.2 4).trans_eq (by norm_num)) (sq_nonneg _)
  have hv : |w ^ 4 * y ^ 2 - w' ^ 4 * y' ^ 2| ≤ 32 * U ^ 2 * η := by
    have hh := qdiff_prefactor_difference hw hw' hy hy' hU hyR hdis
    calc
      _ ≤ 32 * U * y * (U * (y ^ 2 + Z)) := hh
      _ ≤ 32 * U * y * (U * δ) := by gcongr; exact le_add_of_nonneg_right hε
      _ = (32 * U ^ 2) * (y * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hry (by positivity)
  have hinc' : norm4 ρ (fun xs => contract (fun _ => A) f' xs - contract (fun _ => A') f' xs) ≤
      4 * U ^ 10 * η :=
    hinc.trans (mul_le_mul_of_nonneg_left hrx (by positivity))
  have hh := qdiff_steps_subtract hsA hsB hinc' hnormPD hnormP hv
  have hηy : y ^ 3 ≤ η := by dsimp only [η]; linarith only [hZ, hε]
  have hηy' : y' ^ 3 ≤ U ^ 3 * η := by
    calc
      _ ≤ (U * y) ^ 3 := pow_le_pow_left₀ hy'.1 hyR _
      _ = U ^ 3 * y ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hηy (by positivity)
  have hprod : |w ^ 4 * y ^ 2| * (Ndiff * δ) ≤ (16 * Ndiff) * η := by
    calc
      _ ≤ (16 * y ^ 2) * (Ndiff * δ) := mul_le_mul_of_nonneg_right hu (mul_nonneg hND hδ)
      _ = (16 * Ndiff) * (y ^ 2 * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrx (by positivity)
  refine hh.trans (add_le_add hhalf ?_)
  calc
    _ ≤ U * η + U * (U ^ 3 * η) + 4 * U ^ 10 * η + ((16 * Ndiff) * η + (32 * U ^ 2 * η) * Nbound) := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul hE hηy (pow_nonneg hy.1 _) hU₀)
        (mul_le_mul hE hηy' (pow_nonneg hy'.1 _) hU₀)) le_rfl) (add_le_add hprod le_rfl)
    _ = _ := by change _ = _ * η; ring

end Phi44.Proofs
