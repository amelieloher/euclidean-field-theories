module

public import Phi44.Proofs.S1011.Qdiff.RemainderRow
public import Phi44.Proofs.S1011.Qdiff.Contraction
import Phi44.Proofs.S1011.Qdiff.SourceBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The estimated matched step, combining the normalized sources with
the perturbation of the Gaussian link (paper lines 3664–3668). -/

namespace Phi44.Proofs

public theorem qdiff_matched_row {b N : ℕ} [NeZero b] [NeZero N]
    {ρ y y' w w' U E Z ε : ℝ} (hρ : 0 < ρ)
    (hU : 1 ≤ U) (hE : E ≤ U) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1)
    (hyR : y' ≤ U * y)
    (hw : w ∈ Set.Icc (0 : ℝ) 2) (hw' : w' ∈ Set.Icc (0 : ℝ) 2)
    (hZ : Z ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    {A A₀ A' : Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    {f f' : (Fin 4 → TorusSite (b * N)) → ℝ}
    {F F' N₁ N₂ P P' : (Fin 4 → TorusSite N) → ℝ}
    (hA : ∀ p q, |A p q| ≤ U * qdiffKernel b ρ p q)
    (hA' : ∀ p q, |A' p q| ≤ U * qdiffKernel b ρ p q)
    (hAA₀ : ∀ p q, |A p q - A₀ p q| ≤ (U * ε) * qdiffKernel b ρ p q)
    (hA₀A' : ∀ p q, |A₀ p q - A' p q| ≤ (U * (U * (y ^ 2 + Z))) * qdiffKernel b ρ p q)
    (hK : convexExpMass (ρ / (4 * b)) ^ 4 ≤ U)
    (hf' : norm4 ρ f' ≤ U ^ 2 * y' ^ 2)
    (hN₀ : norm4 ρ N₂ ≤ U ^ 2) (hP₀ : norm4 ρ P' ≤ U ^ 2)
    (htP : (1 / 81 : ℝ) ≤ tensorTotal P) (htP' : (1 / 81 : ℝ) ≤ tensorTotal P')
    (hND : norm4 ρ (fun xs => N₁ xs - N₂ xs) ≤ U ^ 2 * (y ^ 2 + Z + ε))
    (hPD : norm4 ρ (fun xs => P xs - P' xs) ≤ U ^ 3 * (y ^ 2 + Z + ε))
    (hdis : |w - w'| + |y - y'| ≤ U * (y ^ 2 + Z))
    (hhalf : norm4 ρ (contract (fun _ => A) (fun xs => f xs - f' xs)) ≤
      1 / 2 * norm4 ρ (fun xs => f xs - f' xs))
    (hsA : norm4 ρ (fun xs => F xs - contract (fun _ => A) f xs - w ^ 4 * y ^ 2 * qdiffNormalize N₁ P xs) ≤
      E * y ^ 3)
    (hsB : norm4 ρ (fun xs => F' xs - contract (fun _ => A') f' xs - w' ^ 4 * y' ^ 2 * qdiffNormalize N₂ P' xs) ≤
      E * y' ^ 3) :
    let NC := U ^ 2 + 81 * U ^ 4
    let ND := U ^ 2 + 81 * (U ^ 2 + 3 * U ^ 2) * U ^ 3 + (81 * U ^ 2 + 81 ^ 2 * U ^ 5) * U ^ 2
    norm4 ρ (fun xs => F xs - F' xs) ≤
      1 / 2 * norm4 ρ (fun xs => f xs - f' xs) +
        (U * (1 + U ^ 3) + 4 * U ^ 10 + 16 * ND + 32 * U ^ 2 * NC) * (y ^ 3 + Z + ε) := by
  intro NC ND
  let δ := y ^ 2 + Z + ε
  have hU₀ := zero_le_one.trans hU
  have hδ : 0 ≤ δ := add_nonneg (add_nonneg (sq_nonneg _) hZ.1) hε.1
  have hδ₃ : δ ≤ 3 := by
    have hh := pow_le_one₀ hy.1 hy.2 (n := 2)
    dsimp only [δ]
    linarith only [hh, hZ.2, hε.2]
  have hnormP : norm4 ρ (qdiffNormalize N₂ P') ≤ NC :=
    (qdiff_normalize_norm hρ.le hN₀ (sq_nonneg U) hP₀ htP').trans_eq (by dsimp only [NC]; ring)
  have hnormPD : norm4 ρ (fun xs => qdiffNormalize N₁ P xs - qdiffNormalize N₂ P' xs) ≤ ND * δ := by
    refine (qdiff_normalize_difference hρ.le (by positivity : 0 ≤ U ^ 2 * δ)
      (sq_nonneg U) (sq_nonneg U) (by positivity : 0 ≤ U ^ 3 * δ)
      hN₀ hP₀ htP htP' hND hPD).trans ?_
    have h₁ : U ^ 2 + U ^ 2 * δ ≤ U ^ 2 + 3 * U ^ 2 := by
      rw [mul_comm 3]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ₃ (sq_nonneg U))
    dsimp only [ND]
    calc
      _ ≤ U ^ 2 * δ + (81 * (U ^ 2 + 3 * U ^ 2)) * (U ^ 3 * δ) +
          (81 * (U ^ 2 * δ) + 81 ^ 2 * U ^ 2 * (U ^ 3 * δ)) * U ^ 2 := by gcongr
      _ = _ := by ring
  have hAB (p : TorusSite (b * N)) (q : TorusSite N) : |A p q - A' p q| ≤
      (U ^ 2 * δ) * qdiffKernel b ρ p q := by
    rw [show A p q - A' p q = A p q - A₀ p q + (A₀ p q - A' p q) by ring]
    refine ((abs_add_le ..).trans (add_le_add (hAA₀ p q) (hA₀A' p q))).trans ?_
    have hεU : U * ε ≤ U ^ 2 * ε :=
      mul_le_mul_of_nonneg_right (by rw [pow_two]; exact le_mul_of_one_le_right hU₀ hU) hε.1
    have hmul := mul_le_mul_of_nonneg_right hεU (show 0 ≤ qdiffKernel b ρ p q from Real.exp_nonneg _)
    dsimp only [δ]
    nlinarith only [hmul]
  have hnf' : norm4 ρ f' ≤ U ^ 4 * y ^ 2 := by
    refine hf'.trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy'.1 hyR 2) (sq_nonneg U)).trans_eq (by ring)
  have hinc : norm4 ρ (fun xs => contract (fun _ => A) f' xs - contract (fun _ => A') f' xs) ≤
      (4 * U ^ 10) * (y ^ 2 * δ) := by
    refine (qdiff_contract_difference hρ hU₀ (by positivity : 0 ≤ U ^ 2 * δ) hA hA' hAB).trans ?_
    calc
      _ ≤ (4 * U ^ 3 * (U ^ 2 * δ)) * U * (U ^ 4 * y ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) hnf' qdiff_norm_nonneg (by positivity)
      _ = _ := by ring
  exact qdiff_remainder_row hU hE (by dsimp only [ND]; positivity)
    (by dsimp only [NC]; positivity) hy hy' hyR hw hw' hZ.1 hε.1
    hdis hhalf hinc hsA hsB hnormPD hnormP

end Phi44.Proofs
