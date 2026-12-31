module

public import Phi44.Proofs.S7.Capacity.Alias
public import Phi44.Proofs.S7.Capacity.GridReindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Evaluation of the alias formula on coarse waves

Paper lines 1058–1062. The polynomial quotient and the solved wave
equation agree, including at a grid point with one zero eigenvalue.
-/

open Matrix Complex Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Convert the wave equation with a cleared center to a tested alias
quotient. The weights and phases in the test are supplied pointwise. -/
public theorem capacity_alias_grid_eval_of (hT : GaussianReference.planeWave.Stmt)
    (hTT : BlockAverage.adjointPlaneWave.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : Odd b) (j : TorusSite N) (k₀ : Fin 4 → Fin b)
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (L f u : (Fin 4 → Fin b) → ℂ)
    (hS : ∀ k, S.map Complex.ofRealHom *ᵥ capacityAliasWave j k = (L k / (b : ℂ) ^ 2) • capacityAliasWave j k)
    (hL : ∀ k ≠ k₀, L k ≠ 0)
    (hInv : IsUnit (S + (blockAvg b N)ᵀ * blockAvg b N).det)
    (hf : ∀ k, f k = (aliasF b (torusMomentum j) k : ℂ))
    (hD : capacityExtensionDenominator (univ.erase k₀) k₀ f L ≠ 0)
    (x : TorusSite (b * N)) (v : ℂ) (hu : ∀ k, capacityAliasWave j k x = v * u k) :
    (b : ℂ) * ((((S + (blockAvg b N)ᵀ * blockAvg b N)⁻¹ * (blockAvg b N)ᵀ).map Complex.ofRealHom *ᵥ
      fun y => exp (wavePhase j y * I)) x) = v * capacityAliasQuotient L f u := by
  classical
  let s := fun k => L k / (b : ℂ) ^ 2
  let r := capacityAliasRatio s k₀
  let D := capacityExtensionDenominator (univ.erase k₀) k₀ f L
  let d := (b : ℂ) ^ 2 * s k₀ + ∑ k, f k ^ 2 * r k
  have hb₀ : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hrs (k : Fin 4 → Fin b) (hk : k ≠ k₀) : r k = L k₀ / L k := by
    simp only [r, capacityAliasRatio, ite_eq_right hk, s]
    field_simp [hb₀, hL k hk]
  have hr₀ : r k₀ = 1 := by simp [r, capacityAliasRatio]
  have hd : d = D := by
    change (b : ℂ) ^ 2 * s k₀ + ∑ k, f k ^ 2 * r k =
      f k₀ ^ 2 + L k₀ * (1 + ∑ k ∈ univ.erase k₀, f k ^ 2 / L k)
    rw [← sum_erase_add _ _ (mem_univ k₀), hr₀, mul_one]
    rw [show (b : ℂ) ^ 2 * s k₀ = L k₀ by dsimp only [s]; field_simp [hb₀]]
    have he : ∑ k ∈ univ.erase k₀, f k ^ 2 * r k =
        L k₀ * ∑ k ∈ univ.erase k₀, f k ^ 2 / L k := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk => by rw [hrs k (ne_of_mem_erase hk)]; ring
    rw [he]
    ring
  have hnon : ∀ k ≠ k₀, s k ≠ 0 := fun k hk => div_ne_zero (hL k hk) (pow_ne_zero _ hb₀)
  have hd' : d ≠ 0 := hd.trans_ne hD
  have hdd : d = (b : ℂ) ^ 2 * s k₀ +
      ∑ k, (aliasF b (torusMomentum j) k : ℂ) ^ 2 * capacityAliasRatio s k₀ k := by
    unfold d
    simp only [hf, r]
  have hw := capacity_alias_wave_of hT hTT hb j k₀ S s hS hnon hInv (hdd ▸ hd')
  have hx := congrFun hw x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu] at hx
  rw [← hdd] at hx
  simp_rw [← hf] at hx
  rw [hx, capacityAliasQuotient_eq_cleared k₀ L f u hL, mul_sum]
  have he (k : Fin 4 → Fin b) :
      (b : ℂ) * (f k * r k / ((b : ℂ) * d) * (v * u k)) =
        v * (u k * f k * r k) / D := by
    rw [hd]
    field_simp [hb₀, hD]
  rw [show (∑ k, (b : ℂ) * (f k * r k / ((b : ℂ) * d) * (v * u k))) =
      ∑ k, v * (u k * f k * r k) / D from sum_congr rfl fun k _ => he k]
  rw [← sum_div, ← mul_sum, ← mul_div_assoc, ← sum_erase_add _ _ (mem_univ k₀), hr₀, mul_one]
  congr 2
  rw [mul_sum]
  have hs : ∑ k ∈ univ.erase k₀, u k * f k * r k =
      ∑ k ∈ univ.erase k₀, L k₀ * (u k * f k / L k) :=
    sum_congr rfl fun k hk => by rw [hrs k (ne_of_mem_erase hk)]; ring
  rw [hs, add_comm]

end Phi44.Proofs
