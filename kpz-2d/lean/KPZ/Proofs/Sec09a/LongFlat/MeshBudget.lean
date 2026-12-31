module

public import KPZ.Defs.Sec09a.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mesh bounds for the neighbouring cuts

The mesh choices in Definition 9.12 and Step 6 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

theorem levelSbar_ge {s : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : s ≤ levelSbar s ℓ := by
  apply Nat.le_floor
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (by linarith))

theorem meshFine_le_coarse {s : ℕ} {b ℓ : ℝ} (hs : 0 < s) (hb : 0 < b) (hℓ : 0 ≤ ℓ) :
    levelMeshFine s b ≤ levelMeshCoarse s b ℓ := by
  apply Int.log_mono_right (show 0 < (s : ℝ) * b / 256 by positivity)
  have hh : (s : ℝ) ≤ levelSbar s ℓ := Nat.cast_le.2 (levelSbar_ge hℓ)
  exact (div_le_self (by positivity) (by norm_num)).trans (mul_le_mul_of_nonneg_right hh hb.le)

private theorem invMesh_mul_le {x : ℝ} (_hx : 0 < x) :
    ((4 : ℝ) ^ Int.log 4 x)⁻¹ * x ≤ 4 := by
  have hh := Int.lt_zpow_succ_log_self (b := 4) (by decide) x
  change x < (4 : ℝ) ^ (Int.log 4 x + 1) at hh
  rw [zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one] at hh
  exact ((inv_mul_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hh.le))

theorem levelMeshBudget {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {Cw ε d v b ℓ : ℝ}
    {P : Measure Ω} {ξ : NoiseSpace ⊤ → Ω → ℝ} {N s a : ℕ}
    (hεhalf : ε ≤ 1 / 2) (hb : IsLevelBase η Cw ε P ξ d v N s a b ℓ)
    (hi : 0 ≤ levelMeshCoarse s b ℓ) :
    let u := levelSbar s ℓ
    let i := (levelMeshCoarse s b ℓ).toNat
    s ≤ u ∧ 4 ≤ u ∧ 16 * u ≤ N ∧
    (u : ℝ) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * twoEndedGrowthSize η d v P ξ N) ≤ N ∧
    ((4 : ℝ) ^ levelMeshCoarse s b ℓ)⁻¹ * (u * b) ≤ 4 ∧
    ((4 : ℝ) ^ levelMeshFine s b)⁻¹ * (s * b) ≤ 1024 := by
  obtain ⟨hε, _, _, _, hs, _, hb₁, hℓ, _, _, _, _, _, _, hshort, _, hlog⟩ := hb
  intro u i
  have hℓ₀ : 0 ≤ ℓ := (one_div_pos.mpr hε).le.trans hℓ
  have hsu : s ≤ u := levelSbar_ge hℓ₀
  have hu : 4 ≤ u := hs.trans hsu
  have huR : (u : ℝ) ≤ (1 / 16 : ℝ) * N :=
    hshort.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hu16 : 16 * u ≤ N := by
    exact_mod_cast (show 16 * (u : ℝ) ≤ N by linarith)
  have hb₀ : 0 < b := by linarith only [hb₁]
  have hc : ((4 : ℝ) ^ levelMeshCoarse s b ℓ)⁻¹ * (u * b) ≤ 4 :=
    invMesh_mul_le (by positivity)
  have hf₀ := invMesh_mul_le (x := (s : ℝ) * b / 256) (by positivity)
  have hf : ((4 : ℝ) ^ levelMeshFine s b)⁻¹ * (s * b) ≤ 1024 := by
    change ((4 : ℝ) ^ levelMeshFine s b)⁻¹ * (s * b / 256) ≤ 4 at hf₀
    rw [← mul_div_assoc] at hf₀
    linarith
  refine ⟨hsu, hu, hu16, ?_, hc, hf⟩
  let A := twoEndedGrowthSize η d v P ξ N
  let x := (N : ℝ) * A / (s * b)
  have hA : 0 ≤ A := by unfold A twoEndedGrowthSize; positivity
  have hx : 0 ≤ x := by positivity
  have hsbu : (s : ℝ) * b ≤ u * b :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hsu) hb₀.le
  have hiEq : (i : ℤ) = levelMeshCoarse s b ℓ := Int.toNat_of_nonneg hi
  have hc' : ((4 : ℝ) ^ i)⁻¹ * (s * b) ≤ 4 := by
    rw [← zpow_natCast, hiEq]
    exact (mul_le_mul_of_nonneg_left hsbu (by positivity)).trans hc
  have hx' : ((4 : ℝ) ^ i)⁻¹ * N * A ≤ 4 * x := by
    dsimp only [x]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (s : ℝ) * b)).2
    calc
      _ = (((4 : ℝ) ^ i)⁻¹ * (s * b)) * (N * A) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right hc' (show 0 ≤ (N : ℝ) * A by positivity) using 1
  have hlog' : Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * A) ≤ 2 * Real.log (2 + x) := by
    rw [show (2 : ℝ) * Real.log (2 + x) = Real.log ((2 + x) ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by nlinarith only [hx', sq_nonneg x])
  have he := mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) u)
  have hf := mul_le_mul_of_nonneg_right hεhalf (Nat.cast_nonneg (α := ℝ) N)
  change (u : ℝ) * Real.log (2 + x) ≤ ε * N at hlog
  change (u : ℝ) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * A) ≤ N
  linarith only [he, hf, hlog]

end KPZ.LongFlat
