module

public import KPZ.Proofs.Sec09a.LongFlat.LevelCandidates
public import KPZ.Proofs.Sec09a.LongFlat.MeshBudget
import KPZ.Proofs.Sec09a.LongFlat.NewMaxPassage
import KPZ.Proofs.Sec09a.LongFlat.Passages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mesh intervals of the retained levels

The separation within each parity and the comparison with the observation mesh in
Step 6 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

theorem candidateMeshes_disjoint {t : ℕ → ℕ} (ht : Monotone t) (hpos : 0 < t 0)
    {h : ℝ} (hh : 0 < h) {i j : ℕ} (hij : i + 2 ≤ j) :
    levelMeshCoarse (t (i + 1)) (passageHeight h (i + 1)) (flatPassageLength t i) ≤
    levelMeshFine (t (j + 1)) (passageHeight h (j + 1)) := by
  have htpos (k : ℕ) : (0 : ℝ) < t k := Nat.cast_pos.2 (hpos.trans_le (ht (Nat.zero_le k)))
  have hs : levelSbar (t (i + 1)) (flatPassageLength t i) ≤ t (i + 3) := by
    unfold levelSbar flatPassageLength
    have hdiff : 0 ≤ Real.log (t (i + 3)) - Real.log (t (i + 1)) :=
      sub_nonneg.2 (Real.log_le_log (htpos _) (Nat.cast_le.2 (ht (by omega))))
    have he := Real.exp_le_exp.mpr
      (show 0.9 * (Real.log (t (i + 3)) - Real.log (t (i + 1))) ≤
        Real.log (t (i + 3)) - Real.log (t (i + 1)) by linarith)
    rewrite [Real.exp_sub, Real.exp_log (htpos _), Real.exp_log (htpos _)] at he
    apply Nat.floor_le_of_le
    exact (mul_le_mul_of_nonneg_left he (htpos _).le).trans_eq
      (by field_simp [(htpos (i + 1)).ne'])
  have hpow : (16 : ℝ) ^ (i + 3) ≤ 16 ^ (j + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have he : passageHeight h (i + 3) = 256 * passageHeight h (i + 1) := by
    unfold passageHeight
    rw [show i + 3 = (i + 1) + 2 by omega, pow_add]
    norm_num
    ring
  have hb : 256 * passageHeight h (i + 1) ≤ passageHeight h (j + 1) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right hpow hh.le
  have hℓ : 0 ≤ flatPassageLength t i := sub_nonneg.2
    (Real.log_le_log (htpos _) (Nat.cast_le.2 (ht (by omega))))
  unfold levelMeshCoarse levelMeshFine
  apply Int.log_mono_right
  · have hu : 0 < levelSbar (t (i + 1)) (flatPassageLength t i) :=
      (Nat.cast_pos.1 (htpos _)).trans_le (levelSbar_ge hℓ)
    unfold passageHeight
    positivity
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).2
  calc
    _ = (levelSbar (t (i + 1)) (flatPassageLength t i) : ℝ) *
        (256 * passageHeight h (i + 1)) := by ring
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 (hs.trans (ht (by omega)))) hb
      (by unfold passageHeight; positivity) (by positivity)

theorem observationMesh_le_fine {Ω : Type} [MeasurableSpace Ω] {η : Mollifier}
    {d v δ κ H h b ℓ Cw ε : ℝ} {P : Measure Ω} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    {T r i₀ s a : ℕ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : 256 ≤ H)
    (obs : ObservationBounds η d v P ξ δ κ H T r i₀ h)
    (hsN : s ≤ r * T) (hb : 16 * h ≤ b)
    (base : IsLevelBase η Cw ε P ξ d v (r * T) s a b ℓ) :
    (i₀ : ℤ) ≤ levelMeshFine s b := by
  obtain ⟨_, _, _, _, hs, _, hb₁, _, hhit, _⟩ := base
  have hh : 256 ≤ h := hH.trans ((le_max_right _ _).trans obs.height_ge)
  have hb₀ : 0 < b := by linarith
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  unfold levelMeshFine
  apply (Int.zpow_le_iff_le_log (R := ℝ) (by decide : 1 < 4) (by positivity)).1
  change (4 : ℝ) ^ (i₀ : ℤ) ≤ (s : ℝ) * b / 256
  rw [zpow_natCast]
  rcases obs.forecast_inputs with ⟨_, rfl, _⟩ | ⟨_, hr, hrmax, hheq, hmesh, _⟩
  · rw [pow_zero]
    have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hmul := le_mul_of_one_le_left hb₀.le hs₁
    linarith
  · apply hmesh.trans
    have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hsRatio := hatGrowthSize_le_at_ratioMax hrmax hs (Nat.cast_le.2 hsN)
    have hh₀ : 0 < h := by linarith
    have hratio : (16 : ℝ) ≤ ((s : ℝ) / r) ^ δ := by
      have hcap : hatGrowthSize η d v P ξ s ≤ h * ((s : ℝ) / r) ^ δ := by
        rw [hheq]
        exact hsRatio
      exact le_of_mul_le_mul_right ((hb.trans (hhit.trans hcap)).trans_eq (mul_comm _ _)) hh₀
    have hsr : (1 : ℝ) ≤ (s : ℝ) / r := by
      by_contra! h
      have := Real.rpow_lt_one (by positivity : 0 ≤ (s : ℝ) / r) h hδ
      linarith
    have hs16 : 16 * (r : ℝ) ≤ s := (le_div_iff₀ hr₀).1
      (hratio.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hsr hδ₁))
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).2
    calc
      _ = (16 * (r : ℝ)) * (16 * h) := by ring
      _ ≤ _ := mul_le_mul hs16 hb (by positivity) hs₀.le

end KPZ.LongFlat
