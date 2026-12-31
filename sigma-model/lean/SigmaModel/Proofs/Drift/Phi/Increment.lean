module

public import SigmaModel.Statements.Drift.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic stiffness increment
`DriftPhiIncrement`, paper L2646–L2651. The tangent bounds for the
logarithm give a second-order remainder on the entire positive half-line.
-/

public section

open Real Filter

namespace SigmaModel

namespace DriftPhi

theorem denominator_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (n : ℝ) - 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem log_weight_le_one {D : ℝ} :
    ∃ T : ℝ, 1 < T ∧ ∀ h ≥ T, log h ^ D / h ≤ 1 := by
  have hlog := (isLittleO_log_rpow_rpow_atTop D (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨t, ht⟩ := eventually_atTop.1 hlog
  refine ⟨max 2 t, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro h hh
  have h₂ := (le_max_left 2 t).trans hh
  have hh₀ : 0 < h := by linarith
  have hw : 0 ≤ log h ^ D := rpow_nonneg (log_nonneg (by linarith)) _
  have hb := ht h ((le_max_right 2 t).trans hh)
  simpa [Real.norm_eq_abs, abs_of_nonneg hw, abs_of_pos hh₀, div_le_iff₀ hh₀] using hb

private theorem log_tangent_error {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') :
    |log b' - log b - (b' - b) / b| ≤ (b' - b) ^ 2 / (b * b') := by
  have hupper := log_le_sub_one_of_pos (div_pos hb' hb)
  have hlower := one_sub_inv_le_log_of_pos (div_pos hb' hb)
  rw [log_div hb'.ne' hb.ne'] at hupper hlower
  have heq₁ : b' / b - 1 = (b' - b) / b := by
    rw [sub_div, div_self hb.ne']
  have heq₂ : (b' - b) / b - (1 - (b' / b)⁻¹) = (b' - b) ^ 2 / (b * b') := by
    rw [inv_div]
    field_simp
  rw [heq₁] at hupper
  rw [abs_of_nonpos (sub_nonpos.mpr hupper), ← heq₂]
  linarith

private theorem increment_size {A K D h b b' α ζ : ℝ}
    (hK : 0 ≤ K) (hh : 2 ≤ h) (hb : h / 2 ≤ b)
    (hcoeff : |α| + |ζ| ≤ A) (hw : log h ^ D / h ≤ 1)
    (hr : |b' - b - (α + ζ / b)| ≤ K * (log h ^ D / h ^ 2)) :
    |b' - b| ≤ A + K := by
  have hb₁ : 1 ≤ b := by linarith
  have hh₁ : 1 ≤ h := by linarith
  have hb₀ : 0 < b := by linarith
  have hh₀ : 0 < h := by linarith
  have hz : |ζ / b| ≤ |ζ| := by
    rw [abs_div, abs_of_pos hb₀]
    exact div_le_self (abs_nonneg _) hb₁
  have hh' : log h ^ D / h ^ 2 ≤ 1 := by
    rw [sq, ← div_div]
    exact (div_le_div_of_nonneg_right hw hh₀.le).trans (div_le_self zero_le_one hh₁)
  calc
    |b' - b| = |(α + ζ / b) + (b' - b - (α + ζ / b))| := by ring_nf
    _ ≤ |α + ζ / b| + |b' - b - (α + ζ / b)| := abs_add_le _ _
    _ ≤ (|α| + |ζ|) + K := add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl hz))
      (hr.trans (by simpa using mul_le_mul_of_nonneg_left hh' hK))
    _ ≤ A + K := by linarith

private theorem increment_identity {n L : ℕ} {b b' α ζ : ℝ}
    (hn : 0 < (n : ℝ) - 2) (hb : 0 < b) :
    let p := 2 * π
    let a := ((n : ℝ) - 2) / p
    let e := α + stiffGamma n L
    let η := ζ + stiffGamma n L / p
    let r := b' - b - (α + ζ / b)
    let tail := log b' - log b - (b' - b) / b
    logLength n b' - logLength n b + log L -
        (e / a + (η - e / p) / (a * b)) =
      ((p - 1 / b) * r - ζ / b ^ 2 - tail) / ((n : ℝ) - 2) := by
  dsimp [logLength, stiffGamma]
  have hp : 2 * π ≠ 0 := by positivity
  field_simp
  ring

private theorem scaled_log_error {M h b b' : ℝ} (hh : 0 < h)
    (hb : h / 2 ≤ b) (hb' : h / 3 ≤ b') (hδ : |b' - b| ≤ M) :
    |log b' - log b - (b' - b) / b| ≤ 6 * M ^ 2 / h ^ 2 := by
  have hb₀ : 0 < b := by linarith
  have hb'₀ : 0 < b' := by linarith
  apply (log_tangent_error hb₀ hb'₀).trans
  have hsq : (b' - b) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (b' - b)]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ _
  calc
    (b' - b) ^ 2 / (b * b') ≤ M ^ 2 / (b * b') :=
      div_le_div_of_nonneg_right hsq (by positivity)
    _ ≤ M ^ 2 / (h / 2 * (h / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul hb hb' (by positivity) hb₀.le)
    _ = 6 * M ^ 2 / h ^ 2 := by ring

end DriftPhi

theorem DriftPhiIncrement.proof : DriftPhiIncrement.Stmt := by
  intro n L hn _ A D K hA hD hK
  have hn' := DriftPhi.denominator_pos hn
  obtain ⟨T, hT, hwt⟩ := DriftPhi.log_weight_le_one (D := D)
  let p := 2 * π
  let M := A + K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hp : 1 < p := by dsimp [p]; linarith [pi_gt_three]
  let C := (p * K + 4 * A + 6 * M ^ 2 + 1) / ((n : ℝ) - 2)
  refine ⟨C, max (exp 1) (max T (max 2 (6 * M))), ?_,
    hT.trans_le ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  · dsimp [C]
    positivity
  intro h b b' α ζ hh' hb _ hcoeff hr
  have hh := (le_max_right (exp 1) _).trans hh'
  have hh₂ : 2 ≤ h := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have hlarge : 6 * M ≤ h := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  have hh₀ : 0 < h := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hb₀ : 0 < b := by linarith
  have hδ : |b' - b| ≤ M :=
    DriftPhi.increment_size hK hh₂ hb hcoeff (hwt h ((le_max_left _ _).trans hh)) hr
  have hb' : h / 3 ≤ b' := by
    have := (abs_le.mp hδ).1
    linarith
  refine ⟨hb', ?_⟩
  rw [DriftPhi.increment_identity hn' hb₀, abs_div, abs_of_pos hn']
  have hp' : |p - 1 / b| ≤ p := by
    have hinv : 1 / b ≤ 1 := by simpa using div_le_self zero_le_one hb₁
    rw [abs_of_nonneg (by linarith : 0 ≤ p - 1 / b)]
    have : 0 ≤ 1 / b := by positivity
    linarith
  have hζ : |ζ| ≤ A := by linarith [abs_nonneg α]
  have hb_sq : (h / 2) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb _
  have hζ' : |ζ / b ^ 2| ≤ 4 * A / h ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hb₀)]
    calc
      |ζ| / b ^ 2 ≤ A / b ^ 2 := div_le_div_of_nonneg_right hζ (sq_nonneg _)
      _ ≤ A / (h / 2) ^ 2 := div_le_div_of_nonneg_left hA (by positivity) hb_sq
      _ = 4 * A / h ^ 2 := by ring
  have hlog : 1 ≤ log h := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ((le_max_left _ _).trans hh')
  have hw : 1 / h ^ 2 ≤ log h ^ D / h ^ 2 :=
    div_le_div_of_nonneg_right (one_le_rpow hlog hD) (sq_nonneg _)
  let w := log h ^ D / h ^ 2
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  let r := b' - b - (α + ζ / b)
  let u := log b' - log b - (b' - b) / b
  have hr' : |(p - 1 / b) * r| ≤ (p * K) * w := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hp' hr (abs_nonneg _) (by linarith)
  have hζ'' : |ζ / b ^ 2| ≤ (4 * A) * w := by
    refine hζ'.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  have hu : |u| ≤ (6 * M ^ 2) * w := by
    refine (DriftPhi.scaled_log_error hh₀ hb hb' hδ).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  change |(p - 1 / b) * r - ζ / b ^ 2 - u| / ((n : ℝ) - 2) ≤ C * w
  apply (div_le_iff₀ hn').2
  calc
    |(p - 1 / b) * r - ζ / b ^ 2 - u| ≤ |(p - 1 / b) * r| + |ζ / b ^ 2| + |u| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (p * K + 4 * A + 6 * M ^ 2 + 1) * w := by linarith
    _ = C * w * ((n : ℝ) - 2) := by
      dsimp [C]
      field_simp

end SigmaModel
