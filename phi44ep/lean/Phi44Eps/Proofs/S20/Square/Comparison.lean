module

public import Phi44Eps.Statements.S20.GainStatements
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparison of fourth moments

The error in the use of Wick's formula at paper line 9010 is bounded by the
fourth moments of the two centred Gaussian variables and of the two normalized
comparison errors. The estimate below keeps the small factor outside the
fourth powers.
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.LowerSquare

private theorem max_fourth_le (a b c d : ℝ) :
    max (max |a| |b|) (max |c| |d|) ^ 4 ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  rcases max_cases (max |a| |b|) (max |c| |d|) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
    rcases max_cases |a| |b| with ⟨h', -⟩ | ⟨h', -⟩ <;>
      rw [h', ← abs_pow, abs_of_nonneg (by positivity)] <;>
      linarith [show 0 ≤ a ^ 4 by positivity, show 0 ≤ b ^ 4 by positivity,
        show 0 ≤ c ^ 4 by positivity, show 0 ≤ d ^ 4 by positivity]
  · rw [h]
    rcases max_cases |c| |d| with ⟨h', -⟩ | ⟨h', -⟩ <;>
      rw [h', ← abs_pow, abs_of_nonneg (by positivity)] <;>
      linarith [show 0 ≤ a ^ 4 by positivity, show 0 ≤ b ^ 4 by positivity,
        show 0 ≤ c ^ 4 by positivity, show 0 ≤ d ^ 4 by positivity]

private theorem fourth_error (a b d e δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 3) :
    |(a + δ * d) ^ 2 * (b + δ * e) ^ 2 - a ^ 2 * b ^ 2| ≤
      85 * δ * (a ^ 4 + b ^ 4 + d ^ 4 + e ^ 4) := by
  let M := max (max |a| |b|) (max |d| |e|)
  have ha : |a| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hb : |b| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hd : |d| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have he : |e| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  let u := a + δ * d
  let v := b + δ * e
  have hu : |u| ≤ 4 * M := by
    dsimp only [u]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hδ]
    calc _ ≤ M + 3 * M := add_le_add ha (mul_le_mul hδ' hd (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hv : |v| ≤ 4 * M := by
    dsimp only [v]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hδ]
    calc _ ≤ M + 3 * M := add_le_add hb (mul_le_mul hδ' he (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hplus : |u * v + a * b| ≤ 17 * M ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ (4 * M) * (4 * M) + M * M :=
        add_le_add (mul_le_mul hu hv (abs_nonneg _) (by positivity))
          (mul_le_mul ha hb (abs_nonneg _) hM)
      _ = _ := by ring
  have hminus : |u * v - a * b| ≤ 5 * δ * M ^ 2 := by
    rw [show u * v - a * b = δ * (d * v + a * e) by dsimp only [u, v]; ring,
      abs_mul, abs_of_nonneg hδ]
    calc _ ≤ δ * (|d * v| + |a * e|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hδ
      _ = δ * (|d| * |v| + |a| * |e|) := by rw [abs_mul, abs_mul]
      _ ≤ δ * (M * (4 * M) + M * M) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul hd hv (abs_nonneg _) hM) (mul_le_mul ha he (abs_nonneg _) hM)) hδ
      _ = _ := by ring
  change |u ^ 2 * v ^ 2 - a ^ 2 * b ^ 2| ≤ _
  rw [show u ^ 2 * v ^ 2 - a ^ 2 * b ^ 2 = (u * v - a * b) * (u * v + a * b) by ring, abs_mul]
  calc _ ≤ (5 * δ * M ^ 2) * (17 * M ^ 2) := mul_le_mul hminus hplus (abs_nonneg _) (by positivity)
    _ = 85 * δ * M ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_fourth_le a b d e) (by positivity)

/-- The expected error of the product of two squares, with a normalized
fourth-moment bound for each of the comparison errors. -/
theorem fourth_comparison {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {a b d e : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 3)
    (ha : Integrable (fun ω => a ω ^ 4) P) (hb : Integrable (fun ω => b ω ^ 4) P)
    (hd : Integrable (fun ω => d ω ^ 4) P) (he : Integrable (fun ω => e ω ^ 4) P)
    (ham : AEMeasurable a P) (hbm : AEMeasurable b P)
    (hdm : AEMeasurable d P) (hem : AEMeasurable e P)
    (hab : Integrable (fun ω => a ω ^ 2 * b ω ^ 2) P) :
    Integrable (fun ω => (a ω + δ * d ω) ^ 2 * (b ω + δ * e ω) ^ 2) P ∧
      |(∫ ω, (a ω + δ * d ω) ^ 2 * (b ω + δ * e ω) ^ 2 ∂P) -
        ∫ ω, a ω ^ 2 * b ω ^ 2 ∂P| ≤
        85 * δ * ((∫ ω, a ω ^ 4 ∂P) + (∫ ω, b ω ^ 4 ∂P) +
          (∫ ω, d ω ^ 4 ∂P) + ∫ ω, e ω ^ 4 ∂P) := by
  let U := fun ω => (a ω + δ * d ω) ^ 2 * (b ω + δ * e ω) ^ 2
  let V := fun ω => a ω ^ 2 * b ω ^ 2
  have hm : AEMeasurable U P := ((ham.add (hdm.const_mul δ)).pow_const 2).mul
    ((hbm.add (hem.const_mul δ)).pow_const 2)
  have hD : Integrable (fun ω => U ω - V ω) P := by
    refine ((((ha.add hb).add hd).add he).const_mul (85 * δ)).mono'
      (hm.sub hab.aemeasurable).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact fourth_error _ _ _ _ _ hδ hδ'
  have hi : Integrable U P := by
    convert hD.add hab using 1
    funext ω
    simp only [Pi.add_apply, V]
    ring
  refine ⟨hi, ?_⟩
  change |(∫ ω, U ω ∂P) - ∫ ω, V ω ∂P| ≤ _
  rw [← integral_sub hi hab]
  calc
    _ ≤ (∫ ω, ‖U ω - V ω‖ ∂P) := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ (∫ ω, 85 * δ * (a ω ^ 4 + b ω ^ 4 + d ω ^ 4 + e ω ^ 4) ∂P) :=
      integral_mono hD.norm ((((ha.add hb).add hd).add he).const_mul _) fun ω => by
        rw [Real.norm_eq_abs]
        exact fourth_error _ _ _ _ _ hδ hδ'
    _ = _ := by
      rw [integral_const_mul]
      change 85 * δ * (∫ ω, (((fun ω => a ω ^ 4) + (fun ω => b ω ^ 4)) +
        (fun ω => d ω ^ 4) + (fun ω => e ω ^ 4)) ω ∂P) = _
      rw [integral_add' ((ha.add hb).add hd) he, integral_add' (ha.add hb) hd, integral_add' ha hb]

end Phi44Eps.Proofs.LowerSquare
