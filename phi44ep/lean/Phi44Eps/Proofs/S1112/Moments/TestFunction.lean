module

public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S1112.Moments.Kernel
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Infrared.BoxSum
import Phi44Eps.Proofs.S5.Infrared.Main
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# Averages against a test function

Paper `paper/phi44eps.tex`, lines 3764, 3807 and 3839–3843. Let `f` vanish outside `[-a,a]³` with `|f| ≤ M`, and `R ≥ 1`. On the lattice `f^R(x) = R^{-(3+α)/2} f(x/R)` vanishes outside a finite box,
`|f^R| ≤ M R^{-(3+α)/2}`, and `∑_x |f^R(x)| ≤ 27 max(a,1)³ M R^{(3-α)/2}`. By the infrared bound `E[Φ_R(f)²] ≤ C_a M²` for the critical field (e.scal.second, the part for the lattice).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ScalingMoments

variable {ε a M R : ℝ} {f : Space → ℝ}

/-- The box that contains the support of `f^R`. -/
noncomputable def testBox (a R : ℝ) : Finset Site := box ⌊max a 1 * R⌋₊

theorem unitSource_eq_zero (hf : SupportedInCube a f) (hR : 1 ≤ R) {x : Site} (hx : x ∉ testBox a R) : unitSource ε R f x = 0 := by
  have hR0 : 0 < R := one_pos.trans_le hR
  rw [testBox, Infrared.mem_box_iff] at hx
  push Not at hx
  obtain ⟨k, hk⟩ := hx
  have h1 : max a 1 * R < |(x k : ℝ)| := by
    have h2 := Nat.lt_floor_add_one (max a 1 * R)
    have h3 : ((⌊max a 1 * R⌋₊ : ℝ) + 1) ≤ |(x k : ℝ)| := by exact_mod_cast hk
    linarith
  rw [unitSource, hf (scaledSite R x) ⟨k, ?_⟩, mul_zero]
  have e : scaledSite R x k = R⁻¹ * (x k : ℝ) := by simp [scaledSite, siteToSpace]
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hR0), inv_mul_eq_div, lt_div_iff₀ hR0]
  exact (mul_le_mul_of_nonneg_right (le_max_left a 1) hR0.le).trans_lt h1

/-- `Φ_R(f)` is a finite sum. -/
theorem rescaledField_eq (hf : SupportedInCube a f) (hR : 1 ≤ R) (φ : Field) : rescaledField ε R f φ = linearSum (testBox a R) (unitSource ε R f) φ := by
  rw [rescaledField, fieldPairing, linearSum]
  exact tsum_eq_sum fun x hx => by rw [unitSource_eq_zero hf hR hx, zero_mul]

theorem abs_unitSource_le (hM : ∀ x, |f x| ≤ M) (hR : 1 ≤ R) (x : Site) : |unitSource ε R f x| ≤ M * R ^ (-((3 + alphaExp ε) / 2)) := by
  have h : 0 ≤ R ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_nonneg (zero_le_one.trans hR) _
  rw [unitSource, abs_mul, abs_of_nonneg h, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) h

theorem card_testBox_le (a : ℝ) (hR : 1 ≤ R) : ((testBox a R).card : ℝ) ≤ 27 * max a 1 ^ 3 * R ^ 3 := by
  have h1 : 1 ≤ max a 1 * R := one_le_mul_of_one_le_of_one_le (le_max_right a 1) hR
  have h2 := Nat.floor_le (zero_le_one.trans h1)
  rw [testBox, Pressure.card_box]
  push_cast
  calc (2 * (⌊max a 1 * R⌋₊ : ℝ) + 1) ^ 3 ≤ (3 * (max a 1 * R)) ^ 3 := by gcongr; linarith
    _ = _ := by ring

/-- `∑_x |f^R(x)| ≤ 27 max(a,1)³ M R^{(3-α)/2}` (line 3807). -/
theorem sum_abs_unitSource_le (hM : ∀ x, |f x| ≤ M) (hR : 1 ≤ R) :
    ∑ x ∈ testBox a R, |unitSource ε R f x| ≤ 27 * max a 1 ^ 3 * M * R ^ ((3 - alphaExp ε) / 2) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine (sum_le_card_nsmul _ _ _ fun x _ => abs_unitSource_le hM hR x).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_testBox_le a hR) (by positivity)).trans_eq ?_
  have e : R ^ ((3 - alphaExp ε) / 2) = R ^ 3 * R ^ (-((3 + alphaExp ε) / 2)) := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR0]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- **The second moment of an average** (e.scal.second, line 3841) for the critical field on the lattice. -/
theorem exists_secondMoment_le : ∃ C : ℝ → ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (a M : ℝ) (f : Space → ℝ), SupportedInCube a f → (∀ x, |f x| ≤ M) →
    ∀ g : ℝ≥0∞, 0 < g → ∀ R : ℝ, 1 ≤ R →
      Integrable (fun φ => rescaledField ε R f φ ^ 2) (criticalLaw ε g) ∧ ∫ φ, rescaledField ε R f φ ^ 2 ∂criticalLaw ε g ≤ C a * M ^ 2 := by
  obtain ⟨C, hC, H⟩ := exists_green_form_le
  obtain ⟨C', hI⟩ := infraredBoundLattice
  refine ⟨fun a => C * (27 * max a 1 ^ 3 * (1 + 27 * max a 1 ^ 3)), fun ε hε a M f hf hM g hg R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hgb := (susceptibilityThresholdDivergence ε hε g hg).1
  have hE : HasExpMoments (criticalLaw ε g) := (absQuadratic_le hε hgb le_rfl ∅ 0).1
  simp only [rescaledField_eq hf hR]
  refine ⟨?_, ?_⟩
  · simpa only [sq] using ((GrowingSource.isLocal_linearSum _ _).mul (GrowingSource.isLocal_linearSum _ _)).integrable hE
  set S := testBox a R
  set t := unitSource ε R f
  have h1 : ∫ φ, linearSum S t φ ^ 2 ∂criticalLaw ε g ≤ ∑ x ∈ S, ∑ y ∈ S, t x * greenKernel ε (x - y) * t y := (hI ε hε g _ hgb (Or.inl le_rfl)).2.1 S t
  have hG (w : Site) : 0 ≤ greenKernel ε w := greenKernel_nonneg hε w
  have h2 : ∑ x ∈ S, ∑ y ∈ S, t x * greenKernel ε (x - y) * t y ≤ ∑ x ∈ S, ∑ y ∈ S, |t x| * greenKernel ε (x - y) * |t y| := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hG _)]
  refine h1.trans (h2.trans ((H ε hε S (fun x => |t x|) _ _ R (fun x => abs_nonneg _) (abs_unitSource_le hM hR) (sum_abs_unitSource_le hM hR) hR).trans (le_of_eq ?_)))
  have e1 : R ^ (-((3 + alphaExp ε) / 2)) * R ^ alphaExp ε = R ^ (-((3 - alphaExp ε) / 2)) := by rw [← Real.rpow_add hR0]; congr 1; ring
  have e2 : R ^ ((3 - alphaExp ε) / 2) * R ^ (alphaExp ε - 3) = R ^ (-((3 - alphaExp ε) / 2)) := by rw [← Real.rpow_add hR0]; congr 1; ring
  have e3 : R ^ ((3 - alphaExp ε) / 2) * R ^ (-((3 - alphaExp ε) / 2)) = 1 := by rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
  calc _ = C * (27 * max a 1 ^ 3 * M ^ 2 * (R ^ ((3 - alphaExp ε) / 2) * (R ^ (-((3 + alphaExp ε) / 2)) * R ^ alphaExp ε +
        27 * max a 1 ^ 3 * (R ^ ((3 - alphaExp ε) / 2) * R ^ (alphaExp ε - 3))))) := by ring
    _ = C * (27 * max a 1 ^ 3 * M ^ 2 * ((R ^ ((3 - alphaExp ε) / 2) * R ^ (-((3 - alphaExp ε) / 2))) * (1 + 27 * max a 1 ^ 3))) := by rw [e1, e2]; ring
    _ = _ := by rw [e3]; ring

end Phi44Eps.Proofs.ScalingMoments
