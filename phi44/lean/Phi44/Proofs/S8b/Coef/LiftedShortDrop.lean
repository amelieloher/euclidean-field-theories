module

public import Phi44.Proofs.S8b.Coef.PeriodizedDrop
public import Phi44.Statements.S8a.ReferenceZ4
import Phi44.Proofs.S8b.Coef.LatticeReverse
import Phi44.Proofs.S8b.Coef.ShortImages
import Phi44.Proofs.S8b.Coef.ShortMassDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing short drops across mass and volume

The central image of the first drop changes by √t. The remaining images
are exponentially localized and gain the ratio of the short scale to the
period (paper line 2164).
-/

open Real

namespace Phi44.Proofs

/-- On shortest representatives, the torus first drop is close to its
massless lattice counterpart in an exponential weight. -/
public theorem coef_short_drop_lift
    (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (hd : ReferenceKernels.massDerivative.Stmt)
    (hr : ReferenceChain.Stmt) (hl : ReferenceChain.onZ4.Stmt) (hc : ReferenceChain.compose.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ a > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N], Even N →
      ∀ (m : ℕ) {ν t : ℝ}, ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ →
      let S := b ^ (m + 1 - 0) * N
      let L := (b : ℝ) ^ m
      ∀ (y : Site) (z : TorusSite S),
        |stepDecrease b m N ν t 1 (coef_reduce S (y + torusLift z)) (coef_reduce S y) -
          stepDecreaseZ4 b m ν 0 1 (y + torusLift z) y| ≤
          C * L⁻¹ ^ 2 * (√t + ((b * N : ℕ) : ℝ)⁻¹) *
            exp (-a * (siteNorm (torusLift z) / L)) := by
  obtain ⟨a, ha, B, hB, hmass⟩ := coef_short_sandwich_mass hd hg b hb ho
  obtain ⟨U, hU, htail⟩ := coef_short_image_tail ha
  refine ⟨a / 3, by positivity, (1 + U) * B, by positivity, ?_⟩
  intro N _ hN m ν t hν ht S L y z
  have hL : 0 < L := by dsimp [L]; positivity
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ht₁ : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht.1.le, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
  have hz : (0 : ℝ) ∈ Set.Icc 0 ((b : ℝ) ^ 2)⁻¹ := ⟨le_rfl, by positivity⟩
  have hS : (S : ℝ) = L * ((b * N : ℕ) : ℝ) := by
    dsimp only [S, L]
    simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_pow, pow_succ]
    ring
  have hD₁ : (1 : ℝ) ≤ ((b * N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_of_lt (NeZero.pos (b * N)))
  have hLS : L ≤ (S : ℝ) := by rw [hS]; exact le_mul_of_one_le_right hL.le hD₁
  let K (w : Site) := stepDecreaseZ4 b m ν t 1 (y + w) y
  have hK (w : Site) : |K w| ≤ (B * L⁻¹ ^ 2) * exp (-a * (siteNorm w / L)) := by
    have H := (coef_stepDecreaseZ4_one hl hg b hb ho m ν hν t ⟨ht.1.le, ht.2⟩ (y + w) y).tsum_eq
    dsimp only [K]
    rw [← H]
    simpa only [add_sub_cancel_left] using (hmass m ν hν t ht₁ (y + w) y).2.1
  have hval := coef_stepDecrease_one_periodize hv hg hr hl hc hb ho hN m hν ht (y + torusLift z) y
  have hf : (fun w : Site => K (torusLift z + (S : ℤ) • w)) =
      (fun w : Site => stepDecreaseZ4 b m ν t 1 ((y + torusLift z) + (S : ℤ) • w) y) := by
    funext w
    simp only [K, add_assoc]
  have htail' := (htail S L hL hLS z K (by positivity) hK).2
  rw [hf, hval.tsum_eq] at htail'
  have hmass' := (hmass m ν hν t ht₁ (y + torusLift z) y).2.2
  have h₀ := (coef_stepDecreaseZ4_one hl hg b hb ho m ν hν 0 hz (y + torusLift z) y).tsum_eq
  have ht' := (coef_stepDecreaseZ4_one hl hg b hb ho m ν hν t ⟨ht.1.le, ht.2⟩ (y + torusLift z) y).tsum_eq
  rw [ht', h₀, add_sub_cancel_left] at hmass'
  let d := siteNorm (torusLift z) / L
  have hd₀ : 0 ≤ d := div_nonneg (sqrt_nonneg _) hL.le
  have hslow : exp (-a * d) ≤ exp (-(a / 3) * d) :=
    exp_le_exp.mpr (by nlinarith only [mul_nonneg ha.le hd₀])
  have hmass'' := hmass'.trans (mul_le_mul_of_nonneg_left hslow (by positivity))
  have hsize : L / (S : ℝ) = ((b * N : ℕ) : ℝ)⁻¹ := by
    rw [hS, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  rw [hsize] at htail'
  have h := abs_sub_le
    (stepDecrease b m N ν t 1 (coef_reduce S (y + torusLift z)) (coef_reduce S y))
    (K (torusLift z)) (stepDecreaseZ4 b m ν 0 1 (y + torusLift z) y)
  refine h.trans ((add_le_add htail' hmass'').trans ?_)
  change U * (B * L⁻¹ ^ 2) * ((b * N : ℕ) : ℝ)⁻¹ * exp (-(a / 3) * d) +
      B * L⁻¹ ^ 2 * √t * exp (-(a / 3) * d) ≤ _
  have h₁ : 0 ≤ B * L⁻¹ ^ 2 * ((b * N : ℕ) : ℝ)⁻¹ * exp (-(a / 3) * d) := by positivity
  have h₂ : 0 ≤ U * B * L⁻¹ ^ 2 * √t * exp (-(a / 3) * d) := by positivity
  nlinarith only [h₁, h₂]

end Phi44.Proofs
