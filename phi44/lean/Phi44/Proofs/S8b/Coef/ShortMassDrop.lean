module

public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Defs.S8a.StepObjectsZ4
import Phi44.Proofs.S8b.Coef.KernelMass
import Phi44.Proofs.S8b.Coef.ShortSandwich
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass stability of the lattice short drop

The short drop is a sandwich of two conditional means and a conditioned
covariance. Changing its mass changes one of the three localized factors at
a time (paper line 2164).
-/

open Real

namespace Phi44.Proofs

/-- A common exponential envelope for the short factors and their mass differences. -/
public theorem coef_short_row_envelope
    (hd : ReferenceKernels.massDerivative.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ a > (0 : ℝ), ∃ B > (0 : ℝ), ∀ (m : ℕ) (ν : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Site,
        let L := (b : ℝ) ^ m
        let d := siteNorm (x - (↑(b ^ m) : ℤ) • y) / L
        |condMeanZ4 b 0 m ν t x y| ≤ B * L⁻¹ * exp (-a * d) ∧
        |condMeanZ4 b 0 m ν t x y - condMeanZ4 b 0 m ν 0 x y| ≤
          B * L⁻¹ * √t * exp (-a * d) ∧
        |refGammaZ4 b m ν t x y| ≤ B * exp (-a * siteNorm (x - y)) ∧
        |refGammaZ4 b m ν t x y - refGammaZ4 b m ν 0 x y| ≤ B * √t * exp (-a * siteNorm (x - y)) := by
  obtain ⟨a₁, ha₁, B₁, hB₁, hmass⟩ := coef_short_kernel_mass hd hg b hb ho
  obtain ⟨a₀, ha₀, B₀, hB₀, hg⟩ := hg
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  let a := min a₀ a₁ / b
  have ha : 0 < a := div_pos (lt_min ha₀ ha₁) hb₀
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ha₀' : a ≤ a₀ := (div_le_self (lt_min ha₀ ha₁).le hb₁).trans (min_le_left _ _)
  have ha₁' : a ≤ a₁ := (div_le_self (lt_min ha₀ ha₁).le hb₁).trans (min_le_right _ _)
  have hag₀ : a ≤ a₀ / b := div_le_div_of_nonneg_right (min_le_left _ _) hb₀.le
  have hag₁ : a ≤ a₁ / b := div_le_div_of_nonneg_right (min_le_right _ _) hb₀.le
  refine ⟨a, ha, B₀ + B₁, add_pos hB₀ hB₁, ?_⟩
  intro m ν hν t ht x y L d
  have hL : 0 < L := by dsimp [L]; positivity
  have hB₀' : B₀ ≤ B₀ + B₁ := le_add_of_nonneg_right hB₁.le
  have hB₁' : B₁ ≤ B₀ + B₁ := le_add_of_nonneg_left hB₀.le
  have hE (ρ s : ℝ) (hρ : a ≤ ρ) (hs : 0 ≤ s) : exp (-ρ * s) ≤ exp (-a * s) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hρ) hs)
  have hn : 0 ≤ siteNorm (x - y) := sqrt_nonneg _
  have hnd : 0 ≤ d := div_nonneg (sqrt_nonneg _) hL.le
  have hJ := (hg b hb ho m ν hν t ht).2.2.2.2.2.1 0 (Nat.zero_le _) x y
  have hΓ := (hg b hb ho m ν hν t ht).2.2.2.2.2.2.1 x y
  have hJ' := (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (by positivity)).trans hJ)
  obtain ⟨hδJ, hδΓ⟩ := hmass m ν hν t ht x y
  simp only [Nat.sub_zero, mul_div_assoc] at hJ' hδJ
  rw [show -a₀ * siteNorm (x - y) / b = -(a₀ / b) * siteNorm (x - y) by ring] at hΓ
  rw [show -a₁ * siteNorm (x - y) / b = -(a₁ / b) * siteNorm (x - y) by ring] at hδΓ
  exact ⟨hJ'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hB₀' (by positivity))
      (hE a₀ d ha₀' hnd) (exp_nonneg _) (by positivity)),
    hδJ.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₁' (by positivity))
      (sqrt_nonneg _)) (hE a₁ d ha₁' hnd) (exp_nonneg _) (by positivity)),
    hΓ.trans (mul_le_mul hB₀' (hE _ _ hag₀ hn) (exp_nonneg _) (by positivity)),
    hδΓ.trans (mul_le_mul (mul_le_mul_of_nonneg_right hB₁' (sqrt_nonneg _))
      (hE _ _ hag₁ hn) (exp_nonneg _) (by positivity))⟩

/-- The short sandwich retains its exponential localization in the mass
comparison and gains the factor √t. -/
public theorem coef_short_sandwich_mass
    (hd : ReferenceKernels.massDerivative.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ a > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (m : ℕ) (ν : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Site,
        let L := (b : ℝ) ^ m
        let S τ := fun uv : Site × Site => condMeanZ4 b 0 m ν τ x uv.1 *
          refGammaZ4 b m ν τ uv.1 uv.2 * condMeanZ4 b 0 m ν τ y uv.2
        Summable (S t) ∧ |∑' uv, S t uv| ≤ C * L⁻¹ ^ 2 * exp (-a * (siteNorm (x - y) / L)) ∧
        |(∑' uv, S t uv) - ∑' uv, S 0 uv| ≤
          C * L⁻¹ ^ 2 * √t * exp (-a * (siteNorm (x - y) / L)) := by
  obtain ⟨a, ha, B, hB, henv⟩ := coef_short_row_envelope hd hg b hb ho
  obtain ⟨U, hU, hS⟩ := coef_short_sandwich_bound ha
  refine ⟨a / 2, half_pos ha, 3 * U * B ^ 3, by positivity, ?_⟩
  intro m ν hν t ht x y L S
  let s := b ^ m
  have hL : 0 < L := by dsimp [L]; positivity
  have hs : (s : ℝ) = L := by simp [s, L]
  let J τ := condMeanZ4 b 0 m ν τ
  let Γ τ := refGammaZ4 b m ν τ
  have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbase τ (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :=
    hS s (J τ x) (J τ y) (Γ τ) x y (B₁ := B * L⁻¹) (B₂ := B * L⁻¹) (by positivity) (by positivity) hB.le
      (fun u => by rw [hs]; exact (henv m ν hν τ hτ x u).1)
      (fun u => by rw [hs]; exact (henv m ν hν τ hτ y u).1)
      (fun u v => (henv m ν hν τ hτ u v).2.2.1)
  let f₁ (uv : Site × Site) := (J t x uv.1 - J 0 x uv.1) * Γ t uv.1 uv.2 * J t y uv.2
  let f₂ (uv : Site × Site) := J 0 x uv.1 * (Γ t uv.1 uv.2 - Γ 0 uv.1 uv.2) * J t y uv.2
  let f₃ (uv : Site × Site) := J 0 x uv.1 * Γ 0 uv.1 uv.2 * (J t y uv.2 - J 0 y uv.2)
  have h₁ := hS s (fun u => J t x u - J 0 x u) (J t y) (Γ t) x y (B₁ := B * L⁻¹ * √t) (B₂ := B * L⁻¹)
    (by positivity) (by positivity) hB.le
    (fun u => by rw [hs]; exact (henv m ν hν t ht x u).2.1)
    (fun u => by rw [hs]; exact (henv m ν hν t ht y u).1)
    (fun u v => (henv m ν hν t ht u v).2.2.1)
  have h₂ := hS s (J 0 x) (J t y) (fun u v => Γ t u v - Γ 0 u v) x y (B₁ := B * L⁻¹) (B₂ := B * L⁻¹)
    (by positivity) (by positivity) (mul_nonneg hB.le (sqrt_nonneg _))
    (fun u => by rw [hs]; exact (henv m ν hν 0 hz x u).1)
    (fun u => by rw [hs]; exact (henv m ν hν t ht y u).1)
    (fun u v => (henv m ν hν t ht u v).2.2.2)
  have h₃ := hS s (J 0 x) (fun u => J t y u - J 0 y u) (Γ 0) x y (B₁ := B * L⁻¹) (B₂ := B * L⁻¹ * √t)
    (by positivity) (by positivity) hB.le
    (fun u => by rw [hs]; exact (henv m ν hν 0 hz x u).1)
    (fun u => by rw [hs]; exact (henv m ν hν t ht y u).2.1)
    (fun u v => (henv m ν hν 0 hz u v).2.2.1)
  have hn (f : Site × Site → ℝ) (hf : Summable f) : |∑' uv, f uv| ≤ ∑' uv, |f uv| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) hf.norm
  have h₀s : Summable (S 0) := (hbase 0 hz).1
  have htS : Summable (S t) := (hbase t ht).1
  have hbnd := (hn (S t) htS).trans (hbase t ht).2
  rw [hs] at hbnd
  refine ⟨htS, hbnd.trans ?_, ?_⟩
  · have hh : U * (B * L⁻¹ * (B * L⁻¹) * B) ≤ 3 * U * B ^ 3 * L⁻¹ ^ 2 := by
      calc
        _ = U * B ^ 3 * L⁻¹ ^ 2 := by ring
        _ ≤ _ := by linarith only [show 0 ≤ U * B ^ 3 * L⁻¹ ^ 2 by positivity]
    exact mul_le_mul_of_nonneg_right hh (exp_nonneg _)
  have hE (uv : Site × Site) : S t uv - S 0 uv = f₁ uv + f₂ uv + f₃ uv := by
    dsimp only [S, f₁, f₂, f₃, J, Γ]
    ring
  have hs₁ : Summable f₁ := h₁.1
  have hs₂ : Summable f₂ := h₂.1
  have hs₃ : Summable f₃ := h₃.1
  rw [← htS.tsum_sub h₀s]
  simp_rw [hE]
  rw [(hs₁.add hs₂).tsum_add hs₃, hs₁.tsum_add hs₂]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  refine (add_le_add (add_le_add ((hn f₁ hs₁).trans h₁.2) ((hn f₂ hs₂).trans h₂.2))
    ((hn f₃ hs₃).trans h₃.2)).trans_eq ?_
  rw [hs]
  ring

end Phi44.Proofs
