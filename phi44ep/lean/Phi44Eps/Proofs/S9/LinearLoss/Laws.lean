module

public import Phi44Eps.Proofs.S9.LinearLoss.Cumulant
import Phi44Eps.Proofs.S9.Transfer.LawBounds
import Phi44Eps.Proofs.S9.Derivatives.Small
import Phi44Eps.Proofs.S9.Derivatives.Norms
import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.S9.LogZ.Jet

/-!
# Uniform cumulant estimates in the one-law situation

Paper `paper/phi44eps.tex`, lines 3113 and 3268–3273. The constants for
the cumulants precede the choice of the static constants.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearLoss

open KernelNorm

theorem configDiam_smul {m : ℕ} {M : ℝ} (hM : 0 < M) (x : Fin m → Space) : configDiam (fun i => M • x i) = M * configDiam x := by
  refine le_antisymm (configDiam_le (mul_nonneg hM.le (configDiam_nonneg x)) fun i j => ?_) ?_
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hM.le]
    exact mul_le_mul_of_nonneg_left (dist_le_configDiam x i j) hM.le
  · rw [← le_div_iff₀' hM]
    refine configDiam_le (div_nonneg (configDiam_nonneg _) hM.le) fun i j => ?_
    rw [le_div_iff₀' hM]
    have h := dist_le_configDiam (fun i => M • x i) i j
    rwa [← smul_sub, norm_smul, Real.norm_of_nonneg hM.le] at h

private theorem exists_rate {cl : ℕ → ℝ} (h : ∀ l, 0 < cl l) (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ l ≤ n, c ≤ cl l := by
  induction n with
  | zero => exact ⟨cl 0, h 0, fun l hl => by rw [Nat.le_zero.1 hl]⟩
  | succ n ih =>
    obtain ⟨c, hc, h1⟩ := ih
    refine ⟨min c (cl (n + 1)), lt_min hc (h _), fun l hl => ?_⟩
    rcases Nat.le_succ_iff.1 hl with h2 | rfl
    · exact (min_le_left _ _).trans (h1 l h2)
    · exact min_le_right _ _

/-- The uniform cumulant estimates on the entire weak interval. -/
theorem exists_laws : ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧
    ForStaticConstants Cw fun S => 1 ≤ S.Rstar ∧ ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam R₀ : ℝ) (R₁ : ℝ≥0∞), IsOneLawSituation S ε g lam R₀ R₁ →
      ∀ r, R₀ ≤ r → ENNReal.ofReal r < R₁ → HasCumulants ε g lam r K c := by
  filter_upwards [Transfer.exists_lawBounds, higherDerivativesSmall, runningWNorms, Derivatives.exists_weakData] with
    Cw ⟨C, Cl, cl, k1⟩ ⟨CN, k2⟩ ⟨CW, k3⟩ ⟨cW, hcW, CW', Cnk, k4⟩
  by_cases hcl : ∀ l, 0 < cl l
  swap
  · refine ⟨1, one_pos, 0, le_rfl, k1.mono ?_⟩
    rintro S - ⟨hS, ε₁, hε₁, k1⟩
    refine ⟨hS, ε₁, hε₁, fun ε h0 h1 g lam R₀ R₁ T r hr hr1 => ?_⟩
    exact absurd ((k1 ε h0 h1).2 g lam T.param ∅ (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h.elim).pos hcl
  obtain ⟨c, hc, hcle⟩ := exists_rate hcl 5
  let K : ℝ := ∑ l ∈ range 6, |Cl l| + |CN 800|
  have hK0 : 0 ≤ K := by positivity
  have hKl (n : ℕ) (hn : n ≤ 5) : Cl n ≤ K :=
    (le_abs_self _).trans ((single_le_sum (f := fun l => |Cl l|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hKN : CN 800 ≤ K := (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨c, hc, K, hK0, (((k1.and k2).and k3).and k4).mono ?_⟩
  rintro S - ⟨⟨⟨⟨hS, ε₁, hε₁, k1⟩, ε₂, hε₂, k2⟩, ε₃, hε₃, k3⟩, ε₄, hε₄, k4⟩
  refine ⟨hS, min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, ?_⟩
  intro ε h0 hε g lam R₀ R₁ T r hr hr1
  have e1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε < ε₃ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε < ε₄ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hstar := T.start.trans hr
  have hr1' := hS.trans hstar
  have hr0 := one_pos.trans_le hr1'
  have hweak : WeakOn S ε g lam (Set.Icc S.Rstar r) := fun u hu => T.weak u ⟨hu.1, (ENNReal.ofReal_le_ofReal hu.2).trans_lt hr1⟩
  have hself := hweak r ⟨hstar, le_rfl⟩
  obtain ⟨hε5, k1⟩ := k1 ε h0 e1
  have b1 := (k1 g lam T.param _ hweak (fun u hu => Set.Icc_subset_Icc_right hu.2) fun u hu => hu.1).subset
    (Set.singleton_subset_iff.2 (⟨hstar, le_rfl⟩ : r ∈ Set.Icc S.Rstar r))
  have b3 := k3 ε h0 e3 g lam T.param r hstar hweak
  have b4 := (k4 ε h0 e4 g lam T.param r hstar hweak).coupling_pos
  have hj := (logZIsLocalJet ε hε5 g lam r T.param hr0 hself.chi_lt_top).2.1
  refine ⟨hr1', hc, hK0, b4.le, ⟨C, Cl, cl, b1⟩, hj, ?_, ?_, ?_⟩
  · intro l hl hl5
    by_cases h : l ≤ 2
    · exact (b3.1 l ⟨hl, h⟩).trans_lt ENNReal.ofReal_lt_top
    · exact (b3.2 l ⟨by omega, by omega⟩).trans_lt ENNReal.ofReal_lt_top
  · intro h hh n hn hn5 x q hq
    have H := b1.higher r (by simp) h hh n hn (fun i => r • x i) q hq
    rw [configDiam_smul hr0, mul_left_comm, mul_div_cancel_left₀ _ hr0.ne'] at H
    refine H.trans ?_
    have hp := Real.exp_pos (-(c * configDiam x))
    have hd := configDiam_nonneg x
    calc _ ≤ K * Real.exp (-(cl n * configDiam x)) := mul_le_mul_of_nonneg_right (hKl n hn5) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hcle n hn5) hd))) hK0
  · intro h hh k hk hk5 x q hq
    have H := (k2 ε h0 e2 g lam T.param r hstar hweak h hh).2 k 800 hk (by omega) (fun i => r • x i) q hq
    rw [configDiam_smul hr0, mul_div_cancel_left₀ _ hr0.ne', div_eq_mul_inv] at H
    refine H.trans ?_
    have hg := pow_nonneg b4.le ((k + 1 + 1) / 2 - 1)
    have hamp : 0 ≤ sourceAmplitude ε r (r • x 0) h := Real.iSup_nonneg fun z => by positivity
    have ha : 0 ≤ (1 + sourceAmplitude ε r (r • x 0) h) ^ 40 := by positivity
    have hd : 0 ≤ ((1 + configDiam x) ^ 800)⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKN hg) ha) hd

end Phi44Eps.Proofs.LinearLoss
