module

public import SigmaModel.Defs.Step.Prefix
public import SigmaModel.Proofs.Exp.ReferenceWindows.Scales
public import SigmaModel.Proofs.Loc.Far.Scales
import Mathlib.Tactic.Linarith

/-! Chain setup for the stiffness intervals (L1016–L1024, L2142–L2146) and rectangular
chains (L2771). Use `chainSetup` for compatible grids and `rectChainSetup` for ordinary
rectangular chains; the existing `LocFar.strengthRatio` is the scalar ratio lemma. -/

public section

namespace SigmaModel.Tools

/-- The stiffness decrement is nonnegative for dimensions at least three. -/
theorem stiffGamma_nonneg {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) :
    0 ≤ stiffGamma n L :=
  ExpReferenceWindows.gamma_nonneg hn hL

/-- The common consecutive stiffness ratio is at least one. -/
theorem one_le_stiffRatio {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) :
    1 ≤ 4 + 2 * stiffGamma n L := by
  linarith [stiffGamma_nonneg hn hL]

/-- Common input bounds for estimates on a prefix of a compatible chain. -/
structure ChainSetup (n L : ℕ) (X : TorusChain) (g : ℕ → StepGrid) (A : ℕ → ℝ)
    (b : ℕ → ℝ) (i : ℕ) : Prop where
  gamma_nonneg : 0 ≤ stiffGamma n L
  one_le_Q : 1 ≤ 4 + 2 * stiffGamma n L
  compatible : X.IsCompatible g i
  one_le : ∀ k ≤ i, 1 ≤ b k
  regular : ∀ k < i, (g k).IsRegular A
  ratio : ∀ k < i, b k ≤ (4 + 2 * stiffGamma n L) * b (k + 1)

namespace ChainSetup

variable {n L : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {A : ℕ → ℝ}
  {b : ℕ → ℝ} {i : ℕ}

/-- Strengths on the entire prefix are positive. -/
theorem positive (h : ChainSetup n L X g A b i) {k : ℕ} (hk : k ≤ i) :
    0 < b k :=
  zero_lt_one.trans_le (h.one_le k hk)

/-- Regularity and positive strengths, in the form used by history and density lemmas. -/
theorem steps (h : ChainSetup n L X g A b i) :
    ∀ k < i, (g k).IsRegular A ∧ 0 < b k :=
  fun k hk => ⟨h.regular k hk, h.positive hk.le⟩

/-- Regularity and the consecutive strength bound, as used by action derivatives. -/
theorem regAll (h : ChainSetup n L X g A b i) :
    ∀ k < i, (g k).IsRegular A ∧ b k ≤ (4 + 2 * stiffGamma n L) * b (k + 1) :=
  fun k hk => ⟨h.regular k hk, h.ratio k hk⟩

/-- Restrict the common setup to any shorter prefix. -/
theorem restrict (h : ChainSetup n L X g A b i) {j : ℕ} (hj : j ≤ i) :
    ChainSetup n L X g A b j where
  gamma_nonneg := h.gamma_nonneg
  one_le_Q := h.one_le_Q
  compatible := fun k hk => h.compatible k (hk.trans_le hj)
  one_le := fun k hk => h.one_le k (hk.trans hj)
  regular := fun k hk => h.regular k (hk.trans_le hj)
  ratio := fun k hk => h.ratio k (hk.trans_le hj)

end ChainSetup

/-- Every in-range stiffness is at least one when the terminal stiffness is at least two. -/
theorem one_le_strength {n : ℕ} {s : StepScales n}
    (hγ : 0 ≤ stiffGamma n s.L) (hH : 2 ≤ s.H) {i : ℕ} {b : ℝ}
    (hb : s.InRange i b) : 1 ≤ b := by
  have hh : 2 ≤ s.h i := by
    unfold StepScales.h stepH
    exact hH.trans (le_add_of_nonneg_right (by positivity))
  linarith [hb.1]

/-- Assemble the uniform setup from the scale intervals and grid assumptions. -/
theorem chainSetup {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {s : StepScales n} (hsL : s.L = L) (hH : 2 ≤ s.H)
    {X : TorusChain} {g : ℕ → StepGrid} {A : ℕ → ℝ} {b : ℕ → ℝ} {i : ℕ}
    (hi : i ≤ s.N) (hrange : ∀ k ≤ i, s.InRange k (b k))
    (hcompatible : X.IsCompatible g i) (hregular : ∀ k < i, (g k).IsRegular A) :
    ChainSetup n L X g A b i := by
  have hγ := stiffGamma_nonneg hn (by omega : 1 ≤ L)
  obtain ⟨hQ, hratio⟩ := LocFar.strengthRatio hn hL hsL hH hi hrange
  refine ⟨hγ, hQ, hcompatible, ?_, hregular, hratio⟩
  intro k hk
  exact one_le_strength (by rwa [hsL]) hH (hrange k hk)

/-- Assemble the setup for an ordinary grid on rectangular tori with compatible sides. -/
theorem rectChainSetup {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {s : StepScales n} (hsL : s.L = L) (hH : 2 ≤ s.H)
    {φ : ℝ → ℝ} {g : ℕ → StepGrid} {A : ℕ → ℝ} {b : ℕ → ℝ}
    {t w : ℕ → ℕ} [∀ k, NeZero (t k)] [∀ k, NeZero (w k)] {i : ℕ}
    (hi : i ≤ s.N) (hrange : ∀ k ≤ i, s.InRange k (b k))
    (hgrid : ∀ k < i, g k = ordinaryGrid φ L)
    (hregular : (ordinaryGrid φ L).IsRegular A)
    (hsides : ∀ k < i, t k = L * t (k + 1) ∧ w k = L * w (k + 1)) :
    ChainSetup n L (rectChain t w) g A b i := by
  apply chainSetup hn hL hsL hH hi hrange
  · intro k hk
    rw [hgrid k hk]
    exact rectChain_isCompatible φ L t w i (fun k hk => (hsides k hk).1)
      (fun k hk => (hsides k hk).2) k hk
  · intro k hk
    rwa [hgrid k hk]

end SigmaModel.Tools
