module

public import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S9.ZeroSource.Proof

/-!
# The data of one weak law

Paper `paper/phi44eps.tex`, lines 2726 and 2733–2748. `WeakData c C Cnk ε g lam R` collects Proposition 9.1 at one weak law, with the conditions on the parameters and `0 < g_R ≤ 1`. `exists_weakData`: the
constants are chosen after `C_w` and before `δ`, `g_w`, `R_*`, and all weak laws have these data.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Derivatives

/-- Proposition 9.1 for the law `E_R`, with `0 < g_R ≤ 1`. -/
structure WeakData (c C : ℝ) (Cnk : ℕ → ℕ → ℝ) (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop extends Decaying c C ε g lam R where
  coupling_pos : 0 < runningCoupling ε g lam R
  coupling_le : runningCoupling ε g lam R ≤ 1
  quartic : (Summable fun x : PinnedFamily Site 4 => Real.exp (c * siteDiam x.1 / R) * signedCumulant (cutLaw ε g lam R 0) x.1) ∧
    ∑' x : PinnedFamily Site 4, Real.exp (c * siteDiam x.1 / R) * signedCumulant (cutLaw ε g lam R 0) x.1 ≤ C * runningCoupling ε g lam R * R ^ (3 + 2 * alphaExp ε)
  moments : ∀ n k : ℕ, 1 ≤ n → (Summable fun x : PinnedFamily Site (2 * n) => (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1) ∧
    ∑' x : PinnedFamily Site (2 * n), (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1 ≤
      Cnk n k * runningCoupling ε g lam R ^ (n - 1) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε))

/-- The constants of Proposition 9.1 serve for all weak laws. -/
theorem exists_weakData : ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ (C : ℝ) (Cnk : ℕ → ℕ → ℝ), ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) → WeakData c C Cnk ε g lam R := by
  filter_upwards [decayAtZeroSource] with Cw ⟨c, hc, C, Cnk, h⟩
  refine ⟨c, hc, C, Cnk, ?_⟩
  refine (h.and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono fun K _ ⟨⟨εstar, hε, h1⟩, _, hgw, hR1⟩ => ?_
  refine ⟨min εstar (1 / 10), by positivity, fun ε hε0 hε1 g lam hg R hR hw => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h1 ε hε0 (hε1.trans_le (min_le_left _ _)) g lam hg R hR hw
  have hweak := hw R ⟨hR, le_rfl⟩
  have hR2 : 1 ≤ R := hR1.trans hR
  have hε2 : ε ≤ 1 / 10 := (hε1.trans_le (min_le_right _ _)).le
  exact {
    eps := ⟨hε0, hε2⟩
    param := hg
    one_le := hR2
    chi := hweak.chi_lt_top
    summable := h2.1
    tsum_le := h2.2
    coupling_pos := (runningEquations ε g lam R ⟨hε0, hε2, hg⟩ (one_pos.trans_le hR2) hweak.chi_lt_top).1.coupling_pos
    coupling_le := hweak.coupling.trans hgw.2
    quartic := h3
    moments := h4 }

end Phi44Eps.Proofs.Derivatives
