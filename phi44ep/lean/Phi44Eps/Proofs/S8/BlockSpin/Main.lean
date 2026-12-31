module

public import Phi44Eps.Statements.S8.BlockSpin
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S8.BlockSpin.Chain
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S8.Response.Main

/-!
# Lemma 8.6: removing the cutoff from a block

Paper `paper/phi44eps.tex`, lines 2670–2714. The critical field is weak at all lengths `r ≥ R_*` (Proposition 8.3), so the chain of `Chain.lean` applies to it, and the bound of `B₄(r') - B₄(r)` passes to the limit `r' → ∞`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open BlockSpin

/-- **Lemma 8.6, Removing the cutoff from a block** (`l.crit.removal`, line 2672). -/
theorem blockCutoffRemoval : Phi44Eps.BlockCutoffRemoval.Stmt := by
  obtain ⟨A, -, hA⟩ := exists_level_bound
  filter_upwards [criticalMassFlowCritical, slowVariation] with Cw h1 h2
  obtain ⟨_, h1⟩ := h1
  refine ⟨A, ((h1.and h2).and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_⟩
  rintro K - ⟨⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, ⟨-, hδ⟩, -, hK⟩
  refine ⟨min (min ε₁ ε₂) (1 / 10), by positivity, fun ε h0 hε g hg => ?_⟩
  have hε3 := hε.trans_le (min_le_right _ _)
  have hε12 := hε.trans_le (min_le_left _ _)
  obtain ⟨hw, hgb, hweak, -, -⟩ := h1 ε h0 (hε12.trans_le (min_le_left _ _)) g hg
  obtain ⟨h3, h4⟩ := h2 ε h0 (hε12.trans_le (min_le_right _ _)) g _ hgb
  have hp : IsFlowParam ε g (criticalMass ε g) := ⟨h0, hε3.le, hgb⟩
  refine ⟨hw, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := hK.trans hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have H : Setting ε g (criticalMass ε g) R := by
    refine ⟨hp, hR1, fun r hr => (hweak r (hR.trans hr)).chi_lt_top, fun r hr => (hweak r (hR.trans hr)).mass.trans hδ, fun r hr => ?_, fun r hr => ?_⟩
    · have h5 := (h3 r (hR.trans hr) (hweak r (hR.trans hr))).2.2.2.2.2
      have h6 := (runningEquations ε g _ r hp (hR0.trans_le hr) (hweak r (hR.trans hr)).chi_lt_top).2.1
      linarith
    · exact (h4 R r hR hr (hweak.mono fun t ht => hR.trans ht.1)).2
  obtain ⟨h7, h8⟩ := hA H
  obtain ⟨hexp, hmono, hlim⟩ := blockQuartic_limit (R := R) hp hR0
  have hcut (r : ℝ) (hr : R ≤ r) : blockQuartic ε R (criticalCutLaw ε g r 0) = level ε g (criticalMass ε g) R Finset.univ r :=
    blockQuartic_cut hp (hR0.trans_le hr) (hexp r (hR0.trans_le hr))
  refine ⟨⟨?_, (hcut R le_rfl).trans_le h7⟩, fun r hr => ⟨sub_nonneg.2 (hmono r (hR0.trans_le hr)), ?_⟩⟩
  · rw [hcut R le_rfl]
    exact mul_nonneg (norm4_nonneg hR0) blockSum_nonneg
  · refine le_of_tendsto (hlim.sub_const _) ?_
    filter_upwards [eventually_ge_atTop r] with r' hr'
    have h9 := h8 r r' hr hr'
    rwa [← hcut r hr, ← hcut r' (hr.trans hr')] at h9

end Phi44Eps.Proofs
