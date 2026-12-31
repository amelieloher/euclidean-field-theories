module

public import Phi44Eps.Statements.S19.KernelStatements
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S19.BlockBounds.Facts
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S9.Size.Amplitude
import Phi44Eps.Proofs.S9.Size.Torus
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The amplitude of `h_r` given `h_R = h`

Paper `paper/phi44eps.tex`, lines 8224–8229 (e.upper.size). The hypotheses e.src.sizehyp of Lemma 9.9 hold by Definition 15.2(iii) and (e.vol.row); the lemma is used with `m = 40` for a chain with the base `(R,h)`, and
`h_r` has the law `B.obs h` in every such chain.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

/-- **The amplitude of `h_r` given `h_R = h`** (`Phi44Eps.BlockBounds.partSize.Stmt`). -/
theorem blockBoundsSize : Phi44Eps.BlockBounds.partSize.Stmt := by
  refine BlockLate.forUpperConstants_of_late fun T C c hC hc => ?_
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have hTC := T.C_pos
  have hC0 : 0 < (1 + c⁻¹) * C := by positivity
  obtain ⟨_, Cm, hS⟩ := observationSizeTorus (T.C + (1 + c⁻¹) * C)
  refine ⟨max (Cm 40) 1, lt_max_of_lt_right one_pos, fun Rstar ε hRs h0 hε H B hBε hB h x => ?_⟩
  subst hBε
  obtain ⟨hr1, -⟩ := BlockLate.of_setting hB hRs h0 hε
  have hε5 : B.ε ≤ 1 / 5 := by linarith
  have hR : 0 < B.R := hB.pos.trans hB.lt
  have hG := hB.good
  have hF := H B.g B.lam B.N B.R (hB.late.trans hB.lt.le) hG
  have hw : HasWeightedMass B.ε (T.C + (1 + c⁻¹) * C) B.R torusNorm (twoPoint (torusCutLaw B.N B.ε B.g B.lam B.R 0)) :=
    Fluctuations.hasWeightedMass_of_row hc hR (by linarith) (fun x => SourceTangent.twoPoint_nonneg h0.le hε5 hG.ferroParam hR x) hF.row
  have hb : IsChainBase (ENNReal.ofReal B.R) h := ⟨ENNReal.ofReal_pos.2 hR, fun h => absurd h ENNReal.ofReal_ne_top⟩
  obtain ⟨Ω, _, P, φ, Z, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam _ h h0.le hε5 hG.ferroParam hb
  have hrc : B.r ∈ chainLengths (ENNReal.ofReal B.R) := (mem_chainLengths_ofReal hR).2 ⟨hB.pos, hB.lt.le⟩
  have hmap : P.map (Z B.r) = B.obs h := Fluctuations.chain_map_obs h0.le hε5 hG.ferroParam hb hch hrc
  obtain ⟨h1, h2⟩ := (((hS B.N B.ε B.g B.lam h0.le hε5 hG.ferroParam hG.criticalMass_lt (Fluctuations.hasBallMass_of_good ⟨h0.le, hε5⟩ hG (by linarith))).1
    B.r B.R h (hRs.trans hr1) hB.lt hG.le_side hw Ω P φ Z hch).2 x 40 (by norm_num)).1
  have hZ := hch.measurable_obs B.r hrc
  have hm : Measurable fun k : B.Fld => B.wr k x ^ 40 := (ObsSize.measurable_amplitudeFrom.const_add 1).pow_const 40
  rw [← hmap]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hZ.aemeasurable).2 h1, (integral_map hZ.aemeasurable hm.aestronglyMeasurable).trans_le (h2.trans ?_)⟩
  refine mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ?_ 40)
  exact add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg (div_nonneg hB.pos.le hR.le) _) (BlockWeights.amplitude_nonneg hR h x))

end Phi44Eps.Proofs
