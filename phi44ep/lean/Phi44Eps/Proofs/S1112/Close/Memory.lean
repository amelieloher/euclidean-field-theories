module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.Close.Displace
import Phi44Eps.Proofs.S1112.Close.SpreadBound

/-!
# Loss of memory (Lemma 12.3)

Paper `paper/phi44eps.tex`, lines 4417–4441. The bound of the translations of `𝒩_{s,r}` (`SpreadData.translate_le`) and the total mass `(r/s)^{αy_*}` give the lemma with `C = 128`. The lower bound `αy_* ≥ 3/2` (line 4433)
comes from `y_* ≥ 1`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

open ClosePoints in
/-- **Lemma 12.3** (`l.ampl.memory`, paper lines 4417–4441). -/
theorem spreadLossOfMemory_of (_h1 : Phi44Eps.ShiftedCovariance.partClose.Stmt) (h2 : Phi44Eps.SpreadLawTransform.Stmt) (h3 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt)
    (_h4 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (_h5 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt) (h6 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt)
    (h7 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) : Phi44Eps.SpreadLossOfMemory.Stmt := by
  obtain ⟨ε₂, hε₂, H2⟩ := h2
  obtain ⟨ε₃, hε₃, H3⟩ := h3
  obtain ⟨ε₆, hε₆, H6⟩ := h6
  obtain ⟨C, ε₇, hε₇, H7⟩ := h7
  refine ⟨128, min (min ε₂ ε₃) (min (min ε₆ ε₇) (min (1 / 5) (1 / (5 * (|C| + 1))))), by positivity, fun ε h0 hlt s r hs hsr μ hμ => ?_⟩
  obtain ⟨⟨e2, e3⟩, ⟨e6, e7⟩, e5, eC⟩ : (ε < ε₂ ∧ ε < ε₃) ∧ (ε < ε₆ ∧ ε < ε₇) ∧ ε < 1 / 5 ∧ ε < 1 / (5 * (|C| + 1)) := by simpa only [lt_min_iff] using hlt
  obtain ⟨y1, y2, -, -, -, Hr⟩ := H7 ε h0 e7
  have hy : fixedMass ε ≤ 6 / 5 := by
    have h := (lt_div_iff₀ (by positivity)).1 eC
    have h' : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) h0.le
    nlinarith
  have ha : 3 / 2 ≤ alphaExp ε ∧ alphaExp ε < 2 := by unfold alphaExp; constructor <;> linarith
  have H : SpreadData ε :=
    { mass_pos := fun r hr => div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos (by linarith [ha.2]))
      alpha_nonneg := by linarith [ha.1]
      y_nonneg := by linarith
      lower := by nlinarith [ha.1]
      upper := by nlinarith [ha.1, ha.2]
      cov := fun r hr => (Hr r hr).1
      even := fun r hr => (H6 ε h0 e6 r hr).1
      law := H2 ε h0 e2
      cont := fun q t ht => ((H3 ε h0 e3 t ht).1 q).continuousAt }
  have := H.finite_spread hs hsr
  have hrs : 0 < r / s := div_pos (hs.trans hsr) hs
  have hT : 0 ≤ 16 * (r / s) ^ (alphaExp ε * fixedMass ε - 1) := mul_nonneg (by norm_num) (Real.rpow_nonneg hrs.le _)
  have h := displaceAll_le (spreadLaw ε s r) hT hs (fun b f hf hf1 => H.translate_le hs hsr b hf hf1) μ hμ
  have e : 8 * (16 * (r / s) ^ (alphaExp ε * fixedMass ε - 1) * (spreadLaw ε s r).real univ ^ 3) = 128 * (r / s) ^ (4 * alphaExp ε * fixedMass ε - 1) := by
    rw [H.spread_univ hs hsr, ← Real.rpow_mul_natCast hrs.le, show 4 * alphaExp ε * fixedMass ε - 1 = (alphaExp ε * fixedMass ε - 1) + alphaExp ε * fixedMass ε * (3 : ℕ) by push_cast; ring,
      Real.rpow_add hrs]
    ring
  rwa [e] at h

end Phi44Eps.Proofs
