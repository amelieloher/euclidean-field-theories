module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.Resolvent.Contraction
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Covariance

/-!
# Moments of the slow and the fast part

Paper `paper/phi44eps.tex`, line 6195 (e.obs.moments). The resolvent is a contraction of every `L^m`, and `Y_b` is the difference of `X_b - E[X_b]` and `U_b`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open ObsForm

/-- **Moments of the slow and the fast part** (`Phi44Eps.SlowPartMoments.Stmt`, line 6195). -/
theorem slowPartMoments : Phi44Eps.SlowPartMoments.Stmt := by
  intro M hM R h hb κ hκ b m hm hm'
  have hP := isProbabilityMeasure_etaLaw hM R h
  obtain ⟨U, hU, e⟩ := exists_etaLaw_eq_gibbsMeasure hM hb
  have hcon : ∀ f : Lp ℝ 2 (M.etaLaw R h), eLpNorm (diffusionResolvent (M.energyRoot R) (M.etaLaw R h) κ f) m (M.etaLaw R h) ≤ eLpNorm f m (M.etaLaw R h) := by
    have hP' := hP
    rw [e] at hP' ⊢
    exact fun f => ((semigroupContraction _ (M.energyRoot R) U (isUnit_det_energyRoot hM hb) hU hP' f).1 m hm).2 κ hκ
  have hs : eLpNorm (M.slow R h κ b) m (M.etaLaw R h) ≤ eLpNorm (M.centred R h b) m (M.etaLaw R h) :=
    (hcon (obsClass M R h b)).trans_eq (eLpNorm_congr_ae (obsClass_coe hM hb b))
  have hX : MemLp (M.centred R h b) m (M.etaLaw R h) := ((obsCovariance M hM R h hb).1 b m hm').sub (memLp_const _)
  refine ⟨hs, ?_, hX.eLpNorm_lt_top⟩
  calc eLpNorm (M.fast R h κ b) m (M.etaLaw R h) ≤ eLpNorm (M.centred R h b) m (M.etaLaw R h) + eLpNorm (M.slow R h κ b) m (M.etaLaw R h) := eLpNorm_sub_le hm
    _ ≤ eLpNorm (M.centred R h b) m (M.etaLaw R h) + eLpNorm (M.centred R h b) m (M.etaLaw R h) := by gcongr
    _ = 2 * eLpNorm (M.centred R h b) m (M.etaLaw R h) := (two_mul _).symm

end Phi44Eps.Proofs
