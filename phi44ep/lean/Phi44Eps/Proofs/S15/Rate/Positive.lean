module

public import Phi44Eps.Statements.S15.VariationalStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.SpinEnergy.Calculus
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.S15.Rate.Mixture
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# The conditional variance is positive

Paper `paper/phi44eps.tex`, line 5911: "then `V > 0`, since the field has a density". The target is `conditionalVariancePositive`. For `0 < g < ∞` the law `E_{r,k}` has a positive density, so a linear function `X_v`, `v ≠ 0`, is not constant
almost surely, and its variance is positive for every `k`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace RateDependence

/-- Under a law with a positive density a linear function `X_v`, `v ≠ 0`, is not constant. -/
private theorem variance_pairing_pos {X : Type} [Fintype X] [DecidableEq X] {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {v : X → ℝ} (hv : v ≠ 0) :
    0 < Var[fieldPairing v; ferroLaw g b J h] := by
  have hP : IsProbabilityMeasure (ferroLaw g b J h) := isProbabilityMeasure_ferroLaw hg _ _ _
  refine (variance_nonneg _ _).lt_of_ne' fun h0 => hv ?_
  have hL := Variational.memLp_pairing hg b J h v
  have h1 := (evariance_eq_zero_iff hL.aestronglyMeasurable.aemeasurable).1 (by rw [← hL.ofReal_variance_eq, h0, ENNReal.ofReal_zero])
  have hac : (volume : Measure (X → ℝ)) ≪ ferroLaw g b J h := by
    rw [ferroLaw_eq_gibbsMeasure hg hg', gibbsMeasure]
    have hc : Continuous (Phi44Eps.spinEnergy g b J h) := (contDiff_spinEnergy g b J h (n := 0)).continuous
    refine withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun φ => ?_)
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h2 := Continuous.ae_eq_iff_eq volume (Variational.continuous_pairing v) continuous_const |>.1 (hac.ae_le h1)
  have h3 : fieldPairing v v = fieldPairing v 0 := (congrFun h2 v).trans (congrFun h2 0).symm
  simp only [fieldPairing, tsum_fintype, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h3
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg (v x)).1 h3
  exact funext fun x => mul_self_eq_zero.1 (h4 x (Finset.mem_univ x))

end RateDependence

open RateDependence

/-- **The conditional variance is positive** (`Phi44Eps.ConditionalVariancePositive.Stmt`; paper, line 5911). -/
theorem conditionalVariancePositive : Phi44Eps.ConditionalVariancePositive.Stmt := by
  intro ε hε g hg hg' lam n _ R h _ r hr v hv
  have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := n) (ε := ε) (lam := lam) hg r R h
  obtain ⟨h1, h2⟩ := integrable_condVar (lam := lam) hε.1.le hε.2 hg hr h (Variational.continuous_pairing v).measurable (Variational.memLp_pairing hg _ _ _ v)
  have hpos (k : TorusField n) : 0 < Var[fieldPairing v; torusCutLaw n ε g lam r k] := variance_pairing_pos hg hg' _ _ _ hv
  rw [h2, integral_pos_iff_support_of_nonneg (fun k => (hpos k).le) h1]
  have e : Function.support (fun k => Var[fieldPairing v; torusCutLaw n ε g lam r k]) = Set.univ := Set.eq_univ_of_forall fun k => (hpos k).ne'
  rw [e, measure_univ]
  exact one_pos

end Phi44Eps.Proofs
