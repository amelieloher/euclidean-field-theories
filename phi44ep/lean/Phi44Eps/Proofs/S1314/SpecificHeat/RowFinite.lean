module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.SpecificHeat.Converge
public import Phi44Eps.Proofs.S1314.SpecificHeat.MassRow
import Phi44Eps.Proofs.S5.FreeInequalities.Passage

/-!
# The row of the energy for `g < ∞`

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (line 5381): for `g < ∞` the function `f_R` is `½ ∑ₓ E_{R,h}[φ(x)²]`, up to a constant, so that its derivative is that of `-∂_λ log Z_R`. The row `J_R(h)` is `∂T_R(h)[w_R]` (`latticeRow_finite`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {k : Field}

theorem fieldPairing_single (x : Site) (φ : Field) : fieldPairing (Pi.single x 1) φ = φ x := by
  rw [fieldPairing, tsum_eq_single x fun y hy => by rw [Pi.single_eq_of_ne hy, zero_mul], Pi.single_eq_same, one_mul]

/-- A series over families of one site. -/
theorem tsum_fin_one (f : (Fin 1 → Site) → ℝ) : ∑' x, f x = ∑' v : Site, f ![v] := by
  rw [← (Equiv.funUnique (Fin 1) Site).symm.tsum_eq f]
  exact tsum_congr fun v => congrArg f (funext fun i => by fin_cases i; rfl)

theorem massRow_eq : massRow ε g lam R k = ∑' v, halfKernel R v * massJet ε g lam R 1 k ![Pi.single v 1] := by
  rw [massRow, jetSeries, tsum_fin_one]
  refine tsum_congr fun v => ?_
  rw [jetTerm, Fin.prod_univ_one]
  congr 1

/-- The covariance of a spin and a pair, as a derivative of the mean of the pair. -/
theorem pairMeanDeriv_one (hexp : HasExpMoments (cutLaw ε g lam R k)) (v y z : Site) : pairMeanDeriv ε g lam R y z 1 k ![Pi.single v 1] = cov[fun φ => φ v, fun φ => φ y * φ z; cutLaw ε g lam R k] := by
  have := hexp.1
  have h1 : MemLp (fun φ : Field => φ v) 2 (cutLaw ε g lam R k) := by simpa using FreeInequalities.memLp_prod hexp univ ![v]
  have h2 : MemLp (fun φ : Field => φ y * φ z) 2 (cutLaw ε g lam R k) := by simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using FreeInequalities.memLp_prod hexp univ ![y, z]
  have e : (fun φ => fieldPairing (Pi.single v 1) φ) = fun φ : Field => φ v := funext fun φ => fieldPairing_single v φ
  rw [pairMeanDeriv_eq_jointCumulant, jointCumulant_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e]
  rw [covariance_eq_sub h1 h2]
  simp only [Pi.mul_apply, mul_comm]

theorem latticeRow_finite (hg : g < ⊤) (hexp : HasExpMoments (cutLaw ε g lam R k))
    (h : ∀ q : Fin 1 → Field, (∀ i, (q i).support.Finite) → massJet ε g lam R 1 k q = (1 / 2) * ∑' x : Site, pairMeanDeriv ε g lam R x x 1 k q) : latticeRow ε g lam R k = massRow ε g lam R k := by
  have hK (f : Site → ℝ) : ∑' w, PressureSecond.slopeKernel ε g w * f w = f 0 := by
    rw [tsum_eq_single 0 fun w hw => by simp [PressureSecond.slopeKernel, hg.ne, hw]]
    simp [PressureSecond.slopeKernel, hg.ne]
  rw [massRow_eq, latticeRow, energyCoef, ite_eq_right hg.ne, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [hK, h _ fun i => by fin_cases i; exact (Set.finite_singleton v).subset Pi.support_single_subset]
  simp only [rowL, add_zero, pairMeanDeriv_one hexp]
  ring

end Phi44Eps.Proofs.SpecificHeat
