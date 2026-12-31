module

public import Phi44Eps.Statements.S15.GoodStatements
public import Phi44Eps.Statements.S19.BlockStatements
public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.S15.Variational.Lower
import Phi44Eps.Proofs.S19.Upper.Chain

/-!
# The response of the zero wave on a torus

Paper `paper/phi44eps.tex`, proof of Proposition 19.1, lines 8588–8596. The bound for the covariance is the hypothesis of e.vol.lower with `S = (d_{R_g}/d_{R₀})² χ_{R_g} Q e^{χ_{R_g}(1+|λ|)}`. If `κS` is at most `1/(2d_{R₀})`, then
`Γ_κ[v₀] ≥ V²/(V+κS) ≥ V/2 ≥ 1/(4d_{R₀})` (e.upper.final).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ExponentUpper

/-- **The lower bound for the response** (e.upper.final, line 8592). -/
theorem response_lower (X : UpperChain) (hε : X.ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < X.g) (hg' : X.g < ⊤) (h0 : 0 < X.R₀) (hRg : 0 < X.Rg) (hK : 0 ≤ X.K) (hM : 1 ≤ X.M)
    (hB : ∀ j < X.M, (X.block j).IsContractive) {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∀ J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat,
      (∀ j < X.M, Continuous (fun p : (X.block j).Fld × (X.block j).Fld => J j p.1 p.2) ∧ ∀ h, (X.block j).IsTransport h (J j h)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField X.N) (H : ℝ → Ω → TorusField X.N), IsTorusChain X.N X.ε X.g X.lam ⊤ 0 φ H P →
        Integrable (fun ω => sqNorm (X.vec J (fun j => H (X.len j) ω) X.M)) P ∧ ∫ ω, sqNorm (X.vec J (fun j => H (X.len j) ω) X.M) ∂P ≤ Q)
    {Y Λ κ : ℝ} (hY : 0 ≤ Y) (hchi : ∑ x, twoPoint (torusCutLaw X.N X.ε X.g X.lam X.Rg 0) x ≤ Y) (hΛ : |X.lam| ≤ Λ) (hd : 0 < cutMass X.ε X.R₀)
    (hV : 1 / 2 ≤ cutMass X.ε X.R₀ * meanCondCov X.N X.ε X.g X.lam X.R₀ ⊤ 0 (fieldPairing (zeroWave X.N)) (fieldPairing (zeroWave X.N))) (hκ : 0 < κ)
    (hsmall : κ * (2 * cutMass X.ε X.Rg ^ 2 * (Y * Q * Real.exp (Y * (1 + Λ)))) ≤ cutMass X.ε X.R₀) :
    1 / (4 * cutMass X.ε X.R₀) ≤ torusSpinResponse X.ε X.g X.lam X.N κ (zeroWave X.N) := by
  set d := cutMass X.ε X.R₀ with hddef
  set V := meanCondCov X.N X.ε X.g X.lam X.R₀ ⊤ 0 (fieldPairing (zeroWave X.N)) (fieldPairing (zeroWave X.N)) with hVdef
  set E := Real.exp (Y * (1 + Λ)) with hEdef
  set S := cutMass X.ε X.Rg ^ 2 * (Y * Q * E) / d ^ 2 with hSdef
  have hE : 0 < E := Real.exp_pos _
  have hS : 0 ≤ S := by positivity
  have hV1 : 1 / (2 * d) ≤ V := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV1
  have hκS : κ * S ≤ V := by
    refine le_trans ?_ hV1
    rw [hSdef, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = κ * (2 * cutMass X.ε X.Rg ^ 2 * (Y * Q * E)) * d := by ring
      _ ≤ d * d := mul_le_mul_of_nonneg_right hsmall hd.le
      _ = _ := by ring
  have h1 := variationalFormulasLower X.ε hε X.g hg hg' X.lam X.N κ X.R₀ S (zeroWave X.N) hκ h0 hS hV0 fun F => by
    have hD : 0 ≤ dirichletEnergy 1 (torusLaw X.N X.ε X.g X.lam 0 0) F.1 := integral_nonneg fun φ => Finset.sum_nonneg fun x _ => sq_nonneg _
    have h2 := sq_meanCondCov_le_chain X hε hg hg' h0 hRg hK hM hB hQ F
    set chi := ∑ x, twoPoint (torusCutLaw X.N X.ε X.g X.lam X.Rg 0) x
    have hL : 0 ≤ 1 + |X.lam| := by positivity
    have h3 : Real.exp (chi * (1 + |X.lam|)) ≤ E := Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hchi hL).trans (mul_le_mul_of_nonneg_left (by linarith) hY))
    have h4 : chi * Q * (Real.exp (chi * (1 + |X.lam|)) * dirichletEnergy 1 (torusLaw X.N X.ε X.g X.lam 0 0) F.1) ≤ Y * Q * (E * dirichletEnergy 1 (torusLaw X.N X.ε X.g X.lam 0 0) F.1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hchi hQ0) (mul_le_mul_of_nonneg_right h3 hD) (mul_nonneg (Real.exp_pos _).le hD) (mul_nonneg hY hQ0)
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
    rw [mul_pow, ← le_div_iff₀' (by positivity)] at h5
    refine h5.trans_eq ?_
    rw [hSdef]
    ring
  refine le_trans ?_ h1
  have h6 : V / 2 ≤ V ^ 2 / (V + κ * S) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hV1 zero_le_two).trans h6)
  rw [div_div]
  ring

end Phi44Eps.Proofs.ExponentUpper
