module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.S7b.Gibbs
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Grad.Tilt
import Phi44.Proofs.Closed.ProofsTransferMatrixOneSitePotential

/-! Classical one-step gradients and the spin link of (e.chain), paper lines 3859–3864. -/

open MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.EChain

/-- The potential displayed at line 3861 is a linear tilt by the matrix `64 I`. -/
public theorem spinPotential_eq_tilt {L : ℕ} [NeZero L] (mass g : ℝ) (s : TorusField L) :
    spinPotential L mass g s =
      tiltedPotential (spinPotential L mass g 0) ((64 : ℝ) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) s := by
  classical
  funext z
  simp only [spinPotential, tiltedPotential, Pi.zero_apply, mul_zero, sub_zero, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, mul_ite, ite_mul, mul_one, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The diagonal spin transfer at line 3861 has a uniform entrywise bound. -/
public theorem spinLink_bound (hReg : SpinPotential.Regular.Stmt) {L : ℕ} [NeZero L]
    {mass g : ℝ} (hg : 0 < g) (hm : 0 < 64 + mass)
    {J : TorusField L → TorusField L → Matrix (TorusSite L) (TorusSite L) ℝ}
    (hJ : IsSpinLink L mass g J) (s z : TorusField L) (x y : TorusSite L) :
    |J s z x y| ≤ 64 / (64 + mass) := by
  obtain ⟨hr, hh⟩ := hReg L mass g hg s
  let V (u : TorusSite L) (v : ℝ) := (32 + mass / 2) * v ^ 2 + g / 4 * v ^ 4 - 64 * v * s u
  obtain ⟨hd, ho⟩ := (Phi44.Proofs.transferMatrixOneSitePotential (TorusSite L) V (64 + mass) 64
    hm (by norm_num) hr hh).2 (J s) (hJ s)
  by_cases h : x = y
  · subst y
    simpa only [abs_of_nonneg (hd z x).1] using (hd z x).2
  · rw [ho z x y h, abs_zero]
    positivity

/-- The real spin-step identity is the tilted-density differentiation formula
with the Helffer–Sjöstrand inverse for its covariance. -/
public theorem spinGradientReal (hHS : HelfferSjostrand.Covariance.Stmt)
    (hReg : SpinPotential.Regular.Stmt) {L : ℕ} [NeZero L]
    {mass g : ℝ} (hg : 0 < g) (hm : 0 < 64 + mass)
    {J : TorusField L → TorusField L → Matrix (TorusSite L) (TorusSite L) ℝ}
    (hJ : IsSpinLink L mass g J) {F : TorusField L → ℝ} (hF : HasExpGradient F) :
    (∀ s, Integrable F (spinConditionalLaw L mass g s)) ∧
    ContDiff ℝ 1 (fun s => ∫ z, F z ∂spinConditionalLaw L mass g s) ∧
    ∀ s y,
      Integrable (fun z => ∑ x, J s z x y * sitePartial x F z) (spinConditionalLaw L mass g s) ∧
      sitePartial y (fun t => ∫ z, F z ∂spinConditionalLaw L mass g t) s =
        ∫ z, ∑ x, J s z x y * sitePartial x F z ∂spinConditionalLaw L mass g s := by
  obtain ⟨hr, hh⟩ := hReg L mass g hg 0
  have htilt := Phi44.Proofs.gibbsLawTiltGradient_of
    Phi44.Proofs.jointCumulantHasDerivWithinAtFamily hHS
    Phi44.Proofs.hsInverseOfClassical Phi44.Proofs.gibbsLawExpMoments
  have hJ' (s : TorusField L) : IsTransferMatrix
      (tiltedPotential (spinPotential L mass g 0)
        ((64 : ℝ) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) s)
      ((64 : ℝ) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) (J s) := by
    rw [← spinPotential_eq_tilt]
    exact hJ s
  obtain ⟨_, hi, hs, hp⟩ := htilt (TorusSite L) (TorusSite L) (spinPotential L mass g 0)
    ((64 : ℝ) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) (64 + mass) hm hr hh J hJ' F hF
  simpa only [← spinPotential_eq_tilt, spinConditionalLaw] using And.intro hi (And.intro hs hp)

end Phi44.Proofs.EChain
