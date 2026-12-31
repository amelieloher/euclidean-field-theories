module

public import Phi44.Proofs.S1314.TwoGrad.ProfileInsertion
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.SpinProfileAverage
import Phi44.Proofs.S1314.TwoGrad.NativeAveragedTest
import Phi44.Proofs.S1314.TwoGrad.TaperConstruction

/-!
# Averaging the shorter corrector against the native clipped test

Equation (5233) supplies the round-trip term in (5229).
The uniform conditional variance and the centered corrector
estimate supply its remaining random term.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- Step 6 with the Gaussian round trip already estimated.
The two inputs (W,D) bound the variance of a lifted amplitude
and the squared conditional mean of a centered column. -/
public theorem tapered_clipped_average_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (hb : Odd b) (hb₂ : 2 ≤ b) (i d : ℕ) (hj : i+1+d ≤ M) :
    let C := depthChain b Q M mass g
    let j := i+1+d
    let hi := show i ≤ M by omega
    let he := show 0+(i+1) ≤ C.M+1 by change 0+(i+1) ≤ M+1; omega
    let hs := show 0+(j+1) ≤ C.M+1 by change 0+(i+1+d+1) ≤ M+1; omega
    let ht := show i+1+(d+1) ≤ C.M+1 by change i+1+(d+1) ≤ M+1; omega
    let μ := C.extLaw 0
    let ν := C.extLaw (0+(i+1))
    let s := (b : ℝ)^j
    1 < C.side i →
    ∀ (H : TorusField (C.side i) → ℝ), C.extLaw (i+1) = gibbsLaw H →
      Continuous H → HasGibbsDensity H →
    ∀ (v : TorusField (C.side j) → TorusSite (C.side j) → ℂ)
      (G : TorusSite (C.side j) → TorusField (C.side j) → TorusSite (C.side j) → ℂ),
      (∀ y, IsWeakGrad (C.extLaw (j+1)) (fun φ => v φ y) (G y)) →
      let Θ (φ : TorusField (C.side 0)) (y : TorusSite (C.side j)) :=
        C.condExpDown 0 (j+1) hs (fun ψ => v (castField (C.extSide_spins j) ψ) y) φ
      (∀ y, MemLp (fun φ => Θ φ y) 2 μ) →
      ∀ (N : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ) (m : ℝ) (w : ℝ)
        (B : TaperData (C.side 0) (TorusSite (C.side j)) s w),
        (∀ x, MemLp (fun φ => N φ x - (m : ℂ)) 2 μ) →
      ∀ a W D : ℝ, 0 ≤ a → 0 ≤ W → 0 ≤ D →
      (∀ φ y, ‖Θ φ y‖ ≤ a) →
      (∀ y, ∀ᵐ ψ ∂ν, C.condVarUp 0 (i+1) he (fun φ => Θ φ y) ψ ≤ ENNReal.ofReal W) →
      (∀ x, (sqNorm ν (C.condExpUp 0 (i+1) he (fun φ => N φ x - (m : ℂ)))).toReal ≤ D) →
      (∀ x, (sqNorm μ (fun φ => N φ x - (m : ℂ))).toReal ≤ 1) →
      let V (φ : TorusField (C.side 0)) (x : TorusSite (C.side 0)) :=
        ∑ y, (B.profile y x : ℂ) * Θ φ y
      let V₀ (φ : TorusField (C.side 0)) (x : TorusSite (C.side 0)) :=
        ∑ y, (C.spinBlockSum j hj y x : ℂ) * Θ φ y
      let T (φ : TorusField (C.extSide (0+(i+1)))) (x : TorusSite (C.side i)) :=
        ∑ y, (C.blockSum (i+1) (d+1) ht y x : ℂ) *
          C.condExpDown (i+1) (d+1) ht (fun ψ => v ψ y) (castField (C.extSide_spins i) φ)
      let P := C.condExpUpField 0 (i+1) he (fun φ y => ∑ x, (C.spinBlockSum i hi y x : ℂ) * (N φ x * V φ x))
      (sqNormField ν (fun φ y => P φ y - (m : ℂ) * T φ y)).toReal ≤
        8 * m ^ 2 * ((1 / (2 * (b : ℝ)^i)) ^ 2 * (sqNormField μ Θ).toReal +
            (Real.pi ^ 2 / 4) * (((b : ℝ)^i) / (b : ℝ)^j)^2 *
              ∑ y, (sqNormField (C.extLaw (j+1)) (G y)).toReal) +
        4 * m ^ 2 * (sqNormField μ (V - V₀)).toReal +
        2 * ((Fintype.card (TorusSite (C.side 0)) : ℝ) * (s ^ 2)⁻¹ ^ 2 * (2 * a ^ 2 * D + 2 * W)) := by
  intro C j hi he hs ht μ ν s hNi H hH hCts hDen v G hv Θ hΘ N m w B hN a W D ha hW hD' hA hVar hAvg hSq
    V V₀ T P
  let v' (φ : TorusField (C.extSide (0+(i+1)))) (y : TorusSite (C.side j)) :=
    C.condExpDown (i+1) (d+1) ht (fun ψ => v ψ y) (castField (C.extSide_spins i) φ)
  have hTest := native_averaged_test_sq_le hD hCons hLift b Q M mass g hg hb hb₂ i d hj H hH hCts hDen v G hv
  have hp (y x) : |B.profile y x| ≤ (s ^ 2)⁻¹ :=
    (abs_of_nonneg (B.profile_range y x).1).trans_le (B.profile_range y x).2
  have h := spin_profile_average_sq_le hD hCons b Q M mass g hg hb i d hj hNi Θ v' N (m : ℂ)
    B.profile hΘ hTest.1 hN B.profile_disjoint a W D 1 ((s ^ 2)⁻¹) ha hW hD' zero_le_one
    (inv_nonneg.mpr (sq_nonneg _)) hp hA hVar hAvg hSq
  have hComp : ‖(m : ℂ)‖ ^ 2 = m ^ 2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine h.trans ?_
  simp only [hComp,mul_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hTest.2) (by positivity)) le_rfl) le_rfl

end Phi44.Proofs.TwoGrad
