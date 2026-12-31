module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.ProfileAverage
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.TwoGrad.BlockGram
import Phi44.Proofs.S1314.TwoGrad.MeanComposition

/-!
# Averaging the tapered profile on the spin torus

Specialize the averaged product estimate to the actual block
matrices at levels (i) and (j). The normalized Gram defect is
the one from the smoothing of the spin observation.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

/-- Step 6 in the native site coordinates. The estimate
retains a single field cast when conditioning on level (i). -/
public theorem spin_profile_average_sq_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (hb : Odd b)
    (i d : ℕ) (hj : i + 1 + d ≤ M) :
    let C := depthChain b Q M mass g
    let j := i + 1 + d
    let hi := show i ≤ M by omega
    let he := show 0 + (i + 1) ≤ C.M + 1 by change 0 + (i + 1) ≤ M + 1; omega
    let h := show i + 1 + (d + 1) ≤ C.M + 1 by change i + 1 + (d + 1) ≤ M + 1; omega
    let μ := C.extLaw 0
    let ν := C.extLaw (0 + (i + 1))
    1 < C.side i →
    ∀ (θ : TorusField (C.side 0) → TorusSite (C.side j) → ℂ)
      (v : TorusField (C.extSide (0 + (i + 1))) → TorusSite (C.side j) → ℂ)
      (N : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
      (m : ℂ) (p : TorusSite (C.side j) → TorusSite (C.side 0) → ℝ),
      (∀ y, MemLp (fun φ => θ φ y) 2 μ) → (∀ y, MemLp (fun φ => v φ y) 2 ν) →
      (∀ x, MemLp (fun φ => N φ x - m) 2 μ) →
      (∀ y z, y ≠ z → ∀ x, p y x = 0 ∨ p z x = 0) →
      ∀ a W D R ℓ : ℝ, 0 ≤ a → 0 ≤ W → 0 ≤ D → 0 ≤ R → 0 ≤ ℓ →
      (∀ y x, |p y x| ≤ ℓ) →
      (∀ φ y, ‖θ φ y‖ ≤ a) →
      (∀ y, ∀ᵐ ψ ∂ν, C.condVarUp 0 (i + 1) he (fun φ => θ φ y) ψ ≤ ENNReal.ofReal W) →
      (∀ x, (sqNorm ν (C.condExpUp 0 (i+1) he (fun φ => N φ x - m))).toReal ≤ D) →
      (∀ x, (sqNorm μ (fun φ => N φ x - m)).toReal ≤ R) →
      let V (φ : TorusField (C.side 0)) (x : TorusSite (C.side 0)) := ∑ y, (p y x : ℂ) * θ φ y
      let V₀ (φ : TorusField (C.side 0)) (x : TorusSite (C.side 0)) :=
        ∑ y, (C.spinBlockSum j hj y x : ℂ) * θ φ y
      let T (φ : TorusField (C.extSide (0+(i+1)))) (x : TorusSite (C.side i)) :=
        ∑ y, (C.blockSum (i+1) (d+1) h y x : ℂ) * v φ y
      let P := C.condExpUpField 0 (i+1) he (fun φ y => ∑ x, (C.spinBlockSum i hi y x : ℂ) * (N φ x * V φ x))
      (sqNormField ν (fun φ y => P φ y - m * T φ y)).toReal ≤
        8 * ‖m‖ ^ 2 * ((1 / (2 * (b : ℝ)^i)) ^ 2 * (sqNormField μ θ).toReal +
            (sqNormField ν (C.condExpUpField 0 (i+1) he θ - v)).toReal) +
        4 * ‖m‖ ^ 2 * (sqNormField μ (V - V₀)).toReal +
        2 * ((Fintype.card (TorusSite (C.side 0)) : ℝ) * ℓ ^ 2 * (2 * a ^ 2 * D + 2 * W * R)) := by
  intro C j hi he h μ ν hNi θ v N m p hθ hv hN hp a W D R ℓ ha hW hD' hR hℓ hp' hθ' hVar hAvg hSq V V₀ T P
  have hμ : IsProbabilityMeasure μ := (hD b Q M mass g hg).1.isProbabilityMeasure
  let A := C.spinBlockSum i hi
  let B : Matrix (TorusSite (C.side j)) (TorusSite (C.side i)) ℝ := C.blockSum (i+1) (d+1) h
  have hA := spinBlockSum_gram_le C hb i hi hNi
  have hB := (blockSum_gram_eq C hb i (d+1) h).le
  have hδ := spinBlockSum_gram_norm_le C hb i hi hNi
  have hh := tapered_profile_average_sq_le hD hCons b Q M mass g hg 0 (i+1) he A B hA hB
    (1 / (2 * (b : ℝ)^i)) hδ θ v N m p hθ hv hN hp a W D R ℓ ha hW hD' hR hℓ hp' hθ' hVar hAvg hSq
  have heq : B * A = C.spinBlockSum j hj := (spinBlockSum_factor C i d hj).symm
  have hV : (fun φ x => ∑ y, ((B * A) y x : ℂ) * θ φ y) = V₀ := by
    funext φ x
    simp only [heq,V₀]
  have hh' : (sqNormField ν (fun φ y => P φ y - m * T φ y)).toReal ≤
      8 * ‖m‖ ^ 2 * ((1 / (2 * (b : ℝ)^i)) ^ 2 * (sqNormField μ θ).toReal +
        (sqNormField ν (C.condExpUpField 0 (i+1) he θ - v)).toReal) +
      4 * ‖m‖ ^ 2 * (sqNormField μ (V - (fun φ x => ∑ y, ((B * A) y x : ℂ) * θ φ y))).toReal +
      2 * ((Fintype.card (TorusSite (C.side 0)) : ℝ) * ℓ ^ 2 * (2 * a ^ 2 * D + 2 * W * R)) := hh
  rwa [hV] at hh'

end Phi44.Proofs.TwoGrad
