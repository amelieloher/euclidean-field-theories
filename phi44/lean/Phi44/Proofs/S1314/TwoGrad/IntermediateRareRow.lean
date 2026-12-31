module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.SpinSqTower
import Phi44.Proofs.S1314.TwoGrad.WeightedConditioning
import Phi44.Proofs.S1314.TwoGrad.ConditionalSquared
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-!
# The rare-event estimate for the intermediate gradient

The weighted square from (T2) at level (i) is averaged once
more to reach the final testing level in line 5264.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem cast_ae_level' (C : ObservationChain) {e n : ℕ} (h : e = n)
    (P : TorusField (C.extSide e) → Prop) (hP : ∀ᵐ x ∂C.extLaw e, P x) :
    ∀ᵐ x ∂C.extLaw n, P (castField (congrArg C.extSide h.symm) x) := by
  subst n
  exact hP

/-- After weighting the intermediate weak gradient, (5184)
holds for its row at the final level. The multiplier includes
the squared normalization of the gradient at level (i). -/
public theorem intermediate_row_rare_bound (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (i d : ℕ) (hj : i + 1 + d ≤ M) :
    let C := depthChain b Q M mass g
    let j := i + 1 + d
    let hiq : i + 1 + (d + 1) ≤ C.M + 1 := by change i + 1 + (d + 1) ≤ M + 1; omega
    let hi' : 0 + (i + 1) ≤ C.M + 1 := by change 0 + (i + 1) ≤ M + 1; omega
    ∀ (u : TorusField (C.side i) → TorusSite (C.side i) → ℂ) (B w : TorusSite (C.side i) → ℝ)
      (F : TorusField (C.side 0) → ℝ≥0∞), AEMeasurable F (C.extLaw 0) →
      (∀ x, MemLp (fun φ => u φ x) 2 (C.extLaw (i + 1))) →
      ∀ m : ℝ, 0 < m → (∑ x, B x ^ 2 ≤ 1) → (∀ x, B x ≠ 0 → m ≤ w x) →
      ∀ A : ℝ≥0∞,
        (∀ ψ, ∑ x, ‖(w x : ℂ) * u ψ x‖ₑ ^ 2 ≤ A *
          C.condSqUp 0 (i + 1) hi' F (castField (C.extSide_spins i).symm ψ)) →
      ∀ᵐ φ ∂C.extLaw (j + 1),
        ‖C.condExpUp (i + 1) (d + 1) hiq (fun ψ => ∑ x, (B x : ℂ) * u ψ x) φ‖ₑ ^ 2 ≤
          ENNReal.ofReal (m⁻¹ ^ 2) * A * ∫⁻ ψ, F ψ ∂C.spinsLawGiven j hj φ := by
  intro C j hiq hi' u B w F hF hu m hm hB hw A h
  let G (ψ : TorusField (C.side i)) := C.condSqUp 0 (i + 1) hi' F (castField (C.extSide_spins i).symm ψ)
  have hG : AEMeasurable G (C.extLaw (i + 1)) :=
    cast_observation_aemeasurable C (Nat.zero_add (i + 1)) _
      (lintegral_condSqUp hCons b Q M mass g hg 0 (i + 1) hi' F hF).1
  let hr : 0 + (j + 1) ≤ M + 1 := by dsimp only [j]; omega
  let P (φ : TorusField (C.extSide (0 + (j + 1)))) : Prop :=
    C.condSqUp 0 (j + 1) hr F φ = ∫⁻ ψ, F ψ ∂C.stepLawUp 0 (j + 1) hr φ
  have hPost : ∀ᵐ φ ∂C.extLaw (0 + (j + 1)), P φ :=
    condSqUp_eq_posterior_ae hD hCons b Q M mass g hg 0 (j + 1) hr F hF
  have hPost' := cast_ae_level' C (Nat.zero_add (j + 1)) P hPost
  have hRow := backward_weighted_row_le hD hCons b Q M mass g hg (i + 1) (d + 1) hiq u B w hu hm hB hw
  have hFact := condSqUp_const_mul_ae hD hCons b Q M mass g hg (i + 1) (d + 1) hiq G hG A
  filter_upwards [hRow,hFact,hPost'] with φ hRow hFact hPost'
  have hu₀ : ‖C.condExpUp (i + 1) (d + 1) hiq (fun ψ => ∑ x, (B x : ℂ) * u ψ x) φ‖ₑ ^ 2 ≤
      ENNReal.ofReal (m⁻¹ ^ 2) * C.condSqUp (i + 1) (d + 1) hiq
        (fun ψ => ∑ x, ‖(w x : ℂ) * u ψ x‖ₑ ^ 2) φ := hRow
  have ht := condSqUp_mono C (i + 1) (d + 1) hiq h φ
  have hf : C.condSqUp (i + 1) (d + 1) hiq (fun ψ => A * G ψ) φ =
      A * C.condSqUp (i + 1) (d + 1) hiq G φ := hFact
  have hsplit : C.condSqUp (i + 1) (d + 1) hiq G φ =
      C.condSqUp 0 (j + 1) hr F (castField (C.extSide_spins j).symm φ) :=
    spin_condSqUp_split C i d hj F φ
  have he : C.condSqUp 0 (j + 1) hr F (castField (C.extSide_spins j).symm φ) =
      ∫⁻ ψ, F ψ ∂C.spinsLawGiven j hj φ := hPost'
  exact hu₀.trans ((mul_le_mul' le_rfl ht).trans_eq
    (by rw [hf, hsplit, he, mul_assoc]))

end Phi44.Proofs.TwoGrad
