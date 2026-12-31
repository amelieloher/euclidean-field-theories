module

public import Phi44.Proofs.S12.Testing.Pairing
public import Phi44.Proofs.S7.Ref.Form
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Source.SectorPair
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.Testing.Calculus

/-! Norms of the forward test and the change in its spin pairing,
paper lines 4605 and 4619. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Source

open TwoGrad S12Testing

private theorem extended_memLp (Ch : ObservationChain) {e d : ℕ} (h : e = d)
    (u : TorusField (Ch.extSide d) → ℂ) :
    MemLp (fun φ => u (castField (congrArg Ch.extSide h) φ)) 2 (Ch.extLaw e) ↔
      MemLp u 2 (Ch.extLaw d) := by
  subst e
  rfl

private theorem extended_sqNorm (Ch : ObservationChain) {e d : ℕ} (h : e = d)
    (u : TorusField (Ch.extSide d) → ℂ) :
    sqNorm (Ch.extLaw e) (fun φ => u (castField (congrArg Ch.extSide h) φ)) = sqNorm (Ch.extLaw d) u := by
  subst e
  rfl

/-- The forward lift is a contraction from the observation law to
the spin law. -/
public theorem forward_level_norm (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
    let ν : Measure (TorusField (Ch.side j)) := Ch.extLaw (j + 1)
    ∀ (U : TorusField (Ch.side j) → ℂ), MemLp U 2 ν →
      let F := forwardFromLevel Ch j hj U
      MemLp F 2 μ ∧ Real.sqrt (sqNorm μ F).toReal ≤ Real.sqrt (sqNorm ν U).toReal := by
  intro Ch μ ν U hU F
  let e := show 0 + (j + 1) ≤ Ch.M + 1 by change 0 + (j + 1) ≤ M + 1; omega
  let a := Nat.zero_add (j + 1)
  let U' (φ : TorusField (Ch.extSide (0 + (j + 1)))) := U (castField (congrArg Ch.extSide a) φ)
  have hU' : MemLp U' 2 (Ch.extLaw (0 + (j + 1))) := (extended_memLp Ch a U).mpr hU
  obtain ⟨hF, h⟩ := condExpDown_memLp hD hCons b Q M mass g hg 0 (j + 1) e U' hU'
  have h' : sqNorm μ F ≤ sqNorm ν U := h.trans_eq (extended_sqNorm Ch a U)
  exact ⟨hF, Real.sqrt_le_sqrt (ENNReal.toReal_mono (scalar_sqNorm_ne_top hU) h')⟩

/-- The difference of a test and its translate has at most twice
the original norm when the law is translation invariant. -/
public theorem translated_difference_norm {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {F : TorusField N → ℂ} (hF : MemLp F 2 μ) (a : TorusSite N)
    (hT : MeasurePreserving (torusShiftField a) μ μ) :
    Real.sqrt (sqNorm μ (F - F ∘ torusShiftField a)).toReal ≤ 2 * Real.sqrt (sqNorm μ F).toReal := by
  have hFT := hF.comp_measurePreserving hT
  have hEq : ‖hFT.toLp (F ∘ torusShiftField a)‖ = ‖hF.toLp F‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hT]
  rw [scalar_norm_eq (hF.sub hFT), scalar_norm_eq hF, MemLp.toLp_sub hF hFT]
  exact (norm_sub_le ..).trans_eq (by rw [hEq, two_mul])

/-- An axial shift with phase difference at least one bounds the
sector pairing by the pairing with the translated difference. -/
public theorem sector_pairing_le_difference {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {W F : TorusField N → ℂ} (hW : MemLp W 2 μ) (hF : MemLp F 2 μ)
    (p a : TorusSite N) (hSector : InSector μ p W)
    (hT : MeasurePreserving (torusShiftField a) μ μ) (ha : 1 ≤ ‖1 - formWave p a‖) :
    ‖l2Inner μ F W‖ ≤ ‖l2Inner μ W (F - F ∘ torusShiftField a)‖ := by
  rw [scalar_symm F W, Complex.norm_conj, sector_pairing_translation hW hF p a hSector hT, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) ha

end Phi44.Proofs.Source
