module

public import SigmaModel.Proofs.Cost.Adjoint.Graph
public import SigmaModel.Proofs.Cost.Adjoint.Representatives
public import SigmaModel.Proofs.Cost.Adjoint.FibreNorm
public import SigmaModel.Statements.Cost.Lifted

/-! Measurable admissible slow tests for CostCopiedAdjoint (L4790–L4796, L4940). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostAdjoint

open FormCalc Bg

variable {R n : ℕ} [NeZero R] {β r : ℝ} (Q : Finset (Site R R))
local notation "Ω" => Config (Site R R) n
local notation "ν" => torusLaw β R R n
local notation "Field" d => Ω → Idx (Site R R) n d → ℝ

private theorem memLp_of_square_le_one {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F}
    (h : eLpNorm f 2 μ ^ (2 : ℕ) ≤ 1) : MemLp f 2 μ := by
  apply memLp_iff.mpr
  apply lt_top_iff_ne_top.mpr
  intro he
  rw [he] at h
  norm_num at h

/-- The resolvent of a unit L² test has measurable representatives with both test
energies at most one. The full arrays are zero outside the box labels. -/
theorem exists_slow_test (hn : 0 < n) (Φ : Field 1) (hΦ : Measurable Φ)
    (hΦnorm : eLpNorm (fun η => arr (fun I : Idx Q n 1 => Φ η (idxIn Q I))) 2 ν ≤ 1) :
    ∃ (V : Field 1) (D : Field 2), Measurable V ∧ Measurable D ∧
      MemLp (fun η => arr (V η)) 2 ν ∧ MemLp (fun η => arr (D η)) 2 ν ∧
      (∀ η, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
        IsClass (boxCls β Q D η) (boxArr Q D η) ∧
        boxCls β Q V η = (boxPair β r Q Φ η).fst ∧
        boxCls β Q D η = (boxPair β r Q Φ η).snd) ∧
      costOneTestNorm β Q V D ≤ 1 ∧
      (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q D η) ∂ν) ≤ 1 := by
  let c := r / Real.sqrt β
  have hμ := (TorusDisintegration.proof n hn β R R).2 Q
  obtain ⟨v, d, hv, hd, hrep⟩ :=
    boxPair_representatives (β := β) (r := r) Q hn Φ hΦ
  let V : Field 1 := fun η => extendArray Q (v η)
  let D : Field 2 := fun η => extendArray Q (d η)
  have hV : Measurable V := (measurable_extendArray Q).comp hv
  have hD : Measurable D := (measurable_extendArray Q).comp hd
  have hinput : (∫⁻ η, ENNReal.ofReal (‖boxCls β Q Φ η‖ ^ 2) ∂ν) ≤ 1 := by
    refine (boxCls_lintegral_le Q hn hμ Φ hΦ).trans ?_
    simpa using pow_le_pow_left' hΦnorm 2
  have hen (η : Ω) :
      ‖boxCls β Q V η‖ ^ 2 + ‖boxCls β Q D η‖ ^ 2 ≤ ‖boxCls β Q Φ η‖ ^ 2 ∧
        hodgeEnergy (fun _ : Q => c) (boxCls β Q D η) ≤
          ENNReal.ofReal (‖boxCls β Q Φ η‖ ^ 2) := by
    rw [(hrep η).2.2.1, (hrep η).2.2.2]
    exact projection_energy (fun _ => c) (boxCls β Q Φ η)
      (ExtGraphComplex.proof ℝ Q n 1 (condLaw β Q η) (fun _ => c)).1
  have hs : (∫⁻ η, ENNReal.ofReal
      (‖boxCls β Q V η‖ ^ 2 + ‖boxCls β Q D η‖ ^ 2) ∂ν) ≤ 1 :=
    (lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hen η).1).trans hinput
  have hVmem : MemLp (fun η => arr (V η)) 2 ν := by
    apply memLp_of_square_le_one
    change eLpNorm (fun q => arr (extendArray Q (v q))) 2 ν ^ (2 : ℕ) ≤ 1
    rw [extendArray_lintegral_eq Q hn hμ v hv (fun η => (hrep η).1)]
    exact (lintegral_mono fun η => ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (sq_nonneg ‖boxCls β Q D η‖))).trans hs
  have hDmem : MemLp (fun η => arr (D η)) 2 ν := by
    apply memLp_of_square_le_one
    change eLpNorm (fun q => arr (extendArray Q (d q))) 2 ν ^ (2 : ℕ) ≤ 1
    rw [extendArray_lintegral_eq Q hn hμ d hd (fun η => (hrep η).2.1)]
    exact (lintegral_mono fun η => ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left (sq_nonneg ‖boxCls β Q V η‖))).trans hs
  exact ⟨V, D, hV, hD, hVmem, hDmem, hrep,
    ENNReal.rpow_le_one hs (by norm_num), (lintegral_mono fun η => (hen η).2).trans hinput⟩

end SigmaModel.CostAdjoint
