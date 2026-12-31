module

public import SigmaModel.Statements.Cost.Lifted
public import SigmaModel.Proofs.Cost.Adjoint.Graph
public import SigmaModel.Proofs.Cost.Budget.BoxPairingTools
import Mathlib.Tactic.Ring

/-! Integrated summed adjunction for copied fields (L4583–L4585, L4940–L4947). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.CostAdjoint

open FormCalc Bg CostBudget

variable {R n N : ℕ} [NeZero R] {β : ℝ} {Q : Finset (Site R R)}
local notation "Ω" => Config (Site R R) n
local notation "ν" => torusLaw β R R n
local notation "Field" d => Ω → Idx (Site R R) n d → ℝ

private theorem weighted_pair_integrable (hn : 0 < n) {d : ℕ} (v : Ω → ℝ)
    (hv : Measurable v) (hb : ∃ C, ∀ η, v η ≤ C)
    (U V : Field d) (hU : MemLp (fun η => arr (U η)) 2 ν)
    (hV : MemLp (fun η => arr (V η)) 2 ν) :
    Integrable (fun η => Real.sqrt (v η) * ⟪boxCls β Q V η, boxCls β Q U η⟫_ℝ) ν := by
  obtain ⟨C, hC⟩ := hb
  apply (boxCls_pair_integrable (Q := Q) hn U V hU hV).bdd_mul
    (c := Real.sqrt C) (Real.continuous_sqrt.measurable.comp hv).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun η => by
    change ‖Real.sqrt (v η)‖ ≤ Real.sqrt C
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hC η)

/-- The averaged adjoint identity at unit speed introduces an inverse speed on the
two-form terms when paired with the scaled graph test. -/
theorem weightedAdjoint_sum (hn : 0 < n) {c : ℝ} (hc : c ≠ 0)
    (U V : Field 1) (D : Field 2) (T : Fin N → Field 2) (E : Fin N → Field 1)
    (hV : MemLp (fun η => arr (V η)) 2 ν) (hD : MemLp (fun η => arr (D η)) 2 ν)
    (hTE : ∀ l, MemLp (fun η => arr (T l η)) 2 ν ∧
      MemLp (fun η => arr (E l η)) 2 ν)
    (hZ : ∀ᵐ η ∂ν,
      GraphAdjoint (extGraph ℝ (condLaw β Q η) (fun _ => 1) 1)
        (∑ l, boxCls β Q (T l) η) (boxCls β Q U η - ∑ l, boxCls β Q (E l) η))
    (hg : ∀ᵐ η ∂ν, WithLp.toLp 2 (boxCls β Q V η, boxCls β Q D η) ∈
      extGraph ℝ (condLaw β Q η) (fun _ => c) 1)
    (v : Ω → ℝ) (hv : Measurable v) (hb : ∃ C, ∀ η, v η ≤ C) :
    costBoxPairing β Q v U V =
      ∑ l, (c⁻¹ * costBoxPairing β Q v (T l) D + costBoxPairing β Q v (E l) V) := by
  let f (l : Fin N) (η : Ω) :=
    Real.sqrt (v η) * ⟪boxCls β Q D η, boxCls β Q (T l) η⟫_ℝ
  let e (l : Fin N) (η : Ω) :=
    Real.sqrt (v η) * ⟪boxCls β Q V η, boxCls β Q (E l) η⟫_ℝ
  have hf (l : Fin N) : Integrable (f l) ν :=
    weighted_pair_integrable hn v hv hb (T l) D (hTE l).1 hD
  have he (l : Fin N) : Integrable (e l) ν :=
    weighted_pair_integrable hn v hv hb (E l) V (hTE l).2 hV
  have hEq : (fun η => Real.sqrt (v η) * ⟪boxCls β Q V η, boxCls β Q U η⟫_ℝ)
      =ᵐ[ν] fun η => ∑ l, (c⁻¹ * f l η + e l η) := by
    filter_upwards [hZ, hg] with η hη hgη
    have ha := adjoint_scaled_pairing hc _ _ _ _ hη hgη
    rw [inner_sub_right, inner_sum, inner_sum] at ha
    dsimp only [f, e]
    rw [Finset.sum_add_distrib]
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have hh : ⟪boxCls β Q V η, boxCls β Q U η⟫_ℝ =
        c⁻¹ * (∑ l, ⟪boxCls β Q D η, boxCls β Q (T l) η⟫_ℝ) +
          ∑ l, ⟪boxCls β Q V η, boxCls β Q (E l) η⟫_ℝ := by linarith
    rw [hh]
    ring
  unfold costBoxPairing
  rw [integral_congr_ae hEq, integral_finsetSum _ (f := fun l η => c⁻¹ * f l η + e l η)
    (fun l _ => (hf l).const_mul c⁻¹ |>.add (he l))]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_add (f := fun η => c⁻¹ * f l η) (g := e l)
    ((hf l).const_mul c⁻¹) (he l), integral_const_mul]

end SigmaModel.CostAdjoint
