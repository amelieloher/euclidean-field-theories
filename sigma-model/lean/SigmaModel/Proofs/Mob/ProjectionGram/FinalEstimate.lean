module

public import SigmaModel.Proofs.Mob.ProjectionGram.Estimate
public import SigmaModel.Proofs.Mob.ProjectionGram.History

/-! The counting-average conclusion of MobProjectionGram, L5333. -/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

@[expose] def finalConstant (n p : ℕ) (E C R S : ℝ) : ℝ :=
  (2 + (n : ℝ)^(4*(p:ℝ)-1)*n * (Real.exp R * (1 + C ^ (3*(2*E*(4*p))+3)))) +
    2*(n:ℝ)^2*C*Real.exp R*(2+C^(3*(2*E*(4*p))+3))*S

theorem finalConstant_nonneg {n p : ℕ} {E C R S : ℝ}
    (hC : 0 ≤ C) (hS : 0 ≤ S) : 0 ≤ finalConstant n p E C R S := by
  unfold finalConstant
  positivity

theorem final_estimate {n L t w j p : ℕ} [NeZero L] [NeZero t] [NeZero w] {β c E C R S q : ℝ}
    {ρ : ℝ → ℝ} {B : ℕ → ℝ}
    [IsProbabilityMeasure (torusLaw β t w n)]
    (H : PathBounds (L := L) (μ := torusLaw β t w n) ρ c B j p E C)
    (hq : 1 ≤ q) (hqp : q ≤ p) (hS : 0 ≤ S)
    (hRsum : relativeSum B j ≤ R) (hSsum : gramSum B j ≤ S * mobEpsilon (B j))
    (ht : L^j ≤ t) (hw : L^j ≤ w)
    (a : Site t w) :
    let I := MobOffset (L^j)
    let μ := torusLaw β t w n
    let P := fun Q i => mobProjectionProduct (L := L) ρ c B j (mobCellSpins a Q) i
    (((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ i : I,
      (eLpNorm (fun Q => P Q i) (ENNReal.ofReal q) μ)^q)^q⁻¹ ≤
      ENNReal.ofReal (finalConstant n p E C R S)) ∧
    eLpNorm (fun Q => (Fintype.card I : ℝ)⁻¹ • ∑ i : I, (P Q i).transpose * P Q i -
      mobProjection (meanDir Q (square a (L^j)))) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (finalConstant n p E C R S * mobEpsilon (B j)) := by
  dsimp only
  constructor
  · refine (matrix_spatial H le_rfl a hq (by linarith) R hRsum).trans ?_
    apply ENNReal.ofReal_le_ofReal
    unfold finalConstant
    exact le_add_of_nonneg_right (by positivity [H.C_nonneg])
  · have hm := matrix_gram H le_rfl a
    have hlow := eLpNorm_le_eLpNorm_of_exponent_le (μ := torusLaw β t w n)
      (f := cellGramError (L := L) (ρ := ρ) (c := c) (B := B) (n := n) j a)
      (ENNReal.ofReal_le_ofReal hqp)
    have he : (fun Q : Config (Site t w) n =>
        (Fintype.card (MobOffset (L^j)) : ℝ)⁻¹ •
          ∑ i : MobOffset (L^j),
            (mobProjectionProduct (L := L) ρ c B j (mobCellSpins a Q) i).transpose *
            mobProjectionProduct ρ c B j (mobCellSpins a Q) i -
          mobProjection (meanDir Q (square a (L^j)))) =
        cellGramError (L := L) (ρ := ρ) (c := c) (B := B) j a := by
      funext Q
      unfold cellGramError cellProduct
      rw [cellDir_eq ht hw]
    rw [he]
    refine hlow.trans (hm.trans (ENNReal.ofReal_le_ofReal ?_))
    have hC := H.C_nonneg
    have hb : 0 < B j := by linarith [H.B_large j le_rfl]
    have hε := (epsilon_pos hb).le
    unfold finalConstant
    have hG : 0 ≤ gramSum B j := selected_sum_nonneg B j _ fun k hk =>
      zero_le_one.trans (H.B_large k hk)
    have h1 : 2*(n:ℝ)^2 * (C * Real.exp (relativeSum B j) *
          (2+C^(3*(2*E*(4*p))+3))*gramSum B j) ≤
        2*(n:ℝ)^2 * (C*Real.exp R*(2+C^(3*(2*E*(4*p))+3))*(S*mobEpsilon (B j))) := by
      gcongr
    refine h1.trans ?_
    have hh : 0 ≤ (2+(n:ℝ)^(4*(p:ℝ)-1)*n*
        (Real.exp R*(1+C^(3*(2*E*(4*p))+3)))) * mobEpsilon (B j) := by positivity
    linarith only [hh, show
        2*(n:ℝ)^2*(C*Real.exp R*(2+C^(3*(2*E*(4*p))+3))*(S*mobEpsilon (B j))) =
          (2*(n:ℝ)^2*C*Real.exp R*(2+C^(3*(2*E*(4*p))+3))*S)*mobEpsilon (B j) by ring,
      show
        (2+(n:ℝ)^(4*(p:ℝ)-1)*n*(Real.exp R*(1+C^(3*(2*E*(4*p))+3)))+
          2*(n:ℝ)^2*C*Real.exp R*(2+C^(3*(2*E*(4*p))+3))*S)*mobEpsilon (B j) =
        (2+(n:ℝ)^(4*(p:ℝ)-1)*n*(Real.exp R*(1+C^(3*(2*E*(4*p))+3))))*mobEpsilon (B j)+
          (2*(n:ℝ)^2*C*Real.exp R*(2+C^(3*(2*E*(4*p))+3))*S)*mobEpsilon (B j) by ring]

end

end SigmaModel.MobProjectionGramAux
