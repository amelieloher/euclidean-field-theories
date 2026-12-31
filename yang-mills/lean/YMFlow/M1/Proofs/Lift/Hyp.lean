module

public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Proofs.Lift.Ind
public import YMFlow.M1.Proofs.Lift.Wire
public import YMFlow.M1.Proofs.Lift.Wnorm
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Series.Series03

/-!
# Lift: the six hypotheses give the hypotheses of the induction (helper of Lift)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow

theorem indHyp (N : ℕ) (ε : ℝ) (K : Construction N ε)
    (hFacts : Facts.Fourier.Stmt ∧ Facts.Fourier.L1Stmt ∧ Facts.LaplacianStmt)
    (hLeg : Legendre.Stmt) (hSym : Symbols.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    (hKm : Km.Stmt N ε K) (hU : Uniform.Stmt N ε K) : IndHyp K.params := by
  obtain ⟨hF, hL1, hLap⟩ := hFacts
  obtain ⟨c₁, C₁, -, -, hS⟩ := hSym
  obtain ⟨c₀, C₀, hc₀, hC₀, hUm⟩ := hU
  have hJ : ∀ m (g f : Link ℤ), |Jseq K.params m g f| ≤
      C₀ * Real.exp (-(c₀ * (pdist g.1 (coarseZ K.params.b f.1) : ℝ))) := fun m => (hUm m).2.1
  have hb1 : 1 ≤ K.params.b := by have := K.three_le_b; show 1 ≤ K.b; omega
  have hcol := colB_jseq K.params c₀ C₀ hc₀ hJ
  have hcls : ∀ n, ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (Kseq K.params n) := hKm.1
  refine ⟨hF, hL1, hLap, K.b_odd, (hS 1).2.2.2.1, fun n => ?_, fun n => ?_, fun n B hB => ?_,
    fun m j B hB => ?_⟩
  · obtain ⟨η, ν, hη, -, hν, hK⟩ := hcls n
    exact ⟨η, hLeg η hη _ (Lib.Misc.legHyp hη hν hK)⟩
  · obtain ⟨η, ν, hη, hη1, hν, hK⟩ := hcls n
    obtain ⟨η', ν', hη', -, hν', hK'⟩ := hcls (n + 1)
    obtain ⟨c, C, -, hB⟩ := hFl η ν hη hη1 hν
    exact ⟨(hS 1).1, hL1, (hB _ hK).2.2.1, ⟨η'⁻¹, fun f => col_of_class hη' hν'.le hK' f⟩,
      ⟨η'⁻¹, fun e => row_of_class hη' hν'.le hK' e⟩, hK'.transInv, ⟨_, hcol n⟩⟩
  · exact ((hcol n).act_norm B hB).1
  · exact jmulti_comp_act K.params hb1 c₀ C₀ hc₀ hC₀.le _ le_rfl hJ m j B hB

end YMFlow.M1.Lift

end
