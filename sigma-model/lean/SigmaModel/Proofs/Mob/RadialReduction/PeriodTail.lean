module

public import SigmaModel.Proofs.Mob.RadialReduction.EnlargedTail
public import SigmaModel.Proofs.Mob.RadialReduction.WindowBudget
public import SigmaModel.Proofs.Spin.ErrorFields.JointMoments

/-! L5220–L5227. The cutoff event under the output marginal of the joint law. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

theorem period_cutoff_tail (Kc : ℝ) (hKc : 1 ≤ Kc) (p : ℝ≥0) (hp : 1 ≤ p)
    (M : ℝ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ {n u : ℕ} (_hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
      (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
      (_hX : X.IsCompatible g (u+1)) (_hreg : ∀ v < u+1, (g v).IsRegular Ag ∧ 0 < b v),
      b₀ ≤ b (u+1) → ∀ (o : Lattice) (a : ℕ), 1 ≤ a →
      ((spinWindow o (6*spinRadius a (b (u+1)))).card:ℝ) ≤ b (u+1) →
      (∀ (x : Lattice) (d : Fin 2) (m : ℕ), Even m → 2 ≤ m →
        (m:ℝ) ≤ Real.log (b (u+1))^(3/2:ℝ) →
        eLpNorm (fun q : Config (X.Grp (u+1)) n =>
          (q ((X.per (u+1)).proj (x+unitStep d)) : Amb n)-q ((X.per (u+1)).proj x))
          (ENNReal.ofReal m) (X.locMarginal g b β (u+1)) ≤
          ENNReal.ofReal (Kc*(Real.sqrt m+1)*spinNoise (b (u+1)))) →
      ((X.spinJoint (n := n) g b β u).map Prod.snd)
        {V | ¬spinGood (b (u+1)) 1 (spinRestrict (X.per (u+1))
          (spinWindow o (spinOutputRadius a (b (u+1)))) V)}^((p:ℝ)⁻¹) ≤
          ENNReal.ofReal ((b (u+1))^(-M)) := by
  obtain ⟨b₀,hb₀,htail⟩ := cutoff_tail_from_chords Kc hKc p hp M
  refine ⟨b₀,hb₀,?_⟩
  intro n u hn X g b β Ag hX hreg hb o a ha hcard hchord
  let ν := X.locMarginal (n := n) g b β (u+1)
  let _ : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g Ag b β (u+1) X hX hreg).2 (Fin.last (u+1)) |>.2.2.1
  have hS : ((spinWindow o (spinOutputRadius a (b (u+1)))).card:ℝ) ≤ b (u+1) := by
    refine le_trans ?_ hcard
    rw [lifted_window_card,lifted_window_card]
    have hrad : spinOutputRadius a (b (u+1)) ≤ spinRadius a (b (u+1)) := by
      rw [spinOutputRadius,radius_nat_mul]
      apply Nat.mul_le_mul_right
      exact Nat.ceil_le.mpr (by linarith [Nat.cast_nonneg (α := ℝ) a])
    gcongr
    omega
  rw [(SpinErrorFieldsBounds.joint_marginals (n := n) (β := β) hn hX hreg).2.map_eq]
  exact htail ν (X.per (u+1)) (b (u+1)) hb _ hS hchord

end SigmaModel.MobRadialReduction
