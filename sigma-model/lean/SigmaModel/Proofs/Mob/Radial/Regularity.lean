module

public import SigmaModel.Statements.Spin.Contraction
public import SigmaModel.Proofs.Obs.Trace.Star

/-!
# Increasing the bound of a regular step
L5248–L5251. A common numerical bound at least one allows the centered
contraction to use the unit row at the output centre.
-/

public section

namespace SigmaModel.MobRadialBounds

theorem kernelBound_mono {I G E : Type*} [Norm E] {d : I → G → ℝ} {a : ℝ}
    {K : I → G → E} {r c r' c' : ℝ} (h : Bg.KernelBound d a K r c)
    (hr : r ≤ r') (hc : c ≤ c') : Bg.KernelBound d a K r' c' :=
  ⟨fun x => ⟨(h.1 x).1,(h.1 x).2.trans hr⟩,
    fun y => ⟨(h.2 y).1,(h.2 y).2.trans hc⟩⟩

private theorem root_mono {ε : EdgeCoef} {κ : Lattice → ℝ} {c₀ c B B' : ℝ}
    (h : ε.IsRoot κ c₀ c B) (hB : B ≤ B') : ε.IsRoot κ c₀ c B' :=
  ⟨h.symm,h.form,h.nonneg,fun s => (h.bound s).trans hB,h.turn⟩

/-- Enlarge the numerical coefficient bound of a regular step. -/
theorem regularStep_mono {O : StepOps Lattice Lattice} {g : StepGrid}
    {Ag : ℕ → ℝ} {F : FormClass} {c₀ c B B' : ℝ} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (h : O.IsRegularStep g Ag F c₀ c B κ C ε ε') (hB : B ≤ B')
    (hg : 0 ≤ (g.side : ℝ)) : O.IsRegularStep g Ag F c₀ c B' κ C ε ε' := by
  refine ⟨h.grid,h.form,h.form',h.cov,root_mono h.root hB,root_mono h.root' hB,
    h.step,h.exact,?_,h.covariant⟩
  exact ⟨kernelBound_mono h.bounded.root hB hB,
    kernelBound_mono h.bounded.root' hB hB,
    kernelBound_mono h.bounded.isoM_fine (div_le_div_of_nonneg_right hB hg)
      (mul_le_mul_of_nonneg_right hB hg),
    kernelBound_mono h.bounded.isoM_coarse hB hB,
    kernelBound_mono h.bounded.isoN hB hB⟩

end SigmaModel.MobRadialBounds
