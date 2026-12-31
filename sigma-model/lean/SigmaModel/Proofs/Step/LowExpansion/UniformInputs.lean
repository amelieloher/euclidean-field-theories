module

public import SigmaModel.Proofs.Step.LowExpansion.InputBounds

/-! Assemble the common uniform plane constants (L1306–L1311, L2036–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical FormalContraction LowKernelEstimates

theorem uniform_plane_inputs (hMargin : Margins.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) : Uniformly n Cl fun _ K X => PlaneInputs n X K := by
  have hR := Uniformly.mono (by omega : 2 ≤ n) (LowKernelRows.proof n Cl hn hCl)
    (Q' := fun _ K X => (X.shortO.sub X.O).SmallOn X.g Periods.plane Periods.plane K⁻¹
      (K * Real.exp (-K⁻¹ * X.M))) (fun _ _ X _ _ h => by
        simpa [StepData.formalIn, StepData.shortIn, formalInput, StepOps.fold_plane] using h)
  have hA := Uniformly.and (by omega) (regular_bounds Prediction.proof n Cl hn hCl) hR
    (fun _ _ _ _ _ _ _ hK hk h => h.mono hK hk)
    (fun _ _ _ _ _ _ _ hK hk h => row_bound_mono hK hk h)
  have hB := Uniformly.and (by omega) (uniform_plane_margin hMargin n Cl hn hCl)
    (uniform_plane_covariance n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hk h => h.mono hK hk)
    (fun _ _ _ _ _ _ _ _ _ h => h)
  obtain ⟨m,L₀,P₀,h⟩ := Uniformly.and (by omega) hA hB
    (fun _ _ _ _ _ _ _ hK hk h => ⟨h.1.mono hK hk,row_bound_mono hK hk h.2⟩)
    (fun _ _ _ _ _ _ _ hK hk h => ⟨h.1.mono hK hk,h.2⟩)
  refine ⟨m,max L₀ 100,P₀,fun L hL σ a => ?_⟩
  have hL₀ := (le_max_left L₀ 100).trans hL
  have hL' := (le_max_right L₀ 100).trans hL
  obtain ⟨W₀,hW₀,h⟩ := h L hL₀ σ a
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨K₀,hK₀,h⟩ := h W hW
  refine ⟨K₀,hK₀,fun Kc hKc => ?_⟩
  obtain ⟨K,hK,h⟩ := h Kc hKc
  let B := 2*(K+|a|+1)
  have hB' : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg a]
  have hc := inv_pos.mpr (zero_lt_one.trans_le hK)
  obtain ⟨K₁,hK₁,h₁⟩ := plane_inputs_at n L Cl.c₀ K⁻¹ B K (positiveRates σ)
    hc hB' (positiveRates_pos σ) hK hL'
  obtain ⟨K₂,hK₂,h₂⟩ := plane_inputs_at n (5*L) Cl.c₀ K⁻¹ B K (positiveRates σ)
    hc hB' (positiveRates_pos σ) hK (by omega)
  refine ⟨max K₁ K₂,hK₁.trans (le_max_left _ _),fun P hP => ?_⟩
  obtain ⟨H₀,h⟩ := h P hP
  refine ⟨H₀,fun H hH k hk X₀ hX => ?_⟩
  obtain ⟨⟨hReg,hD⟩,hmarg,hcov⟩ := h H hH k hk X₀ hX
  let t := K*Real.exp (-K⁻¹*X₀.M)
  have ht : t ≤ K := mul_le_of_le_one_right (zero_le_one.trans hK)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr (zero_le_one.trans hK))) (Nat.cast_nonneg _)))
  have hsmall : X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane K⁻¹ B := by
    have hh : X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane K⁻¹ (K+t) :=
      ⟨kernel_add_difference hReg.small.cov hD.cov,
        kernel_add_difference hReg.small.pred hD.pred,
        kernel_add_difference hReg.small.avg hD.avg,
        kernel_add_difference hReg.small.root hD.root,
        kernel_add_difference hReg.small.root' hD.root',
        kernel_add_difference hReg.small.isoM hD.isoM,
        kernel_add_difference hReg.small.isoN hD.isoN⟩
    exact smallOn_bound_mono hh (by dsimp [B]; linarith [abs_nonneg a])
  have hbox : InBox (positiveRates σ) (fun _ => B) X₀.poly :=
    box_mono (coef_inBox hX.coef) (fun _ _ => by dsimp [B]; linarith [le_abs_self a])
  obtain ⟨ε,κ,C,hS,hO,_⟩ := hX.kernels
  have h₀ : X₀.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hsym : (false,false,false) ∈ X₀.sym := by
    rcases hX.sym with hh | hh
    · rw [hh]; exact Finset.mem_univ _
    · rw [hh]; decide
  rcases hX.side with hs | hs
  · exact (h₁ X₀ Cl.A hO.grid hs h₀ hsym hO.step.2.2.1 hsmall hbox hcov hmarg).mono
      hK₁ (le_max_left _ _)
  · exact (h₂ X₀ Cl.A hO.grid hs h₀ hsym hO.step.2.2.1 hsmall hbox hcov hmarg).mono
      hK₂ (le_max_right _ _)

end SigmaModel.LowExpansionAux
