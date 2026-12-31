module

public import SigmaModel.Proofs.Step.LowExpansion.FinalBudgets
public import SigmaModel.Proofs.Step.LowExpansion.FormalTailJets
public import SigmaModel.Proofs.Step.LowExpansion.RotationBounds
public import SigmaModel.Proofs.Step.LowExpansion.UniformInputs
public import SigmaModel.Proofs.Step.LowExpansion.FinalScales
public import SigmaModel.Proofs.Step.LowExpansion.Combine
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.LargeStep.Closed.Margins

/-! LowExpansionParts, deterministic short Taylor expansion and retained-factor estimates
(L2036–L2061). -/

public section

namespace SigmaModel
open LowExpansionAux

theorem LowExpansionParts.proof : LowExpansionParts.Stmt := by
  have hMargin := Margins.proof
  have hLarge := LargeStep.proof
  intro n Cl hn hCl
  obtain ⟨C,hC,hrot⟩ := uniform_rotation_bounds n
  obtain ⟨D,hD,htail⟩ := uniform_formal_tail n
  have hP := Uniformly.and (by omega) (uniform_plane_inputs hMargin n Cl hn hCl)
    (uniform_plane_evaluation n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hk h => h.mono hK hk)
    (fun _ _ _ _ _ _ _ hK hk h => h.mono hK hk)
  have hQ := Uniformly.and (by omega) hP (uniform_formalSizeBudget hLarge n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hk h => ⟨h.1.mono hK hk,h.2.mono hK hk⟩)
    (formalSizeBudget_mono n)
  let J : ℝ → ℝ := fun K => max (1000*(K+2)) (max (4*(3:ℝ)^8) (100*(C*K)^6))
  let A : ℝ → ℝ := rotationPrefactor C
  let B : ℝ := 72*D^12000
  let Knew : ℝ → ℝ := fun K => 4*(A K+B+K)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA (K : ℝ) (hK : 1 ≤ K) : 0 ≤ A K := by
    dsimp [A,rotationPrefactor]
    positivity
  have hKnew (K : ℝ) (hK : 1 ≤ K) : K ≤ Knew K := by
    dsimp [Knew]
    linarith [hA K hK]
  refine Uniformly.step hLarge hn hQ (fun _ => 54) (fun m => max m 162000450)
    (fun _ K => J K) (fun _ K => Knew K)
    (fun _ K hK => hK.trans (hKnew K hK)) ?_
  intro m K X₀ hK hX hh
  obtain ⟨⟨P,hEval⟩,hSizes⟩ := hh
  let N := max m 162000450
  let j := max 1 (J K)
  have hJ₁ : 1000*(K+2) ≤ j := (le_max_left _ _).trans (le_max_right _ _)
  have hJ₂ : 4*(3:ℝ)^8 ≤ j :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJ₃ : 100*(C*K)^6 ≤ j :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJ₀ : 1000*K ≤ j := by linarith
  refine ⟨P.fieldMass.avg,?_⟩
  intro Y S hS Z hZ
  have hz := calm_mono (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) S
    (zero_lt_one.trans_le hK) (hKnew K hK) hZ
  obtain ⟨ht,hw⟩ := hrot X₀ K j 54 P hK hX le_rfl hJ₁ hJ₂ hJ₃ Y S hS Z hz
  have hc := htail X₀ K j 54 P hEval hK hX (by decide) hJ₀ hJ₂ Y S hS Z hz
  obtain ⟨hf,hd⟩ := hSizes Y S Z hz
  obtain ⟨he,he1,_,_⟩ := eps_properties X₀ hX.normal.strength
  have hN : 162000450 ≤ N := le_max_right _ _
  have hNb : 108000 ≤ N := (by decide : 108000 ≤ 162000450).trans hN
  have hsize (r : ℕ) : K*X₀.eps^r*X₀.big^m ≤ K*X₀.eps^r*X₀.big^N :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX.normal.big (le_max_left _ _))
      (by positivity)
  refine ⟨fun i hi V hV => hEval Y S hS Z hz V hV i hi,?_⟩
  exact combine_at X₀ Y _ (windowFactor Y S Z) (formalValueAt Y S Z)
    (fun _ => cutFormalValue Y S Z) (A K) B K he.le he1 hX.normal.big
    (hA K hK) hB hK
    (smoothLe_mono_real ht (rotation_tail_budget X₀ hK hC hX hJ₀ (by decide) hN le_rfl))
    (smoothLe_mono_real hw (rotation_tail_budget X₀ hK hC hX hJ₀ (by decide) hN (r := 4)
        (by decide)))
    (smoothLe_mono_real hc (formal_tail_budget X₀ hD hX.normal hNb))
    (smoothLe_mono_real hf (hsize 2)) (smoothLe_mono_real hd (hsize 4))

end SigmaModel
