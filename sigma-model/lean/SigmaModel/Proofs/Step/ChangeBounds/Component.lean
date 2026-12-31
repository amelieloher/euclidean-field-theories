module

public import SigmaModel.Proofs.Step.ChangeBounds.OutputScalars
public import SigmaModel.Proofs.Step.UnitBonds.Primitive
public import SigmaModel.Proofs.Step.Away.EnergyTerms

/-! ChangeComponentBounds, L2075–L2080, L2088–L2090 and L2133–L2137.
The weighted kinetic transfer and the remaining counterterm transfers have separate site bounds. -/

public section

namespace SigmaModel

open ChangeBudget

theorem ChangeComponentBounds.proof_of (hE : ExpLogDisk.Stmt)
    (hRaw : RawError.Stmt) (hR : RestoreBounds.Stmt)
    (hN : NominalTerms.Stmt) (hS : LargeStep.Stmt) :
    ChangeComponentBounds.Stmt := by
  intro n Cl s hn hCl hs
  let t := s+1
  have ht : 0 ≤ t := by dsimp [t]; linarith
  obtain ⟨Cs,C₁,Ce,hCs,hC₁,hCe,H⟩ :=
    uniform_inputs hE RawUnitBonds.proof hRaw hR EnergyTerms.proof hN t hn hCl ht
  obtain ⟨U,hU0,hload⟩ := root_load_exists
  have hgap0 : 0 < Cl.c - 2/Cl.R := sub_pos.mpr (class_radius hCl).2
  let largeK (K : ℝ) := 4 + 32*C₁*(Cs+K) + 8*K + t*U/(Cl.c-2/Cl.R)
  refine H.step hS hn (fun m => m+1) (fun m => m+4) (fun _ K => largeK K)
    (fun _ K => outputConstant Cl Cs C₁ Ce t U K)
    (fun _ K hK => outputConstant_ge hCl hCs.le hC₁ hCe.le hK) ?_
  intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m K hK hL hO hX hP e v hf
  have hsmall : 32*C₁*(Cs+K) ≤ max 1 (largeK K) := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp [largeK]
    have hp : 0 ≤ t*U/(Cl.c-2/Cl.R) := by positivity
    linarith
  have hstrength : 8*K ≤ max 1 (largeK K) := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp [largeK]
    have hp : 0 ≤ 32*C₁*(Cs+K) := by positivity
    have hq : 0 ≤ t*U/(Cl.c-2/Cl.R) := by positivity
    linarith
  have hfour : 4 ≤ max 1 (largeK K) := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp [largeK]
    have hp : 0 ≤ 32*C₁*(Cs+K) := by positivity
    have hq : 0 ≤ t*U/(Cl.c-2/Cl.R) := by positivity
    linarith
  have hgap : (s+1)*U/(Cl.c-2/Cl.R) ≤ max 1 (largeK K) := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp [largeK, t]
    have hp : 0 ≤ 32*C₁*(Cs+K) := by positivity
    linarith
  obtain ⟨hz,_⟩ := strength_control X₀ D X hO hL hP hCs hC₁ hK ht hsmall hstrength e v hf
  have hM : 1 ≤ X₀.M' := by
    exact_mod_cast ((show (1 : ℝ) ≤ 4 by norm_num).trans (hfour.trans hL.range.2))
  obtain ⟨⟨d₁,h₁,hb₁⟩,⟨d₂,h₂,hb₂⟩⟩ :=
    component_at X₀ D X hO hL hX hP hCl hs hCs hC₁ hK hsmall hstrength hfour hgap
      (fun e v hf Y l he => hload 𝕜 n X₀ D e v hf Y l hM he) e v hf
  have h := output_scales hL hCl hCs.le hC₁ hCe.le hK (t := t) (U := U) (norm_nonneg _) hz
  refine ⟨⟨d₁,h₁,?_⟩,⟨d₂,h₂,?_⟩⟩
  · intro y S hy
    exact (hb₁ y S hy).trans h.1
  · intro y S hy
    exact (hb₂ y S hy).trans h.2

end SigmaModel

