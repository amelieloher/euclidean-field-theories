module

public import SigmaModel.Proofs.Step.ChangeBounds.SharpUniform
public import SigmaModel.Proofs.Step.ChangeBounds.SharpStrength
public import SigmaModel.Proofs.Step.ChangeBounds.OutputScalars
public import SigmaModel.Statements.Step.RestoreParts

/-! Unconditional site budgets at L2133–L2135. The order-two log estimate
at L1722–L1741 suffices for the strength guard and avoids using the
more precise low-order matching of L2064–L2095. -/

public section

namespace SigmaModel

open ChangeBudget

theorem ChangeComponentBounds.proof : ChangeComponentBounds.Stmt := by
  intro n Cl s hn hCl hs
  let t := s+1
  have ht : 0 ≤ t := by dsimp [t]; linarith
  obtain ⟨Ce,hCe,H⟩ := sharp_uniform_inputs n Cl t hn hCl ht
  obtain ⟨U,hU0,hload⟩ := root_load_exists
  have hgap0 : 0 < Cl.c - 2/Cl.R := sub_pos.mpr (class_radius hCl).2
  let largeK (K : ℝ) := 4 + 16*K + t*U/(Cl.c-2/Cl.R)
  refine H.step NominalFold.largeStepInput hn (fun m => m+1) (fun m => m+4)
    (fun _ K => largeK K) (fun _ K => outputConstant Cl 0 1 Ce t U K)
    (fun _ K hK => outputConstant_ge hCl le_rfl le_rfl hCe.le hK) ?_
  intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m K hK hL hO hX hP e v hf
  have hstrength : 16*K ≤ max 1 (largeK K) := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp [largeK]
    have hq : 0 ≤ t*U/(Cl.c-2/Cl.R) := by positivity
    linarith
  have hfour : 4 ≤ max 1 (largeK K) := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp [largeK]
    have hq : 0 ≤ t*U/(Cl.c-2/Cl.R) := by positivity
    linarith
  have hgap : (s+1)*U/(Cl.c-2/Cl.R) ≤ max 1 (largeK K) := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp [largeK, t]
    linarith
  have hBulk := hO.2
  have hr : 2 ≤ r := by rcases hBulk.order with h | h <;> omega
  obtain ⟨hz,hguard⟩ := sharp_strength X₀ D hL hr ht hK hstrength hP.sharp e v hf
  have hz' : ‖(X₀.restoration D hf).shift‖ ≤ shiftBound 0 1 K * X₀.big^m := by
    refine hz.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg
      (zero_le_one.trans hL.normal.big) _))
    unfold shiftBound
    linarith
  have hM : 1 ≤ X₀.M' := by
    exact_mod_cast ((show (1 : ℝ) ≤ 4 by norm_num).trans (hfour.trans hL.range.2))
  obtain ⟨⟨d₁,h₁,hb₁⟩,⟨d₂,h₂,hb₂⟩⟩ :=
    component_at_guard X₀ D X hO hL hX.raw hP.raw hP.energy hP.poly hX.kinetic
      hCl hs hfour hgap
      (fun e v hf Y l he => hload 𝕜 n X₀ D e v hf Y l hM he) e v hf hguard
  have h := output_scales hL hCl (Cs := 0) (C₁ := 1) le_rfl le_rfl hCe.le hK
    (t := t) (U := U) (norm_nonneg _) hz'
  refine ⟨⟨d₁,h₁,?_⟩,⟨d₂,h₂,?_⟩⟩
  · intro y S hy
    exact (hb₁ y S hy).trans h.1
  · intro y S hy
    exact (hb₂ y S hy).trans h.2

end SigmaModel
