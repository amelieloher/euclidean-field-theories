module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Proofs.ChangeVariables.Build
public import YMFlow.M2.Proofs.ChangeVariables.GramB
public import YMFlow.M2.Proofs.ChangeVariables.Second

/-!
# l.changevariables (Lemma 11.7)

`𝒜 = (1 + 𝔫₅)·S·(1 + 𝔫₃)·C₂·(1 + 𝔫₂)·(1 + 𝔫₁)` and `ℬ = C_B·(1 + 𝔫_B)` (`A_eq`, `B_eq`): nilpotent factors
and constant ones, each covariant with a covariant inverse, `𝔧 = 0` on each (`changeA_props`, `changeB_props`);
the block form (`blockform`) and `𝒜⁻¹(∇̃ ⊕ 0)ℬ` (`second`) from the block form of `𝒜` (`A_block`). The facts
(`build`) come from x.covops, l.fixedfield (ii) and l.covariant (iii).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow

/-- **l.changevariables**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Covariant.Stmt) → (_root_.YMFlow.M2.FixedField.Stmt N ε K) →
    (_root_.YMFlow.M2.CriticalField.Stmt N ε K) → (_root_.YMFlow.M2.CovOps.Stmt N ε K) →
    _root_.YMFlow.M2.ChangeVariables.Stmt N ε K := by
  intro N ε K hC hF _ hO q hq Fd X hX
  have h := build hC hF hO hq Fd X hX
  obtain ⟨a1, a2, a3⟩ := changeA_props hC h
  obtain ⟨b1, b2, b3⟩ := changeB_props hC h
  exact ⟨a1, a2, b1, b2, a3, b3, blockform h, fun Ainv hc _ h2 => second h Ainv hc h2⟩

end YMFlow.M2.Proofs.ChangeVariables
