module

public import SigmaModel.Proofs.Exp.PatternTest.Affine
public import SigmaModel.Proofs.Exp.PatternTest.Physical
import SigmaModel.Statements.Step.Assembly

/-!
# FixedPatternTestBound (L1433, L1494–L1499)

The bounded physical integrand is multiplied by the bounded affine reciprocal.
The full profile support gives the principal cap condition.
-/

public section

namespace SigmaModel

namespace FixedPatternTestBound

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] [Fintype G] [Fintype G'] (X : StepOn 𝕜 n G G')

private theorem boundedTest
    (vol : 𝕜) (V : Config G' n) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) (A : G' → Option Lattice)
    (hb : Measurable (X.patternIntegrand vol V m Γ A) ∧
      ∃ C : ℝ, ∀ q, ‖X.patternIntegrand vol V m Γ A q‖ ≤ C) :
    Measurable (X.fixedPatternTest vol V m Γ A) ∧
      ∃ C : ℝ, ∀ q, ‖X.fixedPatternTest vol V m Γ A q‖ ≤ C := by
  obtain ⟨hm, C, hC⟩ := hb
  obtain ⟨hi, D, hD⟩ := affineInverse X Finset.univ m V
  refine ⟨hm.mul hi, C * D, fun q => ?_⟩
  unfold StepOn.fixedPatternTest
  rw [norm_mul]
  exact mul_le_mul (hC q) (hD q) (norm_nonneg _) ((norm_nonneg _).trans (hC q))

open Classical in
private theorem tests_nonzero (vol : 𝕜) (V : Config G' n) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) (A : G' → Option Lattice)
    (q : Config G n) (hq : X.fixedPatternTest vol V m Γ A q ≠ 0) :
    X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A ≠ 0 := by
  intro h
  apply hq
  simp [StepOn.fixedPatternTest, StepOn.patternIntegrand, h]

open Classical in
private theorem step_test {r : ℕ} {K δ κ : ℝ} (hu : 0 < X.u)
    (hrows : ∀ μ, Summable fun p : Site 0 0 × Fin 2 => |X.S.edge X.lvl p.1 μ p.2|)
    {σ : ℕ → ℕ → ℝ} {a : ℝ} (hcoef : CoefBound X.poly σ a)
    (hReg : X.IsRegular r K δ κ true)
    (vol : 𝕜) (V : Config G' n) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) (A : G' → Option Lattice)
    (hcap : ∀ q, X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A ≠ 0 →
      ∀ x ∈ X.free Finset.univ m, X.turnSq V q x < 1) :
    Measurable (X.fixedPatternTest vol V m Γ A) ∧
      (∃ c, ∀ q, ‖X.fixedPatternTest vol V m Γ A q‖ ≤ c) ∧
      ∀ q, X.fixedPatternTest vol V m Γ A q ≠ 0 →
        ∀ x ∈ X.free Finset.univ m, X.turnSq V q x < 1 := by
  have hb := boundedTest X vol V m Γ A
    (physicalBound X hu hrows hcoef hReg vol V m Γ A)
  exact ⟨hb.1, hb.2, fun q hq => hcap q (tests_nonzero X vol V m Γ A q hq)⟩

end FixedPatternTestBound

open Classical in
theorem FixedPatternTestBound.proof : FixedPatternTestBound.Stmt := by
  intro _hInput hSupport n Cl hn hCl
  obtain ⟨m₀, L₀, P₀, h⟩ := hSupport n Cl hn hCl
  refine ⟨m₀, max L₀ 1, P₀, ?_⟩
  intro L hL σ a
  obtain ⟨W₀, hW₀, h⟩ := h L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, ?_⟩
  intro W hW
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, ?_⟩
  intro Kc hKc
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨K, hK, ?_⟩
  intro P hP
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨max H₀ 2, ?_⟩
  intro H hH k hk X₀ hData
  have hsp := h H ((le_max_left _ _).trans hH) k hk X₀ hData
  intro 𝕜 _ G G' _ _ X r δ κ hEq hReg _ _ vol V m Γ A _ hOut hA
  have hs := hsp 𝕜 G G' X r δ κ hEq hReg
  subst X₀
  have hu : 0 < X.u := hData.scaleU.1.symm ▸
    stepU_pos (by omega) ((le_max_right _ _).trans hL) (by
      have := (le_max_right H₀ 2).trans hH
      linarith) P k
  have hrows : ∀ μ, Summable fun p : Site 0 0 × Fin 2 => |X.S.edge X.lvl p.1 μ p.2| := by
    obtain ⟨ε, κ', C, hS, hO, _⟩ := hData.kernels
    intro μ
    rw [hS]
    exact hO.root.summable hCl.c_pos μ
  apply FixedPatternTestBound.step_test X hu hrows hData.coef hReg vol V m Γ A
  intro q hq x hx
  have ht : X.IsTested ⟨Finset.univ, m, V, q⟩ Finset.univ := fun f _ => hOut f
  exact ((hs ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A rfl ht hA hq).1 x hx).1

end SigmaModel
