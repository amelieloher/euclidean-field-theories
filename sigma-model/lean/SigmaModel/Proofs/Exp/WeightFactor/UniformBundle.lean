module

public import SigmaModel.Statements.Exp.Scales
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Finite simultaneous uniform regular-step estimates with their own constants (L7055–L7059). -/

public section

namespace SigmaModel.WeightFactor

open Classical

/-- Combine finitely many estimates without requiring monotonicity in their own constants.
The large-step power is chosen before L, and the large-step constant after the other constants. -/
theorem uniform_bundle {I : Type} [Fintype I] [Nonempty I] {n : ℕ} {Cl : StepClass}
    (hn : 3 ≤ n) (hLarge : LargeStep.Stmt)
    (Q : I → ℕ → ℝ → StepData → Prop) (hQ : ∀ i, Uniformly n Cl (Q i))
    (power : (I → ℕ) → ℕ)
    (scale : ℕ → (I → ℝ) → ℝ → ℝ → ℝ)
    (hscale : ∀ L K W Kc, (∀ i, 1 ≤ K i) → 1 ≤ W → 1 ≤ Kc → 1 ≤ scale L K W Kc) :
    ∃ (m : I → ℕ) (L₀ : ℕ) (P₀ : ℝ), ∀ L ≥ L₀, ∀ σ U, ∃ W₀ ≥ 1, ∀ W ≥ W₀,
      ∃ Kc₀ ≥ 1, ∀ Kc ≥ Kc₀, ∃ K : I → ℝ, (∀ i, 1 ≤ K i) ∧
      ∀ P ≥ P₀, ∃ H₀ > 1, ∀ H ≥ H₀, ∀ k ≥ 1, ∀ X : StepData,
        X.IsRegular Cl n L σ U W Kc P H k →
        X.IsLarge (power m) (scale L K W Kc) ∧ ∀ i, Q i (m i) (K i) X := by
  choose m Ls Ps hs using hQ
  obtain ⟨Pb,hLarge⟩ := hLarge n (power m) Cl hn
  let L₀ := max 2 (Finset.univ.sup' Finset.univ_nonempty Ls)
  let P₀ := max Pb (Finset.univ.sup' Finset.univ_nonempty Ps)
  refine ⟨m,L₀,P₀,fun L hL σ U => ?_⟩
  have hl (i : I) : Ls i ≤ L := (Finset.le_sup' Ls (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans hL)
  choose Ws hWs hw using fun i => hs i L (hl i) σ U
  let W₀ := max 1 (Finset.univ.sup' Finset.univ_nonempty Ws)
  refine ⟨W₀,le_max_left _ _,fun W hW => ?_⟩
  have hw' (i : I) : Ws i ≤ W := (Finset.le_sup' Ws (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans hW)
  choose Kcs hKcs hk using fun i => hw i W (hw' i)
  let Kc₀ := max 1 (Finset.univ.sup' Finset.univ_nonempty Kcs)
  refine ⟨Kc₀,le_max_left _ _,fun Kc hKc => ?_⟩
  have hk' (i : I) : Kcs i ≤ Kc := (Finset.le_sup' Kcs (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans hKc)
  choose K hK hK' using fun i => hk i Kc (hk' i)
  refine ⟨K,hK,fun P hP => ?_⟩
  have hp (i : I) : Ps i ≤ P := (Finset.le_sup' Ps (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans hP)
  choose Hs hHs using fun i => hK' i P (hp i)
  obtain ⟨Hb,hb⟩ := hLarge P ((le_max_left _ _).trans hP) L ((le_max_left _ _).trans hL)
    (scale L K W Kc) (hscale L K W Kc hK ((le_max_left _ _).trans hW)
      ((le_max_left _ _).trans hKc))
  let H₀ := max 2 (max Hb (Finset.univ.sup' Finset.univ_nonempty Hs))
  refine ⟨H₀,(by norm_num : (1:ℝ) < 2).trans_le (le_max_left _ _),
    fun H hH k hk X hX => ?_⟩
  have hHi (i : I) : Hs i ≤ H := (Finset.le_sup' Hs (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  exact ⟨hb H ((le_max_left _ _).trans ((le_max_right _ _).trans hH)) σ U W Kc k hk X hX,
    fun i => hHs i H (hHi i) k hk X hX⟩

end SigmaModel.WeightFactor
