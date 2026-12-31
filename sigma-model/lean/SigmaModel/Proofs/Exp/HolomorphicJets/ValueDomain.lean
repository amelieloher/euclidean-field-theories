module

public import SigmaModel.Proofs.Exp.Integrands.Factors
public import SigmaModel.Proofs.Exp.Integrands.Cutoffs
public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Statements.Exp.Terms

/-! The common sample-domain conditions for holomorphic weight integrals (L1435, L1481–L1486). -/

public section

namespace SigmaModel.HolomorphicJets

open Bg.Polymer IntegrandBounded
open scoped Classical

/-- The bounded measurable factors on the guarded selection region. -/
structure SampleDomain {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') : Prop where
  positive : 0 < X.u
  optional : ∀ (C : Finset (StepLabel G G')) (B : Finset G') (V : Config G' n),
    supportUnion X.supp C ⊆ B → X.GoodOutput C V →
    ∀ l ∈ C, BoundedMeasurable (fun q => X.factor ⟨B,StepOn.patternOf C,V,q⟩ l)
  marked : ∀ (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice),
    BoundedMeasurable (fun q => X.marked ⟨B,m,V,q⟩ act A)

theorem sampleDomain_uniform (hMatrix : MatrixWalkConvergence.Stmt) (hS : LargeStep.Stmt)
    (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ _ _ _ X => SampleDomain X := by
  obtain ⟨m,L₀,P₀,hM⟩ := hMatrix n Cl hn hCl
  obtain ⟨P₁,hS⟩ := hS n 1 Cl hn
  refine ⟨m,max L₀ 2,max P₀ P₁,?_⟩
  intro L hL σ a
  obtain ⟨W₀,hW₀,hM⟩ := hM L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨K₀,hK₀,hM⟩ := hM W hW
  refine ⟨K₀,hK₀,fun Kc hKc => ?_⟩
  obtain ⟨K,hK,hM⟩ := hM Kc hKc
  refine ⟨K,hK,fun P hP => ?_⟩
  obtain ⟨H₀,hM⟩ := hM P ((le_max_left _ _).trans hP)
  let J := max 1 (8 * Kc)
  obtain ⟨H₁,hS⟩ := hS P ((le_max_right _ _).trans hP) L ((le_max_right _ _).trans hL)
    J (le_max_left _ _)
  refine ⟨max H₀ H₁,?_⟩
  intro H hH k hk X₀ hR 𝕜 _ G G' _ _ X r δ κ hX hreg
  subst hX
  have hwalk := hM H ((le_max_left _ _).trans hH) k hk X.toStepData hR
    𝕜 G G' X r δ κ rfl hreg
  have hl := hS H ((le_max_right _ _).trans hH) σ a W Kc k hk X.toStepData hR
  have hu := hl.ratioU.1
  have hkc : 0 < X.Kc := by rw [hR.scaleK]; linarith [hK₀.trans hKc]
  have hsmall : X.Kc * X.u ≤ 1 / 4 := by
    have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
    have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
    have hJ : 8 * X.Kc ≤ J := by rw [hR.scaleK]; exact le_max_right _ _
    have h1 := hl.small
    rw [pow_one] at h1
    have h2 : 8 * X.Kc * (X.eps * X.p) ≤ 1 := by
      calc
        _ = (8 * X.Kc) * X.p * X.eps := by ring
        _ ≤ J * X.big * X.eps := mul_le_mul_of_nonneg_right
          (mul_le_mul hJ hp (zero_le_one.trans hl.one_le_p) (by dsimp [J]; positivity)) he
        _ ≤ 1 := h1
    nlinarith [mul_le_mul_of_nonneg_left hl.window.2 hkc.le]
  have hKu := mul_pos hkc hu
  obtain ⟨_,_,_,_,hO,_⟩ := hR.kernels
  refine ⟨hu, ?_, fun B m V act A => bm_marked X B m V hKu hsmall act A⟩
  intro C B V hB hg l hl
  have hlB : X.supp l ⊆ B := fun x hx => hB (Finset.mem_biUnion.mpr ⟨l,hl,hx⟩)
  exact bm_other_factor X B (StepOn.patternOf C) V hreg hR.coef hCl.c_pos.le
    hO.bounded.root hKu hu hsmall
    (fun o P hS hgood R hR x b =>
      hwalk ⟨B,StepOn.patternOf C,V,X.parent V⟩ o P hS hgood R hR x b) l hlB (hg l hl)

end SigmaModel.HolomorphicJets
