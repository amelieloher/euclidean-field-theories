module

public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Statements.Exp.AssemblyWeights
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain

/-!
# Uniform parameters and covariance domain for RegionFree (L1306, L1501–L1505)

The mask radius fits in the read buffer, and the two regional Gaussian laws
have positive semidefinite covariance matrices.
-/

public section

namespace SigmaModel.ExpRegion

open scoped Matrix

structure ReadScales (X : StepData) : Prop where
  grid : X.g.IsLawful
  avg : X.O.avg = X.g.avg
  side : 100 * (X.g.side : ℝ) ≤ X.M
  threshold : 0 < X.u
  radius : 0 < X.S.rStar
  mask : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8

theorem readScales_uniform (hLarge : LargeStep.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ _ _ _ X => ReadScales X.toStepData := by
  obtain ⟨P₀,hLarge⟩ := hLarge n 0 Cl hn
  refine ⟨0,2,P₀,fun L hL σ a => ⟨1,le_rfl,fun W hW =>
    ⟨1,le_rfl,fun Kc hKc => ⟨1,le_rfl,fun P hP => ?_⟩⟩⟩⟩
  let J : ℝ := max 1 (max (500 * (L : ℝ)) (8 * Cl.R))
  obtain ⟨H₀,hLarge⟩ := hLarge P hP L hL J (le_max_left _ _)
  refine ⟨H₀,?_⟩
  intro H hH k hk X₀ hX 𝕜 _ G G' _ _ X r δ κ he hR
  subst X₀
  have hs := hLarge H hH σ a W Kc k hk X.toStepData hX
  obtain ⟨ε,κ₀,C₀,hS,hKer,_⟩ := hX.kernels
  have hside : (X.g.side : ℝ) ≤ 5 * L := by
    rcases hX.side with he | he
    · rw [he]
      linarith [Nat.cast_nonneg (α := ℝ) L]
    · rw [he]
      push_cast
      rfl
  have hJ : 500 * (L : ℝ) ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hJ' : 8 * Cl.R ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  have hRad : X.S.rStar = Cl.R := by rw [hS]; rfl
  have hp : 0 < Cl.R := by
    have h₂ : 0 < 2 * √(2 : ℝ) := by positivity
    exact pos_of_mul_pos_right (h₂.trans_le hCl.radius) hCl.c_pos.le
  refine ⟨hKer.grid.lawful,hKer.step.2.2.1,by linarith [hs.range.1],
    hs.ratioU.1,by rw [hRad]; exact hp,?_⟩
  rw [hRad]
  by_cases hlog : 0 ≤ Real.log (2 / X.u)
  · linarith [mul_le_mul_of_nonneg_right hJ' hlog,hs.mask]
  · have hn := mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge hlog)
    linarith [Nat.cast_nonneg (α := ℝ) X.M]

private theorem covariance_psd {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (h : (X.walkC s s.B).PosDef) : (X.matC s.B s.m).PosSemidef := by
  classical
  have hE : X.freeIn s s.B = X.free s.B s.m := by
    unfold StepOn.freeIn
    exact Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
  let P (E : Finset G) : Prop := (Matrix.of fun x y : E => X.covK s.B s.m x y).PosDef
  have hP : P (X.freeIn s s.B) := h
  have he : P (X.free s.B s.m) := (congrArg P hE).mp hP
  exact he.posSemidef

theorem covariance_uniform (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun {_} _ {_ G'} _ _ _ _ _ _ _ X =>
      ∀ (_V : Config G' n) B m, (X.matC B m).PosSemidef := by
  have hn₂ : 2 ≤ n := by omega
  refine (RestrictedWindowDomain.proof n Cl hn hCl).mono hn₂ ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ he hR V B m'
  let s : StepState n G G' := ⟨B,m',V,X.parent V⟩
  exact covariance_psd X s (h 𝕜 G G' X r δ κ he hR s B).2.1

end SigmaModel.ExpRegion
