module

public import SigmaModel.Statements.Bg.Sphere.DerivativeRules

/-!
# ModerateDerivative

Closure under differentiation and recovery from the value and derivative bounds
at L3886–L3888 and L4003–L4016.

-/

public section

namespace SigmaModel.Bg

private theorem normIteratedFDerivWithinFDeriv {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set V} (hU : IsOpen U) {F : V → W} {v : V} (hv : v ∈ U) (r : ℕ) :
    ‖iteratedFDerivWithin ℝ r (fderiv ℝ F) U v‖ =
      ‖iteratedFDerivWithin ℝ (r + 1) F U v‖ := by
  rw [← norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hv]
  congr 1
  exact iteratedFDerivWithin_congr (fun _ hy => (fderivWithin_of_isOpen hU hy).symm) hv r

theorem ModerateDerivative.proof : ModerateDerivative.Stmt := by
  intro T O V W _ _ _ _ b U _ hU F
  constructor
  · intro hF
    refine ⟨fun o t => (hF.1 o t).differentiableOn (by simp), ?_, ?_, fun r => ?_⟩
    · obtain ⟨e, he⟩ := hF.2 0
      refine ⟨e, fun o => ?_⟩
      obtain ⟨C, hC, hbound⟩ := he o
      exact ⟨C, hC, fun t v hv => by simpa using hbound t v hv⟩
    · intro o t
      exact (hF.1 o t).fderiv_of_isOpen (hU t) (by simp)
    · obtain ⟨e, he⟩ := hF.2 (r + 1)
      refine ⟨e, fun o => ?_⟩
      obtain ⟨C, hC, hbound⟩ := he o
      refine ⟨C, hC, fun t v hv => ?_⟩
      rw [normIteratedFDerivWithinFDeriv (hU t) hv]
      exact hbound t v hv
  · rintro ⟨hd, hvalue, hderiv⟩
    refine ⟨fun o t => (contDiffOn_infty_iff_fderiv_of_isOpen (hU t)).2
      ⟨hd o t, hderiv.1 o t⟩, fun r => ?_⟩
    cases r with
    | zero =>
      obtain ⟨e, he⟩ := hvalue
      refine ⟨e, fun o => ?_⟩
      obtain ⟨C, hC, hbound⟩ := he o
      exact ⟨C, hC, fun t v hv => by simpa using hbound t v hv⟩
    | succ r =>
      obtain ⟨e, he⟩ := hderiv.2 r
      refine ⟨e, fun o => ?_⟩
      obtain ⟨C, hC, hbound⟩ := he o
      refine ⟨C, hC, fun t v hv => ?_⟩
      rw [← normIteratedFDerivWithinFDeriv (hU t) hv]
      exact hbound t v hv

end SigmaModel.Bg
