module

public import SigmaModel.Statements.Model.LevelSmooth
import SigmaModel.Proofs.Model.Level.LevelDensitySmooth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The mixed derivatives of the level potential

`LevelSmooth` justifies the mixed derivatives at L332–L337 using the positive smooth
density at L773.

-/

public section

namespace SigmaModel

private theorem smooth_twoTilt {n w : ℕ} [NeZero w] {e v : Amb n}
    (h : IsFrame e v) (x : Site w w) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => fun y => (twoTilt h x z.1 z.2 y : Amb n)) := by
  apply contDiff_pi.mpr
  intro y
  unfold twoTilt
  split
  · change ContDiff ℝ 2 fun z : ℝ × ℝ => Real.cos z.1 • e + Real.sin z.1 • v
    fun_prop
  · split
    · change ContDiff ℝ 2 fun z : ℝ × ℝ => Real.cos z.2 • e + Real.sin z.2 • v
      fun_prop
    · exact contDiff_const

theorem LevelSmooth.proof : LevelSmooth.Stmt := by
  intro n hn φ hφ L _ hL β hβ w _ hw j b hb
  obtain ⟨f, hf, hout⟩ := LevelDensitySmooth.proof n hn φ hφ L hL β hβ w hw j b hb
  refine ⟨fun V => (hout V).2 ▸ (hout V).1, ?_⟩
  intro e v h x
  let τ := fun z : ℝ × ℝ => fun y => (twoTilt h x z.1 z.2 y : Amb n)
  have hp : ContDiff ℝ 2 (f ∘ τ) := (hf.of_le (by simp)).comp (smooth_twoTilt h x)
  have hl := (hp.log fun z => (hout (twoTilt h x z.1 z.2)).1.ne').neg
  convert hl using 1
  ext z
  simp only [levelPotential, Function.comp_apply, τ, (hout _).2]

end SigmaModel
