module

public import YMFlow.Lib.Torus.Torus02

/-!
# `|curl* 1_p| ≤ 4` (from the proof of Plaquette)

From the proof of Plaquette (M1, `YMFlow.M1.Plaquette`, file `Proofs/Plaquette/Gamma.lean`), used also for
l.quadapprox: every entry of the test field `curlTest p` has absolute value at most `4`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace YMFlow.Lib.Torus

open YMFlow

theorem abs_curlTest_le (p : Plaq ℤ) (e : Link ℤ) : |curlTest p e| ≤ 4 := by
  rw [curlTest_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ s : Fin 4, |(if p.links s = e then plaqSign s else 0 : ℝ)| ≤ 1 := by
    intro s
    split_ifs
    · fin_cases s <;> simp [plaqSign]
    · simp
  calc ∑ s : Fin 4, |(if p.links s = e then plaqSign s else 0 : ℝ)| ≤ ∑ _s : Fin 4, (1 : ℝ) :=
        Finset.sum_le_sum fun s _ => this s
    _ = 4 := by simp

end YMFlow.Lib.Torus
