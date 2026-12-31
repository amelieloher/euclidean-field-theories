module

public import YMFlow.M3.Proofs.Generator.Kz
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Torus.Torus09
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Resolvent.XQ2

/-!
# l.generator, helper: `𝒦` in transport frames

`𝒦` is the kernel given in transport frames by `H(t) e^{(ρ + θ' - θ) t ad_X}`; so it is covariant, has the symmetry of
the inversion and decays exponentially.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem K_col (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : (Kker W X).CommColourX X := by
  rw [Lib.Resolvent.K_ofFrame W hX]
  exact commColourX_ofFrame _ _ (Lib.Resolvent.psi_smooth W hX) (Lib.Resolvent.psi_comm W hX)

end YMFlow.M3.Proofs.Generator
