module

public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Misc.Misc05

/-!
# YMFlow.Lib.Misc.XM2

Library subject `Misc`: one declaration for each group of copies
found in the M2 proofs. Sources:

- `YMFlow.M2.Proofs.Sigma.a2_rate` (Sigma)
-/

public section

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology

variable {N : ℕ} {ε : ℝ}

/-- The exponential approach of `a_{m,2}` to `-θκ² log b`: the rate of the named limit `a_{∞,2}` of the flow,
which is `-θκ² log b` by the definition of the two-loop number. -/
theorem two_exp {K : Construction N ε} {θ : ℝ} (hθ : K.IsTwoLoopNumber θ) {q : ℕ}
    (Fd : M2.PertFlow K q) (hq : 2 ≤ q) :
    ∃ r C : ℝ, 0 < r ∧ ∀ m : ℕ,
      |Fd.a m 2 + θ * kappa N ^ 2 * Real.log K.b| ≤ C * Real.exp (-(r * m)) := by
  obtain ⟨c', ν, hc', -, ⟨C, hC⟩, -⟩ := Fd.isLimit
  have hb : ∀ m : ℕ, |Fd.a m 2 - Fd.ainf 2| ≤ C * Real.exp (-(c' * m)) := fun m =>
    hC m 2 (by norm_num) hq
  have hexp := YMFlow.Lib.Misc.tendsto_rate C c' hc'
  have hlim1 : Tendsto (fun m => Fd.a m 2) atTop (𝓝 (Fd.ainf 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => by rw [Real.norm_eq_abs]; exact hb m) hexp
  have he : Fd.ainf 2 = -(θ * kappa N ^ 2 * Real.log K.b) :=
    tendsto_nhds_unique hlim1 (hθ.2 q Fd.c Fd.Cj Fd.a Fd.W hq Fd.isFlow)
  refine ⟨c', C, hc', fun m => ?_⟩
  have := hb m
  rwa [he, sub_neg_eq_add] at this

end YMFlow.Lib.Misc
