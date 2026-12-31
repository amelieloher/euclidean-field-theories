module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Proofs.FieldDensity.Density
public import YMFlow.M2.Proofs.FieldDensity.Gauge

/-!
# x.fielddensity (11:56-58)

`PartW`: the forms `D^lW°(1) = Σ_S D^l a_S(1)` of `W° = Σ_S a_S`. Convergence, smoothness along finite slices
and termwise differentiation come from part (i) of d.admissible (`Terms`, with the local logarithm `Log`, the
coordinate `ψ` of `Psi`, the bounds of `Slice` and the series lemmas of `Series`). The density, `K_{W°}` = cover
form, `𝔣_1 = 0` and conjugation invariance are in `Density` (with `Conv`, `Comm`). `PartG` is in `Gauge`, and
`𝔣_2(∇φ, A) = 0` for `W°` is `PartG` applied to `W°`, which is gauge invariant term by term.
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.FieldDensity

/-- `W°` is invariant under every gauge transformation. -/
theorem wcirc_gaugeInv {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (g : Gauge ℤ N)
    (U : Field ℤ (SU N)) : Wcirc W (gaugeAct g U) = Wcirc W U := by
  unfold Wcirc
  exact tsum_congr fun S => W.gauge S g U

theorem partW (N : ℕ) : _root_.YMFlow.M2.FieldDensity.PartW N := by
  intro c Cj W
  refine ⟨wcirc_isDensity W.toLocalTerms, wcirc_densityForm W.toLocalTerms,
    wcirc_form_one W.toLocalTerms, fun φ A => ?_, summable_a' W.toLocalTerms,
    wcirc_smoothSlices W.toLocalTerms, summable_norm_derivForm W.toLocalTerms,
    fun l _ es Xs => wcirc_form_eq W.toLocalTerms es Xs, wcirc_conjInv W.toLocalTerms⟩
  exact partG (fun A => Wcirc W.toLocalTerms A) (Wcirc.form W.toLocalTerms)
    (wcirc_smoothSlices W.toLocalTerms) (fun l _ es Xs => wcirc_form_eq W.toLocalTerms es Xs)
    (fun φ' A' => Filter.Eventually.of_forall fun p => wcirc_gaugeInv W.toLocalTerms _ _)
    (wcirc_form_one W.toLocalTerms) φ A

theorem proof : ∀ (N : ℕ), _root_.YMFlow.M2.FieldDensity.Stmt N :=
  fun N => ⟨partW N, partG⟩

end YMFlow.M2.Proofs.FieldDensity
