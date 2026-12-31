import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# The quantile sampler (T6)

"The Bridge defines Q from the native tags by the quantile construction of
Appendix A, once (target T6)." The rule: "For an enumerated nonempty finite type with
Borel masses, assign each interval between successive partial sums to its tag, using left-closed,
right-open intervals". Appendix A (A-correspondence.tex:42): "We fix an enumeration of the values and
realise the element as the quantile function of its law, evaluated at $\omega_y$ or at~$\omega_e$."

`quantile m u` enumerates the finite type `ι` by `Fintype.equivFin ι` (one fixed enumeration),
forms the partial sums `S k = m(i₀) + … + m(i_{k-1})`, and returns the tag `i_k` with the least `k`
such that `u < S (k+1)`, that is `u ∈ [S k, S (k+1))`. If there is no such `k` (for masses summing
to one this happens only for `u ≥ 1`), it returns a fixed arbitrary tag. The value depends on `m`
only through the numbers `m i`; so two families of masses that agree give the same tag for every `u`.

**Characterisation** (statements, part of T6): `QuantileLaw.Stmt` (the law of `quantile m u` for `u`
uniform on `[0,1]` is `∑ m i δ_i` when the masses are nonnegative and sum to one) and
`QuantileMeas.Stmt` (joint measurability when the masses depend measurably on a parameter).
-/

noncomputable section

namespace Bridge

open MeasureTheory

/-- The partial sums `S k = ∑_{j < k} m (e⁻¹ j)` along the fixed enumeration `e = Fintype.equivFin ι`. -/
def partialMass {ι : Type} [Fintype ι] (m : ι → ℝ) (k : ℕ) : ℝ := by
  classical
  exact ∑ j : Fin (Fintype.card ι), if (j : ℕ) < k then m ((Fintype.equivFin ι).symm j) else 0

/-- The left-closed quantile rule: the tag `e⁻¹ k` for the least `k` with `u < S (k+1)`, a fixed tag if
there is none. -/
def quantile {ι : Type} [Fintype ι] [Nonempty ι] (m : ι → ℝ) (u : ℝ) : ι := by
  classical
  exact if h : ∃ j : Fin (Fintype.card ι), u < partialMass m (j + 1) then
    (Fintype.equivFin ι).symm
      ((Finset.univ.filter fun j : Fin (Fintype.card ι) => u < partialMass m (j + 1)).min'
        (by obtain ⟨j, hj⟩ := h; exact ⟨j, by simp [hj]⟩))
  else Classical.arbitrary ι

/-- The rule depends on the masses only: equal masses give equal tags. -/
theorem quantile_congr {ι : Type} [Fintype ι] [Nonempty ι] {m m' : ι → ℝ} (h : ∀ i, m i = m' i)
    (u : ℝ) : quantile m u = quantile m' u := by
  rw [show m = m' from funext h]

/-- **T6.0a (law of the sampler).** For nonnegative masses with sum one, the image of the uniform law on
`[0,1]` under `u ↦ quantile m u` is `∑ᵢ m i δᵢ` ("The interval lengths give
the finite law"). -/
def QuantileLaw.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (m : ι → ℝ),
    (∀ i, 0 ≤ m i) → ∑ i, m i = 1 →
      (volume : Measure unitInterval).map (fun u : unitInterval => quantile m (u : ℝ)) =
        ∑ i, ENNReal.ofReal (m i) • Measure.dirac i

/-- **T6.0b (measurability of the sampler).** If every mass depends measurably on a parameter `x`, then
`(x, u) ↦ quantile (m x) u` is jointly measurable ("This is jointly Borel
because each comparison has a Borel side"). -/
def QuantileMeas.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (ι : Type) [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (m : X → ι → ℝ),
    (∀ i, Measurable fun x => m x i) →
      Measurable fun p : X × unitInterval => quantile (m p.1) (p.2 : ℝ)

end Bridge
