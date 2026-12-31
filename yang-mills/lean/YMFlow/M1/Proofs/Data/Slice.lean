module

public import YMFlow.Lib.OneStep.XU1
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc20
import YMFlow.Lib.Misc.Misc27
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart07

/-!
# Slices of functions of `exp(sA)`: smoothness and the bound of 6.4(e)

For `f` on the fields of a lattice `S`, a link map `τ : Link S → Link R`, a field `A` of `R`, links
`e_i` and directions `X_i` the slice is
`t ↦ f((exp(s(A + Σ t_i X_i δ_{e_i}))) ∘ τ)`. If `f` depends on the links of `Y` (`slice_dep`), or if
`τ = id` and all `e_i` lie in `Y` (`slice_sub`), the slice is near `0` the composite `g ∘ h` of
`Data/Core.lean` with `g = chart f Y (exp(sA) ∘ τ)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ}

/-- The slice of a function of the fields on `R`, in the directions of links in `X`. -/
theorem slice_sub (hS : Facts.SU.Stmt N) {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → ∀ s : ℝ, 0 < s → s ≤ 2 → ∀ A : Lie N,
      ContDiffAt ℝ i (Lib.Misc.logExp s A) 0 ∧ ‖iteratedFDeriv ℝ i (Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    {R : Type} [CommRing R] [DecidableEq R]
    (f : Field R (SU N) → ℝ) (X : Finset (Link R)) {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (A : Field R (Lie N)) {k : ℕ} (es : Fin k → Link R) (hes : ∀ i, es i ∈ X) (Xs : Fin k → Lie N)
    {r : ℝ} (hr : 0 ≤ r) (hXs : ∀ i, ‖Xs i‖ ≤ r)
    (hf : ContDiffAt ℝ j (chart f X (expField (s • A))) 0) :
    ContDiffAt ℝ j (Lib.Misc.sliceFn f id s A es Xs) 0 ∧
    ‖iteratedFDeriv ℝ j (Lib.Misc.sliceFn f id s A es Xs) 0‖ ≤
      j.factorial * (∑ i ∈ Finset.Icc 1 j, ‖derivX f X (expField (s • A)) i‖) *
        (Cm * (k * r) * s) ^ j := by
  classical
  let V0 : Field R (SU N) := expField (s • A)
  let A' : ↥X → Lie N := fun y => A y.1
  let ℓ : ↥X → (Fin k → ℝ) →L[ℝ] Lie N := fun y => Lib.Misc.ellMap id es Xs y.1
  have hev : Lib.Misc.sliceFn f id s A es Xs =ᶠ[nhds 0] (chart f X V0) ∘ Lib.SUChart.hmap s A' ℓ := by
    have hall : ∀ᶠ t in nhds (0 : Fin k → ℝ), ∀ y : ↥X, expSU (Lib.Misc.logExp s (A' y) (ℓ y t)) =
        expSU (s • (A' y + ℓ y t)) * expSU (-(s • A' y)) := by
      rw [Filter.eventually_all]
      intro y
      exact Lib.Misc.eventually_exp_logExp hS (fun t => ℓ y t) 0 (ℓ y).continuous.continuousAt (map_zero _) s
        (A' y)
    filter_upwards [hall] with t ht
    show f _ = f _
    congr 1
    funext y
    by_cases hy : y ∈ X
    · have h1 := Lib.Misc.coord_eq (ht ⟨y, hy⟩)
      have h2 : ℓ ⟨y, hy⟩ t = (∑ i, t i • atLink (es i) (Xs i)) y := Lib.Misc.ellMap_apply id es Xs y t
      simp only [expMul, extendZero, dif_pos hy, Lib.SUChart.hmap, V0, expField, Pi.smul_apply]
      rw [h1, h2]
      simp [A']
    · have h2 : (∑ i, t i • atLink (es i) (Xs i)) y = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, atLink, Pi.single_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : y ≠ es i := fun h => hy (h ▸ hes i)
        simp [this]
      simp only [expMul, extendZero, dif_neg hy, V0, expField, Pi.smul_apply, Pi.add_apply, h2,
        add_zero, id]
      have : expSU (0 : Lie N) = 1 := Lib.SUChart.expSU_zero'
      simp [this]
  have hρ : ∀ y, ‖ℓ y‖ ≤ k * r := fun y => Lib.Misc.norm_ellMap_le id es Xs hXs y.1
  have hρ0 : (0 : ℝ) ≤ k * r := by positivity
  exact Lib.OneStep.slice_of_eventuallyEq hS hCm1 hCm (chart f X V0) hj1 hj6 hf hs0 (hs1.trans one_le_two) A' ℓ hρ0 hρ _ hev

end YMFlow.M1.Data
