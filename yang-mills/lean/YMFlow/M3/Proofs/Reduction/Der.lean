module

public import YMFlow.M3.Proofs.Reduction.Kn
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# l.reduction, helper: derivatives of truncated power series

`HD f f' r`: every coefficient of the `T3`-valued `f` has the derivative `f'` at `r`. Sums, products, and sums of
series with a summable majorant of the derivatives; the derivative of `r ↦ χ_{e^r}`.
-/

@[expose] public section

noncomputable section

open Set

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

/-- The coefficients of `f` have the derivatives `f'` at `r`. -/
def HD (f : ℝ → Lib.Ward.T3) (f' : Lib.Ward.T3) (r : ℝ) : Prop := ∀ m : Fin 3, HasDerivAt (fun r => f r m) (f' m) r

variable {f g : ℝ → Lib.Ward.T3} {a b : Lib.Ward.T3} {r : ℝ}

theorem HD.add (hf : HD f a r) (hg : HD g b r) : HD (fun r => f r + g r) (a + b) r := fun m => (hf m).add (hg m)

theorem HD.sub (hf : HD f a r) (hg : HD g b r) : HD (fun r => f r - g r) (a - b) r := fun m => (hf m).sub (hg m)

theorem HD.const_smul (hf : HD f a r) (c : ℝ) : HD (fun r => c • f r) (c • a) r := fun m => (hf m).const_mul c

theorem HD.const (c : Lib.Ward.T3) (r : ℝ) : HD (fun _ => c) 0 r := fun _ => hasDerivAt_const _ _

theorem HD.congr (hf : HD f a r) (e : a = b) : HD f b r := e ▸ hf

theorem HD.mul (hf : HD f a r) (hg : HD g b r) : HD (fun r => f r * g r) (a * g r + f r * b) r := by
  have h0 : HasDerivAt (fun r => (f r * g r) 0) ((a * g r + f r * b) 0) r :=
    ((hf 0).mul (hg 0)).congr_deriv (by simp only [Lib.Ward.T3.add_apply, Lib.Ward.T3.mul_apply0])
  have h1 : HasDerivAt (fun r => (f r * g r) 1) ((a * g r + f r * b) 1) r :=
    (((hf 0).mul (hg 1)).add ((hf 1).mul (hg 0))).congr_deriv
      (by simp only [Lib.Ward.T3.add_apply, Lib.Ward.T3.mul_apply1]; ring)
  have h2 : HasDerivAt (fun r => (f r * g r) 2) ((a * g r + f r * b) 2) r :=
    ((((hf 0).mul (hg 2)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 0))).congr_deriv
      (by simp only [Lib.Ward.T3.add_apply, Lib.Ward.T3.mul_apply2]; ring)
  intro m
  fin_cases m
  · exact h0
  · exact h1
  · exact h2

theorem HD.smul {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' r) (hf : HD f a r) :
    HD (fun r => φ r • f r) (φ' • f r + φ r • a) r := fun m => by
  have := hφ.mul (hf m)
  simp only [Lib.Ward.T3.add_apply, Lib.Ward.T3.smul_apply]
  exact this

/-- The affine line `c + (r - r₀)d`. -/
theorem HD.aff (c d : Lib.Ward.T3) (r₀ r : ℝ) : HD (fun r => c + (r - r₀) • d) d r := fun m => by
  simp only [Lib.Ward.T3.add_apply, Lib.Ward.T3.smul_apply]
  have := ((hasDerivAt_id r).sub_const r₀).mul_const (d m)
  simpa using this.const_add (c m)

/-- **Sums of series.** -/
theorem HD.tsum {ι : Type} {F F' : ℝ → ι → Lib.Ward.T3} {u : ι → ℝ} (hu : Summable u) {a b r₀ : ℝ} (hr : r₀ ∈ Ioo a b)
    (hF : ∀ i, ∀ r ∈ Ioo a b, HD (F · i) (F' r i) r) (hb : ∀ i, ∀ r ∈ Ioo a b, Lib.Ward.n3 (F' r i) ≤ u i)
    (hs : Lib.Ward.Sm (F r₀)) : HD (fun r => ∑' i, F r i) (∑' i, F' r₀ i) r₀ := by
  have hg' : ∀ (m : Fin 3) i, ∀ r ∈ Ioo a b, ‖F' r i m‖ ≤ u i := fun m i r h =>
    (Real.norm_eq_abs _ ▸ Lib.Ward.abs_le_n3 _ _).trans (hb i r h)
  have hsum : ∀ r ∈ Ioo a b, Summable (F r) := fun r h => Lib.Ward.T3.summable_iff.2 fun m =>
    summable_of_summable_hasDerivAt_of_isPreconnected (g := fun i r => F r i m) (g' := fun i r => F' r i m) hu
      isOpen_Ioo isPreconnected_Ioo (fun i r h => hF i r h m) (hg' m) hr (hs.abs m).of_abs h
  have hs' : Summable (F' r₀) := (Lib.Ward.Sm.of_le hu fun i => hb i r₀ hr).summable
  intro m
  have d := hasDerivAt_tsum_of_isPreconnected (g := fun i r => F r i m) (g' := fun i r => F' r i m) hu isOpen_Ioo isPreconnected_Ioo (fun i r h => hF i r h m) (hg' m) hr
    (hs.abs m).of_abs hr
  rw [Lib.Ward.T3.tsum_apply hs']
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr] with r h
  exact Lib.Ward.T3.tsum_apply (hsum r h) m

/-! ## The cutoff -/

section Chi

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ)
include hχ

/-- `∂_r χ_{e^r} = -2χ^{⟨1⟩}_{e^r}`. -/
theorem hasDerivAt_chiR (x : Dir → ℝ) (r : ℝ) :
    HasDerivAt (fun r => chiR χ (Real.exp r) x) (-2 * chiBr χ (Real.exp r) 1 x) r := by
  have q : ∀ r : ℝ, esq x / Real.exp r ^ 2 = esq x * Real.exp (-2 * r) := fun r => by
    rw [div_eq_mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 2
    push_cast; ring
  have e : (fun r => chiR χ (Real.exp r) x) = fun r => χ (esq x * Real.exp (-2 * r)) := funext fun r => by
    rw [chiR, q]
  have hs : HasDerivAt (fun r => esq x * Real.exp (-2 * r)) (esq x * (Real.exp (-2 * r) * (-2))) r :=
    (((hasDerivAt_id r).const_mul (-2)).exp.congr_deriv (by simp)).const_mul _
  have hc : HasDerivAt χ (deriv χ (esq x * Real.exp (-2 * r))) (esq x * Real.exp (-2 * r)) :=
    (hχ.1.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [e]
  refine (hc.comp r hs).congr_deriv ?_
  simp only [chiBr, iteratedDeriv_one, pow_one, q]
  ring

/-- `χ^{⟨1⟩}_R` is bounded, and vanishes outside the ball of radius `2R`. -/
theorem chiBr_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∀ x : Dir → ℝ,
    |chiBr χ R 1 x| ≤ B ∧ (2 * R < enorm4 x → chiBr χ R 1 x = 0) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (hχ.1.continuous_deriv (by simp)).continuousOn
  have z : ∀ s, 4 < s → deriv χ s = 0 := fun s hs => by
    have : χ =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hs] with y hy
      exact hχ.2.2.2 y hy.le
    rw [this.deriv_eq]; simp
  refine ⟨4 * max B 0, by positivity, fun R hR x => ?_⟩
  have s0 : 0 ≤ esq x / R ^ 2 := div_nonneg (Lib.Misc.esq_nonneg x) (sq_nonneg R)
  simp only [chiBr, iteratedDeriv_one, pow_one]
  by_cases h4 : esq x / R ^ 2 ≤ 4
  · refine ⟨?_, fun h => ?_⟩
    · rw [abs_mul, abs_of_nonneg s0]
      have := hB _ ⟨s0, h4⟩
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul h4 (this.trans (le_max_left _ _)) (abs_nonneg _) (by norm_num)
    · exfalso
      rw [Lib.Misc.esq_eq_sq, div_le_iff₀ (by positivity)] at h4
      nlinarith [Lib.Misc.enorm4_nonneg x]
  · rw [z _ (not_le.1 h4), mul_zero, abs_zero]
    exact ⟨by positivity, fun _ => rfl⟩

end Chi

end YMFlow.M3.Proofs.Reduction
