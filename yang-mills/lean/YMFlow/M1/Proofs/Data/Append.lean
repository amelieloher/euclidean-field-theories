module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import YMFlow.Lib.Series.Series01

/-!
# The union of two decompositions

`S̄_m(exp(sA))` is decomposed into the terms of `Ē_m` and those of `β W̃_m` (note, proof of 6.4(c)): the
union keeps `TorusTermwise` and (e.everyfield) (with the constant `2C`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ}

theorem everyFieldSum_append {R : Type} [CommRing R] [DecidableEq R] [CoordAbs R] (d₁ d₂ : Decomp R N)
    (A : Field R (Lie N)) (e : Link R) (R' : ℝ) (j : ℕ) :
    everyFieldSum (d₁.append d₂) A e R' j = everyFieldSum d₁ A e R' j + everyFieldSum d₂ A e R' j := by
  classical
  unfold everyFieldSum
  set P : (d₁.append d₂).ι → Prop := fun i => e ∈ (d₁.append d₂).supp i ∧
    ∃ f ∈ (d₁.append d₂).supp i, R' ≤ (ldist e f : ℝ) with hP
  set g : (d₁.append d₂).ι → ℝ≥0∞ := fun i => ∑' es : Fin j → Link R,
    dirDerivSup ((d₁.append d₂).term i) A (Fin.cons e es : Fin (j + 1) → Link R) with hg
  have h0 := Lib.Series.tsum_subtype_ite P g
  have h1 := Lib.Series.tsum_subtype_ite (fun i : d₁.ι => e ∈ d₁.supp i ∧ ∃ f ∈ d₁.supp i, R' ≤ (ldist e f : ℝ))
    (fun i => ∑' es : Fin j → Link R, dirDerivSup (d₁.term i) A (Fin.cons e es : Fin (j + 1) → Link R))
  have h2 := Lib.Series.tsum_subtype_ite (fun i : d₂.ι => e ∈ d₂.supp i ∧ ∃ f ∈ d₂.supp i, R' ≤ (ldist e f : ℝ))
    (fun i => ∑' es : Fin j → Link R, dirDerivSup (d₂.term i) A (Fin.cons e es : Fin (j + 1) → Link R))
  show ∑' i : {i : (d₁.append d₂).ι // P i}, g i.1 = _
  rw [h0, h1, h2]
  change ∑' i : d₁.ι ⊕ d₂.ι, (if P i then g i else 0) = _
  exact Summable.tsum_sum ENNReal.summable ENNReal.summable

theorem dirDeriv_add_of_smooth {R : Type} [CommRing R] [DecidableEq R] {f₁ f₂ : Field R (Lie N) → ℝ}
    (h₁ : SmoothSlices 6 f₁) (h₂ : SmoothSlices 6 f₂) {j : ℕ} (hj : j ≤ 6) (A : Field R (Lie N))
    (es : Fin j → Link R) (Xs : Fin j → Lie N) :
    dirDeriv (fun A => f₁ A + f₂ A) A es Xs = dirDeriv f₁ A es Xs + dirDeriv f₂ A es Xs := by
  unfold dirDeriv
  have hj' : (j : WithTop ℕ∞) ≤ ((6 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
  have := iteratedFDeriv_add_apply (i := j) (((h₁ j A es Xs).of_le hj').contDiffAt (x := 0))
    (((h₂ j A es Xs).of_le hj').contDiffAt (x := 0))
  rw [show (fun t : Fin j → ℝ => (fun A => f₁ A + f₂ A) (A + ∑ i, t i • atLink (es i) (Xs i))) =
    (fun t : Fin j → ℝ => f₁ (A + ∑ i, t i • atLink (es i) (Xs i))) +
      (fun t : Fin j → ℝ => f₂ (A + ∑ i, t i • atLink (es i) (Xs i))) from rfl, this]
  rfl

theorem torusTermwise_append {L : ℕ+} {d₁ d₂ : Decomp (Torus L) N}
    {f₁ f₂ : Field (Torus L) (Lie N) → ℝ} (h₁ : Data.TorusTermwise d₁ f₁)
    (h₂ : Data.TorusTermwise d₂ f₂) :
    Data.TorusTermwise (d₁.append d₂) (fun A => f₁ A + f₂ A) := by
  obtain ⟨r₁, s₁, t₁, u₁⟩ := h₁
  obtain ⟨r₂, s₂, t₂, u₂⟩ := h₂
  have hr : (d₁.append d₂).RealizesOn Set.univ (fun A => f₁ A + f₂ A) := by
    intro A hA
    exact ⟨Summable.sum _ (r₁ A hA).1 (r₂ A hA).1, HasSum.sum (r₁ A hA).2 (r₂ A hA).2⟩
  have hs : SmoothSlices 6 (fun A => f₁ A + f₂ A) := fun k A es Xs => (s₁ k A es Xs).add (s₂ k A es Xs)
  have ht : ∀ i, SmoothSlices 6 ((d₁.append d₂).term i) := by
    rintro (i | i)
    · exact t₁ i
    · exact t₂ i
  refine ⟨hr, hs, ht, ?_⟩
  intro j hj1 hj6 A es Xs
  have hs' := (u₁ j hj1 hj6 A es Xs)
  have hs'' := (u₂ j hj1 hj6 A es Xs)
  refine ⟨Summable.sum _ hs'.1 hs''.1, ?_⟩
  rw [dirDeriv_add_of_smooth s₁ s₂ hj6]
  exact HasSum.sum hs'.2 hs''.2

theorem EveryFieldAt.mono {R : Type} [CommRing R] [DecidableEq R] [CoordAbs R] {c C C' β : ℝ}
    {d : Decomp R N} (h : EveryFieldAt c C β d) (hC : C ≤ C') (hC0 : 0 ≤ C) (hβ : 1 ≤ β) :
    EveryFieldAt c C' β d := by
  refine ⟨h.1, fun A e R' hR j hj => (h.2 A e R' hR j hj).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : β ^ C ≤ β ^ C' := Real.rpow_le_rpow_of_exponent_le hβ hC
  have h2 : 0 ≤ β ^ C := by positivity
  have h3 : 0 ≤ Real.exp (-(c * R') / (1 + Real.log β ^ 2)) := (Real.exp_pos _).le
  have h4 : 0 ≤ C * β ^ C := mul_nonneg hC0 h2
  calc C * β ^ C * Real.exp (-(c * R') / (1 + Real.log β ^ 2))
      ≤ C' * β ^ C' * Real.exp (-(c * R') / (1 + Real.log β ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ h3
        exact mul_le_mul hC h1 h2 (hC0.trans hC)

theorem EveryFieldAt.append {R : Type} [CommRing R] [DecidableEq R] [CoordAbs R] {c C β : ℝ}
    {d₁ d₂ : Decomp R N} (h₁ : EveryFieldAt c C β d₁) (h₂ : EveryFieldAt c C β d₂) (hC0 : 0 ≤ C)
    (hβ : 1 ≤ β) : EveryFieldAt c (2 * C) β (d₁.append d₂) := by
  refine ⟨?_, fun A e R' hR j hj => ?_⟩
  · rintro (i | i)
    · exact h₁.1 i
    · exact h₂.1 i
  · rw [everyFieldSum_append]
    refine (add_le_add (h₁.2 A e R' hR j hj) (h₂.2 A e R' hR j hj)).trans ?_
    have h2 : 0 ≤ C * β ^ C := mul_nonneg hC0 (by positivity)
    have h3 : 0 ≤ Real.exp (-(c * R') / (1 + Real.log β ^ 2)) := (Real.exp_pos _).le
    rw [← ENNReal.ofReal_add (mul_nonneg h2 h3) (mul_nonneg h2 h3)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : β ^ C ≤ β ^ (2 * C) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
    calc C * β ^ C * Real.exp (-(c * R') / (1 + Real.log β ^ 2)) +
          C * β ^ C * Real.exp (-(c * R') / (1 + Real.log β ^ 2))
        = 2 * C * β ^ C * Real.exp (-(c * R') / (1 + Real.log β ^ 2)) := by ring
      _ ≤ 2 * C * β ^ (2 * C) * Real.exp (-(c * R') / (1 + Real.log β ^ 2)) := by gcongr

end YMFlow.M1.Data
