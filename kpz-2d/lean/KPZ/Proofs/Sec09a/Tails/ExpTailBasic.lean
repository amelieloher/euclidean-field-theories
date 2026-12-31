module

public import Mathlib.MeasureTheory.Measure.Prod
public import KPZ.Proofs.Sec09a.Tails.ExpMeasureFacts
import Mathlib.Analysis.Convex.Continuous

/-!
# Lemma 9.2: the upper tail of `Y + E`

`tailG P Y z = (P ⊗ Exp(1))[Y + E ≥ z]`, the function whose logarithm is assumed concave in
`ExponentialTail.partA.Stmt` and `partB.Stmt` (Lemma 9.2). Basic facts:
`tailG > 0` (`Y` is finite and `E` is unbounded), `tailG z ≥ P[Y ≥ z]` (`E ≥ 0`),
`tailG` is at most `P[Y ∈ A] + e^{-b}` when `Y + E ≥ x` forces `Y ∈ A` or `E ≥ b`, and
continuity of `tailG` from the concavity of its logarithm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace KPZ.Tails

variable {Ω : Type} [MeasurableSpace Ω]

/-- `(P ⊗ Exp(1))[Y + E ≥ z]`. -/
noncomputable def tailG (P : Measure Ω) (Y : Ω → ℝ) (z : ℝ) : ℝ :=
  ((P.prod (expMeasure 1)) {q | z ≤ Y q.1 + q.2}).toReal

variable {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

theorem tailG_le_one (z : ℝ) : tailG P Y z ≤ 1 := measureReal_le_one

theorem tailG_anti : Antitone (tailG P Y) := by
  intro a b hab
  exact measureReal_mono (fun q (hq : b ≤ Y q.1 + q.2) => (show a ≤ Y q.1 + q.2 by linarith))

theorem tailG_ge (z : ℝ) : P.real {ω | z ≤ Y ω} ≤ tailG P Y z := by
  have h1 : (P.prod (expMeasure 1)) ({ω | z ≤ Y ω} ×ˢ Ici 0) = P {ω | z ≤ Y ω} := by
    rw [Measure.prod_prod, expMeasure_Ici_zero, mul_one]
  have h2 : {ω | z ≤ Y ω} ×ˢ Ici (0 : ℝ) ⊆ {q : Ω × ℝ | z ≤ Y q.1 + q.2} := by
    rintro ⟨ω, e⟩ ⟨h3, h4⟩
    have h3' : z ≤ Y ω := h3
    have h4' : (0 : ℝ) ≤ e := h4
    show z ≤ Y ω + e
    linarith
  have h5 := measure_mono (μ := P.prod (expMeasure 1)) h2
  rw [h1] at h5
  exact ENNReal.toReal_mono (measure_ne_top _ _) h5

theorem tailG_pos (z : ℝ) : 0 < tailG P Y z := by
  have hK : ∃ K : ℕ, 0 < P {ω | -(K : ℝ) ≤ Y ω} := by
    by_contra hcon
    push Not at hcon
    have h0 : P (⋃ K : ℕ, {ω | -(K : ℝ) ≤ Y ω}) = 0 :=
      measure_iUnion_null fun K => nonpos_iff_eq_zero.1 (hcon K)
    have : (⋃ K : ℕ, {ω | -(K : ℝ) ≤ Y ω}) = univ := by
      ext ω
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨K, hK⟩ := exists_nat_ge (-(Y ω))
      exact ⟨K, by show -(K : ℝ) ≤ Y ω; linarith⟩
    rw [this, measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨K, hK⟩ := hK
  have h2 : {ω | -(K : ℝ) ≤ Y ω} ×ˢ Ici (z + K) ⊆ {q : Ω × ℝ | z ≤ Y q.1 + q.2} := by
    rintro ⟨ω, e⟩ ⟨h3, h4⟩
    have h3' : -(K : ℝ) ≤ Y ω := h3
    have h4' : z + K ≤ e := h4
    show z ≤ Y ω + e
    linarith
  have h5 : 0 < (P.prod (expMeasure 1)) ({ω | -(K : ℝ) ≤ Y ω} ×ˢ Ici (z + K)) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hK.ne' (expMeasure_Ici_pos _).ne'
  exact ENNReal.toReal_pos (lt_of_lt_of_le h5 (measure_mono h2)).ne' (measure_ne_top _ _)

/-- If `Y + E ≥ x` forces `Y ∈ A` or `E ≥ b`, then `(P ⊗ Exp)[Y + E ≥ x] ≤ P[Y ∈ A] + e^{-b}`. -/
theorem tailG_le_add {A : Set ℝ} {x b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a e : ℝ, x ≤ a + e → a ∈ A ∨ b ≤ e) :
    tailG P Y x ≤ P.real (Y ⁻¹' A) + Real.exp (-b) := by
  have h1 : {q : Ω × ℝ | x ≤ Y q.1 + q.2} ⊆
      (Y ⁻¹' A) ×ˢ (univ : Set ℝ) ∪ (univ : Set Ω) ×ˢ Ici b := by
    rintro ⟨ω, e⟩ hq
    rcases h (Y ω) e hq with h2 | h2
    · exact Or.inl ⟨h2, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, h2⟩
  have h2 := measureReal_mono (μ := P.prod (expMeasure 1)) h1 (by finiteness)
  have h3 := measureReal_union_le (μ := P.prod (expMeasure 1)) ((Y ⁻¹' A) ×ˢ (univ : Set ℝ))
    ((univ : Set Ω) ×ˢ Ici b)
  rw [measureReal_prod_prod, measureReal_prod_prod] at h3
  simp only [probReal_univ, mul_one, one_mul, expMeasure_Ici_real hb] at h3
  unfold tailG
  exact h2.trans h3

/-- Continuity of `tailG` from the concavity of its logarithm. -/
theorem tailG_continuous
    (hconc : ConcaveOn ℝ univ (fun z => Real.log (tailG P Y z))) : Continuous (tailG P Y) := by
  have hc : Continuous fun z => Real.log (tailG P Y z) :=
    continuousOn_univ.1 (hconc.continuousOn isOpen_univ)
  have : tailG P Y = fun z => Real.exp (Real.log (tailG P Y z)) := by
    funext z; rw [Real.exp_log (tailG_pos z)]
  rw [this]
  exact Real.continuous_exp.comp hc

end KPZ.Tails
