module

public import KPZ.Defs.TrialOperators

/-! The truncated measure polynomial from Step 2 of the proof of Theorem 6.4.
The transfer maps act from later to earlier smoothing times. Each coefficient keeps
the size of its output tuple while the inputs grow by two positions per degree. -/

open MeasureTheory

namespace KPZ.Expansion

/-- Apply the interval operators through the specified number of intervals,
starting with measures `B` at the terminal time. -/
@[expose] public noncomputable def intervalCoefficient
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (m : ℕ) → PositionMeasures m) (i : ℕ) :
    (length m degree : ℕ) → PositionMeasures m
  | 0, m, degree => if degree = 0 then B m else 0
  | length + 1, m, degree =>
    ∑ a ∈ Finset.range (degree + 1),
      F i m a (intervalCoefficient F B (i + 1) length (m + 2 * a) (degree - a))

/-- The output map at the left endpoint collects the remaining degree. -/
@[expose] public noncomputable def observationPolynomialCoefficient {m : ℕ}
    (F : ℕ → (p a : ℕ) → PositionMeasures (p + 2 * a) →ₗ[ℝ] PositionMeasures p)
    (O : (a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (p : ℕ) → PositionMeasures p) (N degree : ℕ) : PositionMeasures m :=
  ∑ a ∈ Finset.range (degree + 1),
    O a (intervalCoefficient F B 0 N (m + 2 * a) (degree - a))

public theorem observationPolynomialCoefficient_zero {m : ℕ}
    (F : ℕ → (p a : ℕ) → PositionMeasures (p + 2 * a) →ₗ[ℝ] PositionMeasures p)
    (O : (a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (p : ℕ) → PositionMeasures p) (N : ℕ) :
    observationPolynomialCoefficient F O B N 0 =
      O 0 (intervalCoefficient F B 0 N (m + 2 * 0) 0) := by
  simp only [observationPolynomialCoefficient, zero_add, Finset.sum_range_one, Nat.sub_zero]

private theorem sum_range_triangular {E : Type*} [AddCommMonoid E]
    (K : ℕ) (g : ℕ → ℕ → E) :
    (∑ j ∈ Finset.range (K + 1), ∑ a ∈ Finset.range (j + 1), g a (j - a)) =
      ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K - a + 1), g a b := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p hp q hq he
    simp only [Finset.mem_sigma, Finset.mem_range] at hp hq
    have ha := congrArg Sigma.fst he
    have hb := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) he
    obtain ⟨p₁,p₂⟩ := p
    obtain ⟨q₁,q₂⟩ := q
    simp only at *
    congr; omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simp only [Nat.add_sub_cancel_left]
  · intro p hp
    rfl

/-- An interval step used on a degree-`K` polynomial leaves degree `K-a`
for the suffix after an insertion of degree `a`. -/
public theorem expansionPolynomial_interval_succ
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (m : ℕ) → PositionMeasures m) (i length m K : ℕ) (u : ℝ) :
    expansionPolynomial K u (intervalCoefficient F B i (length + 1) m) =
      ∑ a ∈ Finset.range (K + 1), u ^ a • F i m a
        (expansionPolynomial (K - a) u (intervalCoefficient F B (i + 1) length (m + 2 * a))) := by
  unfold expansionPolynomial
  calc
    _ = ∑ j ∈ Finset.range (K + 1), ∑ a ∈ Finset.range (j + 1),
          u ^ a • (u ^ (j - a) • F i m a
            (intervalCoefficient F B (i + 1) length (m + 2 * a) (j - a))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalCoefficient, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [smul_smul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
    _ = _ := by
      rw [sum_range_triangular K (fun a b =>
        u ^ a • (u ^ b • F i m a (intervalCoefficient F B (i + 1) length (m + 2 * a) b)))]
      simp only [map_sum, map_smul, Finset.smul_sum]

/-- The output expansion uses the same degree truncation as an interval step. -/
public theorem expansionPolynomial_output {m : ℕ}
    (F : ℕ → (p a : ℕ) → PositionMeasures (p + 2 * a) →ₗ[ℝ] PositionMeasures p)
    (O : (a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (p : ℕ) → PositionMeasures p) (N K : ℕ) (u : ℝ) :
    expansionPolynomial K u (observationPolynomialCoefficient F O B N) =
      ∑ a ∈ Finset.range (K + 1), u ^ a • O a
        (expansionPolynomial (K - a) u (intervalCoefficient F B 0 N (m + 2 * a))) := by
  unfold expansionPolynomial
  calc
    _ = ∑ j ∈ Finset.range (K + 1), ∑ a ∈ Finset.range (j + 1),
          u ^ a • (u ^ (j - a) • O a
            (intervalCoefficient F B 0 N (m + 2 * a) (j - a))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [observationPolynomialCoefficient, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [smul_smul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
    _ = _ := by
      rw [sum_range_triangular K (fun a b =>
        u ^ a • (u ^ b • O a (intervalCoefficient F B 0 N (m + 2 * a) b)))]
      simp only [map_sum, map_smul, Finset.smul_sum]

public theorem expansionPolynomial_interval_nil
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (m : ℕ) → PositionMeasures m) (i m K : ℕ) (u : ℝ) :
    expansionPolynomial K u (intervalCoefficient F B i 0 m) = B m := by
  unfold expansionPolynomial
  rw [Finset.sum_eq_single 0]
  · simp only [intervalCoefficient, ↓reduceIte, pow_zero, one_smul]
  · intro j _ hj
    simp only [intervalCoefficient, ite_eq_right hj, smul_zero]
  · simp only [Finset.mem_range, Nat.zero_lt_succ, not_true_eq_false, false_implies]

end KPZ.Expansion
