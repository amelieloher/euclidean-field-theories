module

public import Phi44.Proofs.S1314.Cubic.EnergyNorms
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm

/-!
# Summing bounds over response rows

The sum of squared row bounds controls the full field. Equal row
sizes yield the inverse square of the side in four dimensions,
as in paper line 4295.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

public theorem field_norm_from_rows {X I : Type} [Fintype I] {μ : Measure (X → ℝ)}
    {F : (X → ℝ) → I → ℂ} (hF : ∀ i, MemLp (fun φ => F φ i) 2 μ)
    {A : I → ℝ} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hrows : ∀ i, cubicNorm μ (fun z => F z i) ≤ C * A i)
    (hsum : ∑ i, A i ^ 2 ≤ B ^ 2) :
    cubicFieldNorm μ F ≤ C * B := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC hB)).mp
  change cubicFieldNorm μ F ^ 2 ≤ (C * B) ^ 2
  rw [cubic_fieldNorm_sq_sum hF, mul_pow]
  calc
    _ ≤ ∑ i, (C * A i) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrows i) _
    _ = C ^ 2 * ∑ i, A i ^ 2 := by simp_rw [mul_pow, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

public theorem field_norm_sq_rows {X I J : Type} [Fintype I] [Fintype J] {μ : Measure (X → ℝ)}
    {F : (X → ℝ) → I → J → ℂ} (hF : ∀ i j, MemLp (fun φ => F φ i j) 2 μ) :
    (∑ i, cubicFieldNorm μ (fun φ j => F φ i j) ^ 2) =
      cubicFieldNorm μ (fun φ (p : I × J) => F φ p.1 p.2) ^ 2 := by
  rw [cubic_fieldNorm_sq_sum (fun p : I × J => hF p.1 p.2), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => cubic_fieldNorm_sq_sum (hF i)

private theorem sum_const_torus {L : ℕ} [NeZero L] (d : ℝ) :
    (∑ _ : TorusSite L, d) = (L : ℝ) ^ 4 * d := by
  have hc : (Fintype.card (TorusSite L) : ℝ) = (L : ℝ) ^ 4 := by
    simp [TorusSite, Fintype.card_pi, ZMod.card]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]

public theorem torus_row_budgets {L : ℕ} [NeZero L] {s u : TorusSite L → ℝ}
    {R δ A B : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hs : ∀ x, 0 ≤ s x) (hu : ∀ x, 0 ≤ u x)
    (hsum : ∑ x, s x ^ 2 ≤ (A * δ) ^ 2)
    (husum : ∑ x, u x ^ 2 ≤ (B * (δ / R)) ^ 2) (hR₀ : R ≠ 0) :
    let a (x : TorusSite L) := s x + R * u x + δ / (L : ℝ) ^ 2
    let C := Real.sqrt (3 * (A ^ 2 + B ^ 2 + 1))
    (∀ x, 0 < a x ∧ s x ≤ a x ∧ u x ≤ a x / R) ∧
    (∑ x, a x ^ 2) ≤ (C * δ) ^ 2 := by
  intro a C
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have he : 0 < δ / (L : ℝ) ^ 2 := by positivity
  have hus : (∑ x, R ^ 2 * u x ^ 2) ≤ (B * δ) ^ 2 := by
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left husum (sq_nonneg R)).trans_eq ?_
    field_simp
  have hvol : (∑ _ : TorusSite L, (δ / (L : ℝ) ^ 2) ^ 2) = δ ^ 2 := by
    rw [sum_const_torus]
    field_simp
  refine ⟨fun x => ⟨add_pos_of_nonneg_of_pos (add_nonneg (hs x) (mul_nonneg hR (hu x))) he, ?_, ?_⟩, ?_⟩
  · exact (le_add_of_nonneg_right (mul_nonneg hR (hu x))).trans (le_add_of_nonneg_right he.le)
  · apply (le_div_iff₀ (lt_of_le_of_ne hR hR₀.symm)).mpr
    change u x * R ≤ s x + R * u x + δ / (L : ℝ) ^ 2
    linarith only [hs x, he]
  · have hh (x : TorusSite L) :
        a x ^ 2 ≤ 3 * (s x ^ 2 + R ^ 2 * u x ^ 2 + (δ / (L : ℝ) ^ 2) ^ 2) := by
      dsimp only [a]
      nlinarith only [sq_nonneg (s x - R * u x), sq_nonneg (s x - δ / (L : ℝ) ^ 2),
        sq_nonneg (R * u x - δ / (L : ℝ) ^ 2)]
    refine (Finset.sum_le_sum fun x _ => hh x).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hvol, mul_pow,
      show C ^ 2 = 3 * (A ^ 2 + B ^ 2 + 1) from Real.sq_sqrt (by positivity)]
    calc
      _ ≤ 3 * ((A * δ) ^ 2 + (B * δ) ^ 2 + δ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add hsum hus) _) (by norm_num)
      _ = _ := by ring

public theorem constant_torus_row_le {L : ℕ} [NeZero L] {A : TorusSite L → ℝ} {C : ℝ}
    (hA : ∀ x, 0 ≤ A x) (hC : 0 ≤ C) (h : ∑ x, A x ^ 2 ≤ C ^ 2)
    (heq : ∀ x y, A x = A y) (x : TorusSite L) : A x ≤ C / (L : ℝ) ^ 2 := by
  have hL : 0 < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
  have hh : (∑ y, A y ^ 2) = ∑ _ : TorusSite L, A x ^ 2 :=
    Finset.sum_congr rfl fun y _ => congrArg (· ^ (2 : ℕ)) (heq y x)
  rw [hh, sum_const_torus] at h
  apply (le_div_iff₀ hL).mpr
  apply (sq_le_sq₀ (mul_nonneg (hA x) hL.le) hC).mp
  rw [mul_pow, ← pow_mul, mul_comm, show (2 : ℕ) * 2 = 4 by decide]
  exact h

public theorem sqNorm_le_of_cubic_norm {X : Type} {μ : Measure (X → ℝ)}
    {F : (X → ℝ) → ℂ} (hF : MemLp F 2 μ) {C : ℝ}
    (h : cubicNorm μ F ≤ C) : sqNorm μ F ≤ ENNReal.ofReal (C ^ 2) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (TwoGrad.scalar_sqNorm_ne_top hF) (sq_nonneg _)).mpr
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  change Real.sqrt (sqNorm μ F).toReal ^ 2 ≤ C ^ 2 at hh
  rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at hh

public theorem sqNormField_le_of_cubic_norm {X I : Type} [Fintype I] {μ : Measure (X → ℝ)}
    {F : (X → ℝ) → I → ℂ} (hF : ∀ i, MemLp (fun φ => F φ i) 2 μ) {C : ℝ}
    (h : cubicFieldNorm μ F ≤ C) : sqNormField μ F ≤ ENNReal.ofReal (C ^ 2) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (TwoGrad.sqNormField_ne_top hF) (sq_nonneg _)).mpr
  rw [← cubic_fieldNorm_sq F]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

end Phi44.Proofs.Average
