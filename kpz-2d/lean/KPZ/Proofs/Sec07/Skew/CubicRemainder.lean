module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! The cubic product estimate used for the (O(v^{5/2})) remainder
in Step 1 of the proof of Lemma 7.4. The expansion parameter is `s = √v`. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Skew

/-- The order-three term in a product of three test expansions. -/
@[expose] public def cubicLead (a : Fin 3 → ℝ) : ℝ := a 0 * a 1 * a 2

/-- The order-four term, using the quadratic correction in one slot. -/
@[expose] public def cubicCorrection (a b : Fin 3 → ℝ) : ℝ :=
  b 0 * a 1 * a 2 + a 0 * b 1 * a 2 + a 0 * a 1 * b 2

private theorem abs_triple_le {a b c M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |a * b * c| ≤ M ^ 3 := by
  rw [abs_mul, abs_mul, pow_succ, pow_two]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    hc (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hb))

private theorem abs_add_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + y| ≤ a + b := (abs_add_le ..).trans (add_le_add hx hy)

private theorem cubic_remainder_bound {s M : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (a b e : Fin 3 → ℝ) (h : ∀ i, |a i| + |b i| + |e i| ≤ M) :
    let x := fun i => s * a i + s^2 * b i + s^3 * e i
    |cubicLead x - s^3 * cubicLead a - s^4 * cubicCorrection a b| ≤ 7 * s^5 * M^3 := by
  let R (i : Fin 3) := b i + s * e i
  have ha (i : Fin 3) : |a i| ≤ M := by linarith only [h i, abs_nonneg (b i), abs_nonneg (e i)]
  have he (i : Fin 3) : |e i| ≤ M := by linarith only [h i, abs_nonneg (a i), abs_nonneg (b i)]
  have hR (i : Fin 3) : |R i| ≤ M := by
    refine (abs_add_bound (le_refl _) (b := |e i|) ?_).trans ?_
    · rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_of_le_one_left (abs_nonneg _) hs₁
    · linarith only [h i, abs_nonneg (a i)]
  let X := e 0 * a 1 * a 2 + a 0 * e 1 * a 2 + a 0 * a 1 * e 2 +
    R 0 * R 1 * a 2 + R 0 * a 1 * R 2 + a 0 * R 1 * R 2 + s * (R 0 * R 1 * R 2)
  have hX : |X| ≤ 7 * M^3 := by
    have hsR : |s * (R 0 * R 1 * R 2)| ≤ M^3 := by
      rw [abs_mul, abs_of_nonneg hs]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs₁).trans
        (abs_triple_le (hR 0) (hR 1) (hR 2))
    have hb := abs_add_bound
      (abs_add_bound (abs_add_bound (abs_add_bound (abs_add_bound
        (abs_add_bound (abs_triple_le (he 0) (ha 1) (ha 2))
          (abs_triple_le (ha 0) (he 1) (ha 2)))
        (abs_triple_le (ha 0) (ha 1) (he 2))) (abs_triple_le (hR 0) (hR 1) (ha 2)))
        (abs_triple_le (hR 0) (ha 1) (hR 2))) (abs_triple_le (ha 0) (hR 1) (hR 2))) hsR
    change |X| ≤ _ at hb
    linarith only [hb]
  dsimp only [cubicLead, cubicCorrection]
  rw [show (s * a 0 + s^2 * b 0 + s^3 * e 0) * (s * a 1 + s^2 * b 1 + s^3 * e 1) *
      (s * a 2 + s^2 * b 2 + s^3 * e 2) - s^3 * (a 0 * a 1 * a 2) -
      s^4 * (b 0 * a 1 * a 2 + a 0 * b 1 * a 2 + a 0 * a 1 * b 2) = s^5 * X by
      unfold X R
      ring]
  rw [abs_mul, abs_of_nonneg (pow_nonneg hs _)]
  calc
    _ ≤ s^5 * (7 * M^3) := mul_le_mul_of_nonneg_left hX (pow_nonneg hs _)
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_of_triple_bound {a b c M : Ω → ℝ}
    (ha : AEStronglyMeasurable a P) (hb : AEStronglyMeasurable b P) (hc : AEStronglyMeasurable c P)
    (hM : Integrable (fun ω => M ω ^ 3) P)
    (h : ∀ᵐ ω ∂P, |a ω| ≤ M ω ∧ |b ω| ≤ M ω ∧ |c ω| ≤ M ω) :
    Integrable (fun ω => a ω * b ω * c ω) P :=
  hM.mono' ((ha.mul hb).mul hc) (h.mono fun _ hω => abs_triple_le hω.1 hω.2.1 hω.2.2)

/-- A single integrable envelope for the cubic product and its error. -/
public theorem integral_cubic_remainder {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (a b e : Fin 3 → Ω → ℝ) {M : Ω → ℝ}
    (ha : ∀ i, AEStronglyMeasurable (a i) P) (hb : ∀ i, AEStronglyMeasurable (b i) P)
    (he : ∀ i, AEStronglyMeasurable (e i) P)
    (hM : Integrable (fun ω => M ω ^ 3) P)
    (h : ∀ᵐ ω ∂P, ∀ i, |a i ω| + |b i ω| + |e i ω| ≤ M ω) :
    let A := fun ω => cubicLead (fun i => a i ω)
    let B := fun ω => cubicCorrection (fun i => a i ω) (fun i => b i ω)
    let X := fun ω => cubicLead (fun i => s * a i ω + s^2 * b i ω + s^3 * e i ω)
    Integrable X P ∧ Integrable A P ∧ Integrable B P ∧
      |(∫ ω, X ω ∂P) - s^3 * (∫ ω, A ω ∂P) - s^4 * (∫ ω, B ω ∂P)| ≤
        7 * s^5 * ∫ ω, M ω ^ 3 ∂P := by
  let x (i : Fin 3) := fun ω => s * a i ω + s^2 * b i ω + s^3 * e i ω
  let A := fun ω => cubicLead (fun i => a i ω)
  let B := fun ω => cubicCorrection (fun i => a i ω) (fun i => b i ω)
  let X := fun ω => cubicLead (fun i => x i ω)
  have hx (i : Fin 3) : AEStronglyMeasurable (x i) P :=
    (((ha i).const_mul s).add ((hb i).const_mul (s^2))).add ((he i).const_mul (s^3))
  have hA (i : Fin 3) : ∀ᵐ ω ∂P, |a i ω| ≤ M ω :=
    h.mono fun ω hω => by linarith only [hω i, abs_nonneg (b i ω), abs_nonneg (e i ω)]
  have hB (i : Fin 3) : ∀ᵐ ω ∂P, |b i ω| ≤ M ω :=
    h.mono fun ω hω => by linarith only [hω i, abs_nonneg (a i ω), abs_nonneg (e i ω)]
  have hX (i : Fin 3) : ∀ᵐ ω ∂P, |x i ω| ≤ M ω := h.mono fun ω hω => by
    have hpow (n : ℕ) (u : ℝ) : |s ^ n * u| ≤ |u| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs hs₁)
    have ha' : |s * a i ω| ≤ |a i ω| := by simpa only [pow_one] using hpow 1 (a i ω)
    exact (abs_add_bound (abs_add_bound ha'
      (hpow 2 (b i ω))) (hpow 3 (e i ω))).trans (hω i)
  have hiA : Integrable A P :=
    integral_of_triple_bound (ha 0) (ha 1) (ha 2) hM ((hA 0).and ((hA 1).and (hA 2)))
  have hiB : Integrable B P :=
    ((integral_of_triple_bound (hb 0) (ha 1) (ha 2) hM ((hB 0).and ((hA 1).and (hA 2)))).add
      (integral_of_triple_bound (ha 0) (hb 1) (ha 2) hM ((hA 0).and ((hB 1).and (hA 2))))).add
      (integral_of_triple_bound (ha 0) (ha 1) (hb 2) hM ((hA 0).and ((hA 1).and (hB 2))))
  have hiX : Integrable X P :=
    integral_of_triple_bound (hx 0) (hx 1) (hx 2) hM ((hX 0).and ((hX 1).and (hX 2)))
  refine ⟨hiX, hiA, hiB, ?_⟩
  have hE : Integrable (fun ω => X ω - s^3 * A ω) P := hiX.sub (hiA.const_mul _)
  have hbound := norm_integral_le_of_norm_le (hM.const_mul (7 * s^5)) (f := fun ω =>
    X ω - s^3 * A ω - s^4 * B ω) (h.mono fun ω hω => by
      exact cubic_remainder_bound hs hs₁ (fun i => a i ω) (fun i => b i ω)
        (fun i => e i ω) hω)
  rwa [integral_sub hE (hiB.const_mul _), integral_sub hiX (hiA.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hbound

end KPZ.Skew
