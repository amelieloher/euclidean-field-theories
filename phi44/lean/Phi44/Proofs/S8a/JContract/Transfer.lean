module

public import Phi44.Proofs.S8a.JContract.Envelope
import Phi44.Proofs.S8a.JContract.Geometry
import Phi44.Proofs.S8a.JContract.Gaussian

/-!
# Transfer of conditional moments and exponential envelopes
-/

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace Phi44.Proofs.JContract

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Summation over the fine block centers, with an optional extra growing leg. -/
public theorem blockEnvelope {k : ℕ} (ys : Fin k → TorusSite N)
    (w : TorusSite N → ℝ) (hw : ∀ y, 0 ≤ w y) {s q K D : ℝ}
    (hs : 0 ≤ s) (hq : q ≤ s * (b : ℝ) / 2)
    (f : TorusSite (b * N) → Fin k → ℝ) (W : TorusSite (b * N) → ℝ)
    (hf₀ : ∀ x i, 0 ≤ f x i) (hW₀ : ∀ x, 0 ≤ W x)
    (hf : ∀ x i, f x i ≤ K * decay s x (scaleSite b (ys i)))
    (hW : ∀ x, W x ≤ D * ∑ y, decay s x (scaleSite b y) * w y)
    (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∑ x, (∏ i, f x i) * W x ≤
      ((K * Real.exp (2 * s * b)) ^ k * (D * Real.exp (2 * s * b)) * (b : ℝ) ^ 4) *
        ∑ z, (∏ i, decay q z (ys i)) * ∑ y, decay q z y * w y := by
  rw [← (blockChart b N).sum_comp, Fintype.sum_prod_type]
  let B := Real.exp (2 * s * b)
  calc
    _ ≤ ∑ z : TorusSite N, ∑ j : Fin 4 → Fin b,
        ((K * B)^k * (D * B)) * ((∏ i, decay q z (ys i)) * ∑ y, decay q z y * w y) := by
      apply sum_le_sum
      intro z _
      apply sum_le_sum
      intro j _
      have hh (y : TorusSite N) :
          decay s (blockChart b N (z, j)) (scaleSite b y) ≤ B * decay q z y :=
        chartKernel (z, j) y hs hq
      have hhf (i) := (hf (blockChart b N (z, j)) i).trans
        (mul_le_mul_of_nonneg_left (hh (ys i)) hK)
      have hhW := (hW (blockChart b N (z, j))).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hh y) (hw y)) hD)
      have hp := prod_le_prod₀ (s := (univ : Finset (Fin k))) (fun i _ => hf₀ (blockChart b N (z, j)) i) (fun i _ => hhf i)
      refine (mul_le_mul hp hhW (hW₀ _) (prod_nonneg fun i _ =>
        mul_nonneg hK (mul_pos (Real.exp_pos _) (decay_pos ..)).le)).trans_eq ?_
      simp only [← mul_assoc, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      simp only [mul_assoc B, ← mul_sum]
      ring
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, B]
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring

/-- Block summation without the growing leg. -/
public theorem blockEnvelopePlain {k : ℕ} (ys : Fin k → TorusSite N)
    {s q K : ℝ} (hs : 0 ≤ s) (hq : q ≤ s * (b : ℝ) / 2)
    (f : TorusSite (b * N) → Fin k → ℝ)
    (hf₀ : ∀ x i, 0 ≤ f x i)
    (hf : ∀ x i, f x i ≤ K * decay s x (scaleSite b (ys i))) (hK : 0 ≤ K) :
    ∑ x, ∏ i, f x i ≤
      ((K * Real.exp (2 * s * b)) ^ k * (b : ℝ) ^ 4) * env q 1 ys := by
  rw [← (blockChart b N).sum_comp, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ z : TorusSite N, ∑ j : Fin 4 → Fin b,
        (K * Real.exp (2 * s * b)) ^ k * ∏ i, decay q z (ys i) := by
      apply sum_le_sum
      intro z _
      apply sum_le_sum
      intro j _
      have hp := prod_le_prod₀ (s := (univ : Finset (Fin k))) (fun i _ => hf₀ (blockChart b N (z, j)) i) (fun i _ =>
        (hf (blockChart b N (z, j)) i).trans (mul_le_mul_of_nonneg_left
          (chartKernel (z, j) (ys i) hs hq) hK))
      refine hp.trans_eq ?_
      simp only [← mul_assoc, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow, decay]
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        env, Pi.one_apply, one_mul, decay, ← Real.exp_sum, ← mul_sum]
      rw [mul_sum]
      rw [← mul_sum]
      ring

public theorem growthEnvelopeEq {k : ℕ} (ys : Fin k → TorusSite N) (z : TorusField N)
    (q a : ℝ) (ha : 0 ≤ a) :
    (∑ x, (∏ i, decay q x (ys i)) * ∑ y, decay q x y * Real.exp (a * |z y|)) =
      envGrowth q 1 ys (a • z) := by
  simp only [envGrowth, Pi.one_apply, one_mul, decay, ← Real.exp_sum, ← mul_sum,
    Real.exp_add, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha]

/-- The extra growing index contributes the same localized kernel, plus a bounded constant. -/
public theorem momentLeg (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (G : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (z : TorusField N)
    (μ : Measure (TorusField (b * N)))
    (hμ : μ = (multivariateGaussian (WithLp.toLp 2 (J *ᵥ z)) G).map WithLp.ofLp)
    (hG : G.PosSemidef) {V a A r s K L : ℝ} (ha : 0 ≤ a) (hA : a / 2 ≤ A)
    (hv : ∀ x, G x x ≤ V) (hrow : ∀ x, ∑ y, 2 * |J x y| ≤ 1)
    (hL : 0 ≤ L)
    (hMass : ∀ x : TorusSite (b * N), ∑ u, decay r x u ≤ L)
    (hCol : ∀ x y, ∑ u, decay r x u * |J u y| ≤ K * decay s x (scaleSite b y))
    (hOne : ∀ x : TorusSite (b * N), 1 ≤ L * ∑ y : TorusSite N,
      decay s x (scaleSite b y) * Real.exp (A * |z y|)) :
    let M := 2 * Real.exp (V * a ^ 2 / 2)
    (∀ u, Integrable (fun φ => Real.exp |(a • φ) u|) μ) ∧
    ∀ x : TorusSite (b * N),
      (∑ u, decay r x u * ∫ φ, Real.exp |(a • φ) u| ∂μ) ≤
        (M * (L * L + 2 * K)) * ∑ y, decay s x (scaleSite b y) * Real.exp (A * |z y|) := by
  intro M
  have hh (u) := siteMoment J G z u hG (hv u) ha (hrow u)
  have he (φ : TorusField (b * N)) (u) : |(a • φ) u| = a * |φ u| := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha]
  refine ⟨fun u => by simpa only [hμ, he] using (hh u).1, ?_⟩
  intro x
  let w (y : TorusSite N) := Real.exp (A * |z y|)
  have hExp (y) : Real.exp ((a / 2) * |z y|) ≤ w y :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
  have hbase := mul_le_mul_of_nonneg_left (hOne x) hL
  have hsum : (∑ u, decay r x u) ≤ L * L * ∑ y, decay s x (scaleSite b y) * w y :=
    (hMass x).trans (by simpa only [mul_one, mul_assoc] using hbase)
  have hgrow :
      (∑ u, decay r x u * ∑ y, (2 * |J u y|) * w y) ≤
        (2 * K) * ∑ y, decay s x (scaleSite b y) * w y := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    have h := mul_le_mul_of_nonneg_right (hCol x y) (show 0 ≤ 2 * w y by dsimp [w]; positivity)
    convert h using 1
    · rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    · ring
  calc
    _ ≤ ∑ u, decay r x u * (M * (1 + ∑ y, (2 * |J u y|) * w y)) := by
      apply sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (decay_pos ..).le
      rw [hμ]
      simp only [he]
      refine (hh u).2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hExp y) (by positivity)
    _ = M * ((∑ u, decay r x u) + ∑ u, decay r x u * ∑ y, (2 * |J u y|) * w y) := by
      simp only [mul_add, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring_nf
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hsum hgrow) (show 0 ≤ M by dsimp [M]; positivity)
      refine h.trans_eq ?_
      dsimp only [w]
      ring

/-- The block containing the center supplies a term that absorbs the constant in the moment bound. -/
public theorem centerOne (x : TorusSite (b * N)) (z : TorusField N) {s B A : ℝ}
    (hs : 0 ≤ s) (hB : 2 * s * b ≤ B) (hA : 0 ≤ A) :
    1 ≤ Real.exp B * ∑ y : TorusSite N, decay s x (scaleSite b y) * Real.exp (A * |z y|) := by
  let p := (blockChart b N).symm x
  have hp := distChart p
  rw [Equiv.apply_symm_apply] at hp
  have h := mul_le_mul_of_nonneg_left hp hs
  calc
    1 ≤ Real.exp (B + (-s * torusDist x (scaleSite b p.1) + A * |z p.1|)) := by
      apply Real.one_le_exp_iff.mpr
      have hh := mul_nonneg hA (abs_nonneg (z p.1))
      linarith only [h, hh, hB]
    _ = Real.exp B * (decay s x (scaleSite b p.1) * Real.exp (A * |z p.1|)) := by
      simp only [decay, Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun y => decay s x (scaleSite b y) * Real.exp (A * |z y|))
        (fun y _ => (mul_pos (decay_pos ..) (Real.exp_pos _)).le)
        (mem_univ p.1)) (Real.exp_pos _).le

/-- From a column estimate and a site moment estimate to the integrated tensor bound. -/
public theorem growingBound {k : ℕ} (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (μ : Measure (TorusField (b * N))) (z : TorusField N)
    {r a A ε s q K D : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (hq : q ≤ s * (b : ℝ) / 2)
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hCol : ∀ x y, ∑ u, decay r x u * |J u y| ≤ K * decay s x (scaleSite b y))
    (hi : ∀ u, Integrable (fun φ => Real.exp |(a • φ) u|) μ)
    (hW : ∀ x : TorusSite (b * N),
      (∑ u, decay r x u * ∫ φ, Real.exp |(a • φ) u| ∂μ) ≤
        D * ∑ y, decay s x (scaleSite b y) * Real.exp (A * |z y|))
    (F : TorusField (b * N) → (Fin k → TorusSite (b * N)) → ℝ)
    (hF : ∀ xs, Measurable fun φ => F φ xs)
    (hbound : ∀ φ xs, |F φ xs| ≤ ε * envGrowth r 1 xs (a • φ))
    (ys : Fin k → TorusSite N) :
    Integrable (fun φ => contract (fun _ => J) (F φ) ys) μ ∧
    |∫ φ, contract (fun _ => J) (F φ) ys ∂μ| ≤
      ((K * Real.exp (2 * s * b)) ^ k * (D * Real.exp (2 * s * b)) * (b : ℝ) ^ 4) *
        ε * envGrowth q 1 ys (A • z) := by
  obtain ⟨hI, hE⟩ := integrateEnvelope J r a ε μ F hF hbound hi ys
  refine ⟨hI, hE.trans ?_⟩
  have h := blockEnvelope ys (fun y => Real.exp (A * |z y|)) (fun _ => (Real.exp_pos _).le) hs hq
    (fun x i => ∑ u, decay r x u * |J u (ys i)|) (fun x => ∑ u, decay r x u * ∫ φ, Real.exp |(a • φ) u| ∂μ)
    (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (decay_pos ..).le (abs_nonneg _))
    (fun _ => sum_nonneg fun _ _ => mul_nonneg (decay_pos ..).le (integral_nonneg fun _ => (Real.exp_pos _).le))
    (fun x i => hCol x (ys i)) hW hK hD
  rw [growthEnvelopeEq ys z q A hA] at h
  exact (mul_le_mul_of_nonneg_left h hε).trans_eq (by ring)

end Phi44.Proofs.JContract
