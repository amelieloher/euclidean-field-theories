module

public import SigmaModel.Statements.Pred.Inverse
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-! Absolute convergence of square-summable quadratic forms, P2:L2406–2418. -/

public section

namespace SigmaModel.CutInverse

open SigmaModel.Pred ObsFold Filter
open scoped Topology

/-- Absolute Cauchy–Schwarz for series of square-summable real functions. -/
theorem square_cauchy {X : Type} {f g : X → ℝ}
    (hf : Summable (fun x => f x ^ 2)) (hg : Summable (fun x => g x ^ 2)) :
    Summable (fun x => |f x * g x|) ∧
      (∑' x, |f x * g x|) ≤ Real.sqrt (∑' x, f x^2) * Real.sqrt (∑' x, g x^2) := by
  have h (s : Finset X) :
      ∑ x ∈ s, |f x * g x| ≤ Real.sqrt (∑' x, f x^2) * Real.sqrt (∑' x, g x^2) := by
    simp only [abs_mul]
    calc
      _ ≤ Real.sqrt (∑ x ∈ s, (|f x|)^2) *
          Real.sqrt (∑ x ∈ s, (|g x|)^2) := Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ _ := by
        simp only [sq_abs]
        gcongr
        · exact hf.sum_le_tsum s (fun _ _ => sq_nonneg _)
        · exact hg.sum_le_tsum s (fun _ _ => sq_nonneg _)
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) h,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) h⟩

/-- Multiplication by a bounded scalar function preserves square summability. -/
theorem square_mul_bounded {X : Type} {f k : X → ℝ} {M : ℝ}
    (hf : Summable (fun x => f x^2)) (hk : ∀ x, |k x| ≤ M) :
    Summable (fun x => (k x * f x)^2) := by
  refine (hf.mul_left (M^2)).of_nonneg_of_le (fun x => sq_nonneg _) fun x => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hk x).trans (le_abs_self M)))
    (sq_nonneg _)

/-- Difference of square-summable functions. -/
theorem square_sub {X : Type} {f g : X → ℝ}
    (hf : Summable (fun x => f x^2)) (hg : Summable (fun x => g x^2)) :
    Summable (fun x => (f x - g x)^2) := by
  refine ((hf.add hg).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun x => ?_
  nlinarith [sq_nonneg (f x + g x)]

/-- Pullbacks of a square-summable field to base sites and endpoints of edges. -/
theorem square_edges {f : Lattice → ℝ} (hf : Summable (fun x => f x^2)) :
    (Summable (fun e : Edge => f e.1^2)) ∧
      Summable (fun e : Edge => f (e.1 + unitStep e.2)^2) := by
  constructor
  · exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => Summable.of_finite, by
        simpa [tsum_fintype, Fin.sum_univ_two] using (hf.mul_left (2 : ℝ))⟩
  · let e : Edge ≃ Fin 2 × Lattice := Equiv.prodComm _ _
    apply e.symm.summable_iff.mp
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun j => (Equiv.addRight (unitStep j)).summable_iff.mpr hf, Summable.of_finite⟩

/-- The gradient is square-summable on counting ℓ². -/
theorem square_grad {f : Lattice → ℝ} (hf : Summable (fun x => f x^2)) :
    Summable (fun e : Edge => grad f e ^ 2) :=
  square_sub (square_edges hf).2 (square_edges hf).1

/-- For a nonnegative kernel with bounded row and column sums, the two
square-weighted double series are summable. -/
theorem square_pair {X : Type} {K : X → X → ℝ} {f : X → ℝ} {M : ℝ}
    (hf : Summable (fun x => f x^2)) (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, Summable (K x) ∧ (∑' y, K x y) ≤ M)
    (hcol : ∀ y, Summable (fun x => K x y) ∧ (∑' x, K x y) ≤ M) :
    Summable (fun p : X × X => K p.1 p.2 * f p.1^2) ∧
      Summable (fun p : X × X => K p.1 p.2 * f p.2^2) := by
  have hleft (J : X → X → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
      (hr : ∀ x, Summable (J x) ∧ (∑' y, J x y) ≤ M) :
      Summable (fun p : X × X => J p.1 p.2 * f p.1^2) := by
    let v (p : X × X) := J p.1 p.2 * f p.1^2
    have hv (p : X × X) : 0 ≤ v p := mul_nonneg (hJ _ _) (sq_nonneg _)
    apply (summable_prod_of_nonneg hv).mpr
    constructor
    · intro x
      exact (hr x).1.mul_right (f x^2)
    · change Summable (fun x => ∑' y, J x y * f x^2)
      simp only [tsum_mul_right]
      exact (hf.mul_left M).of_nonneg_of_le
        (fun x => mul_nonneg (tsum_nonneg (hJ x)) (sq_nonneg _))
        (fun x => mul_le_mul_of_nonneg_right (hr x).2 (sq_nonneg _))
  refine ⟨hleft K hK hrow, ?_⟩
  have hh := hleft (fun x y => K y x) (fun x y => hK y x) hcol
  exact (Equiv.prodComm X X).summable_iff.mpr hh

/-- Absolute summability of the bilinear product of a kernel and two ℓ² fields. -/
theorem bilinear_summable {X : Type} {A : X → X → ℝ} {f g : X → ℝ}
    (ha : AbsBound A) (hf : Summable (fun x => f x^2)) (hg : Summable (fun x => g x^2)) :
    Summable (fun p : X × X => ‖f p.1 * A p.1 p.2 * g p.2‖) := by
  obtain ⟨r, c, hr, hc, h⟩ := ha
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at h
  let M := max r c
  have hrow (x : X) : Summable (fun y => ‖A x y‖) ∧ (∑' y, ‖A x y‖) ≤ M :=
    ⟨(h.1 x).1, (h.1 x).2.trans (le_max_left r c)⟩
  have hcol (y : X) : Summable (fun x => ‖A x y‖) ∧ (∑' x, ‖A x y‖) ≤ M :=
    ⟨(h.2 y).1, (h.2 y).2.trans (le_max_right r c)⟩
  have h₁ := (square_pair hf (fun x y => norm_nonneg (A x y)) hrow hcol).1
  have h₂ := (square_pair hg (fun x y => norm_nonneg (A x y)) hrow hcol).2
  refine ((h₁.add h₂).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  simp only [norm_mul, Real.norm_eq_abs]
  have hxy : |f p.1| * |g p.2| ≤ (f p.1^2 + g p.2^2)/2 := by
    nlinarith [sq_nonneg (|f p.1| - |g p.2|), sq_abs (f p.1), sq_abs (g p.2)]
  rw [show |f p.1| * |A p.1 p.2| * |g p.2| =
    |A p.1 p.2| * (|f p.1| * |g p.2|) by ring]
  exact (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)).trans_eq (by ring)

/-- Schur's quadratic estimate in absolute value for a nonnegative symmetric
majorant with uniformly bounded row sums. -/
theorem quadratic_majorant {X : Type} {A K : X → X → ℝ} {f : X → ℝ} {M : ℝ}
    (hf : Summable (fun x => f x^2)) (hK : ∀ x y, 0 ≤ K x y)
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Summable (K x) ∧ (∑' y, K x y) ≤ M)
    (hA : ∀ x y, |A x y| ≤ K x y) :
    Summable (fun p : X × X => |f p.1 * A p.1 p.2 * f p.2|) ∧
      (∑' p : X × X, |f p.1 * A p.1 p.2 * f p.2|) ≤ M * ∑' x, f x^2 := by
  have hc (y : X) : Summable (fun x => K x y) ∧ (∑' x, K x y) ≤ M := by
    simpa only [hsym] using hrow y
  obtain ⟨h₁, h₂⟩ := square_pair hf hK hrow hc
  have hbound (p : X × X) :
      |f p.1 * A p.1 p.2 * f p.2| ≤
        (K p.1 p.2 * f p.1^2 + K p.1 p.2 * f p.2^2) / 2 := by
    simp only [abs_mul]
    have hxy : |f p.1| * |f p.2| ≤ (f p.1^2 + f p.2^2)/2 := by
      nlinarith [sq_nonneg (|f p.1| - |f p.2|), sq_abs (f p.1), sq_abs (f p.2)]
    calc
      _ ≤ |f p.1| * K p.1 p.2 * |f p.2| := by gcongr; exact hA _ _
      _ = K p.1 p.2 * (|f p.1| * |f p.2|) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hxy (hK _ _)).trans_eq (by ring)
  have hs := ((h₁.add h₂).div_const 2).of_nonneg_of_le (fun _ => abs_nonneg _) hbound
  refine ⟨hs, (hs.tsum_le_tsum hbound ((h₁.add h₂).div_const 2)).trans ?_⟩
  have hleft : (∑' p : X × X, K p.1 p.2 * f p.1^2) ≤ M * ∑' x, f x^2 := by
    rw [h₁.tsum_prod]
    simp only [tsum_mul_right, ← tsum_mul_left]
    have hsum : Summable (fun x => (∑' y, K x y) * f x ^ 2) := by
      refine (hf.mul_left M).of_nonneg_of_le
        (fun x => mul_nonneg (tsum_nonneg (hK x)) (sq_nonneg _)) fun x => ?_
      exact mul_le_mul_of_nonneg_right (hrow x).2 (sq_nonneg _)
    exact hsum.tsum_le_tsum
      (fun x => mul_le_mul_of_nonneg_right (hrow x).2 (sq_nonneg _)) (hf.mul_left M)
  have he : (∑' p : X × X, K p.1 p.2 * f p.2^2) =
      ∑' p : X × X, K p.1 p.2 * f p.1^2 := by
    rw [← (Equiv.prodComm X X).tsum_eq (fun p : X × X => K p.1 p.2 * f p.2^2)]
    exact tsum_congr fun p => by
      change K p.2 p.1 * f p.1^2 = K p.1 p.2 * f p.1^2
      rw [hsym p.2 p.1]
  rw [tsum_div_const, h₁.tsum_add h₂, he]
  linarith

end SigmaModel.CutInverse

