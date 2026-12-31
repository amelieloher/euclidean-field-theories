module

public import SigmaModel.Statements.Bg.Gauss2.PinnedGaussian
import SigmaModel.Proofs.Bg.Gauss2.Pinned.Kernel
import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier

/-!
# Pinned Gaussian Fourier formula

The reduced determinant and diagonal of the difference covariance at L3147–3150 and
L3164–3167, with the cofactor at L3174.
-/

public section

open Matrix Finset
open scoped Matrix

namespace SigmaModel.Bg

private theorem rectWave_zero_frequency {t w : ℕ} [NeZero t] [NeZero w] (x : Site t w) :
    rectWave 0 x = 1 := by
  change ZMod.stdAddChar (0 * x.1) * ZMod.stdAddChar (0 * x.2) = 1
  simp

private theorem rectWave_norm_one {t w : ℕ} [NeZero t] [NeZero w] (k x : Site t w) :
    ‖rectWave k x‖ = 1 := by
  simp [rectWave, ZMod.stdAddChar_apply]

private theorem rectWave_orthogonality {t w : ℕ} [NeZero t] [NeZero w] (k l : Site t w) :
    (∑ x, star (rectWave k x) * rectWave l x) =
      if k = l then (Fintype.card (Site t w) : ℂ) else 0 := by
  have h := (TorusFourier.proof t w).2.1 k l
  simpa only [Fintype.card_prod, ZMod.card] using h

private theorem rectWave_column_inverse {t w : ℕ} [NeZero t] [NeZero w] :
    let a := (Fintype.card (Site t w) : ℂ)
    let W : Matrix (Site t w) (Site t w) ℂ := Matrix.of fun x k => rectWave k x
    let U : Matrix (Site t w) (Site t w) ℂ := Matrix.of fun k x => a⁻¹ * star (rectWave k x)
    U * W = 1 ∧ W * U = 1 := by
  intro a W U
  have ha : a ≠ 0 := by
    have : Nonempty (Site t w) := ⟨0⟩
    change (Fintype.card (Site t w) : ℂ) ≠ 0
    exact_mod_cast (Fintype.card_pos (α := Site t w)).ne'
  have h : U * W = 1 := by
    ext k l
    change (∑ x, (a⁻¹ * star (rectWave k x)) * rectWave l x) = _
    simp only [mul_assoc, ← mul_sum, rectWave_orthogonality, one_apply]
    split_ifs with hkl
    · exact inv_mul_cancel₀ ha
    · exact mul_zero _
  exact ⟨h, mul_eq_one_comm.mp h⟩

private theorem shifted_fourier_eigenvalues {t w : ℕ} [NeZero t] [NeZero w]
    (K : Matrix (Site t w) (Site t w) ℝ) (symbol : Site t w → ℝ)
    (hzero : symbol 0 = 0)
    (heig : ∀ k x, ∑ y, (K x y : ℂ) * rectWave k y = (symbol k : ℂ) * rectWave k x) :
    let a := (Fintype.card (Site t w) : ℝ)
    let H := K + Matrix.of (fun _ _ => a⁻¹)
    let W : Matrix (Site t w) (Site t w) ℂ := Matrix.of fun x k => rectWave k x
    let shifted : Site t w → ℝ := fun k => if k = 0 then 1 else symbol k
    H.map Complex.ofReal * W = W * diagonal (fun k => (shifted k : ℂ)) := by
  intro a H W shifted
  have : Nonempty (Site t w) := ⟨0⟩
  have ha : (a : ℂ) ≠ 0 := by
    change (((Fintype.card (Site t w) : ℝ) : ℂ)) ≠ 0
    exact_mod_cast (Fintype.card_pos (α := Site t w)).ne'
  have hsum (k : Site t w) : (∑ y, rectWave k y) = if k = 0 then (a : ℂ) else 0 := by
    simpa [rectWave_zero_frequency, eq_comm (a := (0 : Site t w)), a] using
      rectWave_orthogonality (0 : Site t w) k
  ext x k
  rw [mul_diagonal]
  change (∑ y, ((K x y + a⁻¹ : ℝ) : ℂ) * rectWave k y) = rectWave k x * (shifted k : ℂ)
  simp only [Complex.ofReal_add, Complex.ofReal_inv, add_mul, sum_add_distrib,
    heig, ← mul_sum, hsum]
  by_cases hk : k = 0
  · subst k
    simp [shifted, hzero, rectWave_zero_frequency, inv_mul_cancel₀ ha]
  · simp [shifted, hk, mul_comm]

private theorem det_of_fourier_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (W U : Matrix ι ι ℂ) (s : ι → ℝ)
    (hWU : W * U = 1) (h : H.map Complex.ofReal * W = W * diagonal (fun k => (s k : ℂ))) :
    H.det = ∏ k, s k := by
  have hW : W.det ≠ 0 := by
    have he := congrArg Matrix.det hWU
    rw [det_mul, det_one] at he
    exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, det_diagonal, mul_comm W.det] at hd
  have hc := mul_right_cancel₀ hW hd
  apply Complex.ofReal_injective
  change Complex.ofRealHom H.det = Complex.ofRealHom (∏ k, s k)
  rw [RingHom.map_det, map_prod]
  exact hc

private theorem inverse_of_fourier_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (W U : Matrix ι ι ℂ) (s : ι → ℝ)
    (hWU : W * U = 1) (hs : ∀ k, s k ≠ 0)
    (hH : H.det ≠ 0) (h : H.map Complex.ofReal * W = W * diagonal (fun k => (s k : ℂ))) :
    H⁻¹.map Complex.ofReal = W * diagonal (fun k => (s k : ℂ)⁻¹) * U := by
  let D := diagonal (fun k => (s k : ℂ))
  let E := diagonal (fun k => (s k : ℂ)⁻¹)
  have hDE : D * E = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    simp [diagonal_apply, one_apply, hs]
  have hh : H.map Complex.ofReal * (W * E * U) = 1 := by
    rw [← mul_assoc, ← mul_assoc, h, mul_assoc W, hDE, mul_one, hWU]
  have hi : H⁻¹.map Complex.ofReal * H.map Complex.ofReal = 1 := by
    change H⁻¹.map Complex.ofRealHom * H.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul (f := Complex.ofRealHom),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH)]
    exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  calc
    H⁻¹.map Complex.ofReal = H⁻¹.map Complex.ofReal * (H.map Complex.ofReal * (W * E * U)) := by
      rw [hh, mul_one]
    _ = W * E * U := by rw [← mul_assoc, hi, one_mul]

private theorem constant_kernel_of_shifted_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (o : ι) (hrow : ∀ i, ∑ j, K i j = 0)
    (hdet : (K + Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)).det ≠ 0)
    (u : ι → ℝ) (hu : K *ᵥ u = 0) : ∃ c : ℝ, u = fun _ => c := by
  have : Nonempty ι := ⟨o⟩
  let a : ℝ := Fintype.card ι
  have ha : a ≠ 0 := by
    change (Fintype.card ι : ℝ) ≠ 0
    positivity
  let J : Matrix ι ι ℝ := Matrix.of fun _ _ => a⁻¹
  let c : ℝ := a⁻¹ * ∑ j, u j
  let v : ι → ℝ := fun _ => c
  have hKu : (K + J) *ᵥ u = v := by
    rw [add_mulVec, hu, zero_add]
    funext i
    change ∑ j, a⁻¹ * u j = c
    exact (mul_sum _ _ _).symm
  have hKv : (K + J) *ᵥ v = v := by
    funext i
    change ∑ j, (K i j + a⁻¹) * c = c
    rw [← sum_mul, sum_add_distrib, hrow, zero_add, sum_const, card_univ, nsmul_eq_mul]
    rw [show (Fintype.card ι : ℝ) * a⁻¹ = 1 from mul_inv_cancel₀ ha, one_mul]
  have huv : (K + J) *ᵥ (u - v) = 0 := by rw [mulVec_sub, hKu, hKv, sub_self]
  exact ⟨c, sub_eq_zero.mp (eq_zero_of_mulVec_eq_zero hdet huv)⟩

private theorem fourier_covariance_entry {t w : ℕ} [NeZero t] [NeZero w]
    (H : Matrix (Site t w) (Site t w) ℝ) (s : Site t w → ℝ)
    (hdet : H.det ≠ 0) (hs : ∀ k, s k ≠ 0)
    (heig : H.map Complex.ofReal * Matrix.of (fun x k => rectWave k x) =
      Matrix.of (fun x k => rectWave k x) * diagonal (fun k => (s k : ℂ)))
    (x y : Site t w) :
    (H⁻¹ x y : ℂ) = (Fintype.card (Site t w) : ℂ)⁻¹ *
      ∑ k, rectWave k x * star (rectWave k y) / (s k : ℂ) := by
  let a := (Fintype.card (Site t w) : ℂ)
  let W := Matrix.of (fun x k : Site t w => rectWave k x)
  let U := Matrix.of (fun k x : Site t w => a⁻¹ * star (rectWave k x))
  have hi := inverse_of_fourier_eigenvalues H W U s
    (rectWave_column_inverse (t := t) (w := w)).2 hs hdet heig
  change (H⁻¹.map Complex.ofReal) x y = _
  rw [hi, mul_apply]
  simp only [mul_diagonal]
  change (∑ k, (rectWave k x * (s k : ℂ)⁻¹) * (a⁻¹ * star (rectWave k y))) = _
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by rw [div_eq_mul_inv]; ring

private theorem diagonal_difference_of_fourier {t w : ℕ} [NeZero t] [NeZero w]
    (B : Matrix (Site t w) (Site t w) ℝ) (s : Site t w → ℝ)
    (hB : ∀ i j, (B i j : ℂ) = (Fintype.card (Site t w) : ℂ)⁻¹ *
      ∑ k, rectWave k i * star (rectWave k j) / (s k : ℂ)) (x o : Site t w) :
    B x x - B x o - B o x + B o o = (Fintype.card (Site t w) : ℝ)⁻¹ *
      ∑ k ∈ univ.erase 0, ‖rectWave k x - rectWave k o‖ ^ 2 / s k := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_div, hB,
    ← mul_sub, ← mul_add, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  have hterm (k : Site t w) :
      rectWave k x * star (rectWave k x) / (s k : ℂ) -
        rectWave k x * star (rectWave k o) / (s k : ℂ) -
        rectWave k o * star (rectWave k x) / (s k : ℂ) +
        rectWave k o * star (rectWave k o) / (s k : ℂ) =
      (↑(‖rectWave k x - rectWave k o‖ ^ 2) : ℂ) / (s k : ℂ) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    change _ = (rectWave k x - rectWave k o) * star (rectWave k x - rectWave k o) / (s k : ℂ)
    rw [star_sub]
    ring
  simp_rw [hterm]
  rw [← univ.sum_erase_add (a := (0 : Site t w)) _ (mem_univ _)]
  simp [rectWave_zero_frequency]

private theorem diagonal_fourier_bound {t w : ℕ} [NeZero t] [NeZero w]
    (s : Site t w → ℝ) (hs : ∀ k ≠ 0, 0 < s k) (x o : Site t w) :
    let a := (Fintype.card (Site t w) : ℝ)
    a⁻¹ * (∑ k ∈ univ.erase 0, ‖rectWave k x - rectWave k o‖ ^ 2 / s k) ≤
      4 / a * ∑ k ∈ univ.erase 0, (s k)⁻¹ := by
  intro a
  rw [div_eq_mul_inv, mul_comm (4 : ℝ), mul_assoc,
    mul_sum (univ.erase 0) (fun k : Site t w => (s k)⁻¹) (4 : ℝ)]
  have ha : 0 ≤ a := by
    change 0 ≤ (Fintype.card (Site t w) : ℝ)
    exact Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (inv_nonneg.mpr ha)
  have hn : ‖rectWave k x - rectWave k o‖ ≤ 2 := by
    simpa only [rectWave_norm_one, one_add_one_eq_two] using
      norm_sub_le (rectWave k x) (rectWave k o)
  have hsq : ‖rectWave k x - rectWave k o‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (rectWave k x - rectWave k o)]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (hs k (ne_of_mem_erase hk)).le)

private theorem pinned_trace_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι)
    (S : Matrix {x : ι // x ≠ o} {x : ι // x ≠ o} ℝ) (V : ℝ)
    (hS : ∀ x, S x x ≤ V) (d : ℕ) :
    (d : ℝ) * S.trace ≤ (d : ℝ) * ((Fintype.card ι : ℝ) - 1) * V := by
  have : Nonempty ι := ⟨o⟩
  have hc : (Fintype.card {x : ι // x ≠ o} : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Fintype.card_subtype_compl (· = o), Fintype.card_subtype_eq,
      Nat.cast_sub (Fintype.card_pos (α := ι)), Nat.cast_one]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    S.trace ≤ ∑ _x : {x : ι // x ≠ o}, V := sum_le_sum fun x _ => hS x
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hc]

theorem PinnedGaussianFourier.proof : PinnedGaussianFourier.Stmt := by
  intro t w _ _ K o symbol hK hzero hpos heig a A S V
  let H := K + Matrix.of (fun _ _ => a⁻¹)
  let W : Matrix (Site t w) (Site t w) ℂ := Matrix.of fun x k => rectWave k x
  let U : Matrix (Site t w) (Site t w) ℂ :=
    Matrix.of fun k x => (Fintype.card (Site t w) : ℂ)⁻¹ * star (rectWave k x)
  let s : Site t w → ℝ := fun k => if k = 0 then 1 else symbol k
  have hs (k : Site t w) : s k ≠ 0 := by
    by_cases hk : k = 0
    · simp [s, hk]
    · simpa only [s, ite_eq_right hk] using (hpos k hk).ne'
  have hHW : H.map Complex.ofReal * W = W * diagonal (fun k => (s k : ℂ)) :=
    shifted_fourier_eigenvalues K symbol hzero heig
  have hdet := det_of_fourier_eigenvalues H W U s
    (rectWave_column_inverse (t := t) (w := w)).2 hHW
  have hdet0 : H.det ≠ 0 := hdet ▸ prod_ne_zero_iff.mpr (fun k _ => hs k)
  have hrow (i : Site t w) : ∑ j, K i j = 0 := by
    apply Complex.ofReal_injective
    simpa [rectWave_zero_frequency, hzero] using heig 0 i
  have hker := constant_kernel_of_shifted_det K o hrow hdet0
  obtain ⟨hA, _, hcof, hcov⟩ := PinnedGaussianKernel.proof K o hK hrow hker
  have hprod : H.det = ∏ k ∈ univ.erase 0, symbol k := by
    rw [hdet, ← univ.prod_erase_mul (a := (0 : Site t w)) s (mem_univ _)]
    simp only [s, ite_eq_left rfl, mul_one]
    exact prod_congr rfl fun k hk => ite_eq_right (ne_of_mem_erase hk)
  have hcof' : A.det = H.det / a := hcof
  have hdiag (x : {x : Site t w // x ≠ o}) :
      S x x = a⁻¹ * ∑ k ∈ univ.erase 0, ‖rectWave k x - rectWave k o‖ ^ 2 / symbol k := by
    have hr := diagonal_difference_of_fourier H⁻¹ s
      (fourier_covariance_entry H s hdet0 hs hHW) x o
    change (pinnedMatrix K o)⁻¹ x x = _
    rw [hcov x x]
    change (H⁻¹ x x - a⁻¹) - (H⁻¹ x o - a⁻¹) - (H⁻¹ o x - a⁻¹) +
      (H⁻¹ o o - a⁻¹) = _
    calc
      _ = H⁻¹ x x - H⁻¹ x o - H⁻¹ o x + H⁻¹ o o := by ring
      _ = _ := by
        rw [hr]
        congr 1
        exact sum_congr rfl fun k hk => by
          rw [show s k = symbol k from ite_eq_right (ne_of_mem_erase hk)]
  have hbound (x : {x : Site t w // x ≠ o}) : S x x ≤ V := by
    rw [hdiag]
    exact diagonal_fourier_bound symbol hpos x o
  exact ⟨hA, hcof'.trans (congrArg (· / a) hprod), fun x => ⟨hdiag x, hbound x⟩,
    pinned_trace_bound o S V hbound⟩

end SigmaModel.Bg


