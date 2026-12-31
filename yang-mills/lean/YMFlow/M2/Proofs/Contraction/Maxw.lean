module

public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Forms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Resolvent.Resolvent02

/-!
# t.contraction: the Maxwell coefficient (10:375-380)

`Kern.HasMaxwell` is linear, the momenta `t e₀` (copied from M2 `Proofs/PertStep/Maxwell.lean`), the
dimension of the Lie algebra is positive for `N ≥ 2` (copied from M2 `Proofs/PertStep/Normal/WKernel.lean`),
and, new, `|π(k)| ≤ 4 Σ_{e'} (1 + |e - e'|)⁴ |k(e,e')|` for `e = (0,1)`, for every kernel with a Maxwell
coefficient: the symbol vanishes at `k = 0`, and the real part of `k̂(te₀)₁₁ - k̂(0)₁₁` is at most
`t² Σ z₀² |k|`.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow

variable {N : ℕ}

/-! ## The Maxwell coefficient is linear -/

/-! ## The bound of the Maxwell coefficient -/

theorem re_symbol_te0 {X : Kern} (hX : ∀ i i' : Dir, Summable fun z : Pt ℤ => |X (0, i) (z, i')|)
    (t : ℝ) : (X.symbolK (Lib.Laplace.te0 t) 1 1).re = ∑' z : Pt ℤ, X (0, 1) (z, 1) * Real.cos (t * z 0) := by
  have hs := Lib.Laplace.summable_row_term hX (Lib.Laplace.te0 t) 1 1
  have e : X.symbolK (Lib.Laplace.te0 t) 1 1 = ∑' z : Pt ℤ, (X (0, 1) (z, 1) : ℂ) *
      Complex.exp (Complex.I * ∑ a, (Lib.Laplace.te0 t a : ℂ) * (z a : ℂ)) := rfl
  rw [e, Complex.re_tsum hs]
  refine tsum_congr fun z => ?_
  have h1 : Complex.I * ∑ a, (Lib.Laplace.te0 t a : ℂ) * (z a : ℂ) = ((t * z 0 : ℝ) : ℂ) * Complex.I := by
    simp [Lib.Laplace.te0, Fin.sum_univ_four]
    ring
  rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem sq_le_weight (z : Pt ℤ) : ((z 0 : ℤ) : ℝ) ^ 2 ≤ (1 + (ldist ((0 : Pt ℤ), (1 : Dir)) (z, 1) : ℝ)) ^ 4 := by
  have h1 : (z 0).natAbs ≤ ldist ((0 : Pt ℤ), (1 : Dir)) (z, 1) := by
    have := Finset.le_sup (f := fun i => CoordAbs.cabs ((0 : Pt ℤ) i - z i)) (Finset.mem_univ (0 : Dir))
    simpa [ldist, pdist, CoordAbs.cabs] using this
  set d : ℝ := (ldist ((0 : Pt ℤ), (1 : Dir)) (z, 1) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h2 : |((z 0 : ℤ) : ℝ)| ≤ d := by
    have : (((z 0).natAbs : ℕ) : ℝ) ≤ d := Nat.cast_le.2 h1
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  calc ((z 0 : ℤ) : ℝ) ^ 2 = |((z 0 : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
    _ ≤ (1 + d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    _ ≤ (1 + d) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

theorem abs_re_symbol_le {X : Kern} (hX : ∀ i i' : Dir, Summable fun z : Pt ℤ => |X (0, i) (z, i')|)
    (h0 : ∑' z : Pt ℤ, X (0, 1) (z, 1) = 0) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist ((0 : Pt ℤ), (1 : Dir)) e' : ℝ)) ^ 4) *
      ‖X (0, 1) e'‖ₑ ≤ ENNReal.ofReal S) (t : ℝ) :
    |(X.symbolK (Lib.Laplace.te0 t) 1 1).re| ≤ t ^ 2 * S := by
  set g : Pt ℤ → ℝ := fun z =>
    (1 + (ldist ((0 : Pt ℤ), (1 : Dir)) (z, 1) : ℝ)) ^ 4 * |X (0, 1) (z, 1)|
  have hg0 : ∀ z, 0 ≤ g z := fun z => by positivity
  obtain ⟨hgs, hgle⟩ := Lib.Resolvent.real_sum_le g hg0 (B := ENNReal.ofReal S) ENNReal.ofReal_ne_top (by
    refine le_trans (ENNReal.tsum_le_tsum fun z => ?_) ((ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun z : Pt ℤ => ((z, 1) : Link ℤ)) (fun _ _ h => (Prod.mk.inj h).1) _).trans hS)
    simp only [g]
    rw [ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs])
  rw [ENNReal.toReal_ofReal hS0] at hgle
  have hs1 : Summable fun z : Pt ℤ => X (0, 1) (z, 1) := (hX 1 1).of_abs
  have hs2 : Summable fun z : Pt ℤ => X (0, 1) (z, 1) * Real.cos (t * z 0) := by
    refine Summable.of_norm_bounded (hX 1 1) fun z => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hb : ∀ z : Pt ℤ, ‖X (0, 1) (z, 1) * Real.cos (t * z 0) - X (0, 1) (z, 1)‖ ≤ t ^ 2 * g z := by
    intro z
    have h1 : |Real.cos (t * z 0) - 1| ≤ (t * z 0) ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one (t * z 0)])]
      have := Real.one_sub_sq_div_two_le_cos (x := t * z 0)
      nlinarith [sq_nonneg (t * z 0)]
    have e : X (0, 1) (z, 1) * Real.cos (t * z 0) - X (0, 1) (z, 1) =
        X (0, 1) (z, 1) * (Real.cos (t * z 0) - 1) := by ring
    rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |X (0, 1) (z, 1)| * |Real.cos (t * z 0) - 1| ≤ |X (0, 1) (z, 1)| * (t * z 0) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = t ^ 2 * (((z 0 : ℤ) : ℝ) ^ 2 * |X (0, 1) (z, 1)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sq_le_weight z) (abs_nonneg _))
          (sq_nonneg _)
  rw [re_symbol_te0 hX, ← sub_zero (∑' z : Pt ℤ, X (0, 1) (z, 1) * Real.cos (t * z 0)), ← h0,
    ← hs2.tsum_sub hs1, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hgs.mul_left (t ^ 2)).hasSum hb).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hgle (sq_nonneg _)

/-- **`|π(k)| ≤ 4 Σ_{e'} (1 + |e - e'|)⁴ |k(e,e')|`** at `e = (0,1)`. -/
theorem maxwell_le {X : Kern} {π : ℝ} (hX : X.HasMaxwell π) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist ((0 : Pt ℤ), (1 : Dir)) e' : ℝ)) ^ 4) *
      ‖X (0, 1) e'‖ₑ ≤ ENNReal.ofReal S) : |π| ≤ 4 * S := by
  obtain ⟨hrow, C, hC⟩ := hX
  have hent : ∀ t : ℝ, |(X.symbolK (Lib.Laplace.te0 t) 1 1).re - π * (2 * Real.sin (t / 2)) ^ 2| ≤ C * |t| ^ 3 := by
    intro t
    have h1 := (Lib.Misc.norm_entry_le_mnorm _ 1 1).trans (hC (Lib.Laplace.te0 t))
    rw [Lib.Laplace.kEuc_te0] at h1
    refine le_trans ?_ h1
    have e : (X.symbolK (Lib.Laplace.te0 t) 1 1).re - π * (2 * Real.sin (t / 2)) ^ 2 =
        ((X.symbolK (Lib.Laplace.te0 t) - (π : ℂ) • symbolK0 (Lib.Laplace.te0 t)) 1 1).re := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Lib.Laplace.symbolK0_te0, smul_eq_mul, ← Complex.ofReal_mul,
        Complex.sub_re, Complex.ofReal_re]
    rw [e]
    exact Complex.abs_re_le_norm _
  have h0 : ∑' z : Pt ℤ, X (0, 1) (z, 1) = 0 := by
    have := hent 0
    rw [re_symbol_te0 hrow] at this
    simpa using this
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → |π| - 4 * S ≤ 4 * |C| * t := by
    intro t ht0 ht1
    have h1 := hent t
    have h2 := abs_re_symbol_le hrow h0 hS0 hS t
    rw [abs_of_pos ht0] at h1
    have hs : t / 4 ≤ Real.sin (t / 2) := by
      have h1 := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith [Real.two_le_pi])
      have h2 : 1 / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
        linarith [Real.pi_le_four]
      nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ t / 2)]
    have hq : t ^ 2 / 4 ≤ (2 * Real.sin (t / 2)) ^ 2 := by nlinarith
    have h3 : |π| * (2 * Real.sin (t / 2)) ^ 2 ≤ C * t ^ 3 + t ^ 2 * S := by
      rw [← abs_of_nonneg (sq_nonneg (2 * Real.sin (t / 2))), ← abs_mul]
      have e : π * (2 * Real.sin (t / 2)) ^ 2 = (X.symbolK (Lib.Laplace.te0 t) 1 1).re -
          ((X.symbolK (Lib.Laplace.te0 t) 1 1).re - π * (2 * Real.sin (t / 2)) ^ 2) := by ring
      rw [e]
      exact (abs_sub _ _).trans (by linarith)
    have h4 : |π| * (t ^ 2 / 4) ≤ |C| * t ^ 3 + t ^ 2 * S :=
      ((mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans h3).trans (by
        have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ t ^ 3)
        linarith)
    have ht2 : 0 < t ^ 2 / 4 := by positivity
    refine le_of_mul_le_mul_right ?_ ht2
    nlinarith
  have := Lib.Misc.small_of_forall _ _ (by positivity) key
  linarith

end YMFlow.M2.Proofs.Contraction
