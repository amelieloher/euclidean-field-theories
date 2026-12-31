module

public import YMFlow.Lib.LatticeSym.LatticeSym01
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# x.covexp, helper: the derivatives of a product of two functions which vanish to second order

05:31, "By the Leibniz rule `D⁴(FF')(1)[A,A,A,A] = 6 D²F(1)[A,A] D²F'(1)[A,A]`", in the polarised form:
for `φ, ψ` of class `C⁴` with `φ(0) = ψ(0) = 0`, `Dφ(0) = Dψ(0) = 0` the derivatives of `φψ` at `0` of the
orders `1, 2, 3` vanish, and the fourth is the sum of the six products of second derivatives. The
derivatives are computed through the operators `∂_a f = fderiv f · a`.
-/

@[expose] public section

namespace YMFlow.M2.Proofs.CovExp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the direction `a`. -/
noncomputable def pd (a : E) (f : E → ℝ) : E → ℝ := fun y => fderiv ℝ f y a

theorem contDiff_pd {n : ℕ} {f : E → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (a : E) :
    ContDiff ℝ n (pd a f) :=
  (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

theorem pd_mul {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (a : E) :
    pd a (fun y => f y * g y) = fun y => pd a f y * g y + f y * pd a g y := by
  funext y
  unfold pd
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero y) (hg.differentiable one_ne_zero y)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem pd_add {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (a : E) :
    pd a (fun y => f y + g y) = fun y => pd a f y + pd a g y := by
  funext y
  unfold pd
  rw [fderiv_fun_add (hf.differentiable one_ne_zero y) (hg.differentiable one_ne_zero y)]
  rfl

theorem iteratedFDeriv_one_pd (f : E → ℝ) (y a : E) : iteratedFDeriv ℝ 1 f y ![a] = pd a f y := by
  rw [iteratedFDeriv_one_apply]; rfl

/-- One more derivative is `∂_a` of the derivative along the other arguments. -/
theorem iteratedFDeriv_cons_pd {n : ℕ} {f : E → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (a : E)
    (w : Fin n → E) (y : E) :
    iteratedFDeriv ℝ (n + 1) f y (Matrix.vecCons a w) = pd a (fun z => iteratedFDeriv ℝ n f z w) y := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y :=
    hf.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  rw [iteratedFDeriv_succ_apply_left, pd, YMFlow.Lib.LatticeSym.fderiv_multi_apply hd]
  rfl

theorem iteratedFDeriv_two_pd {f : E → ℝ} (hf : ContDiff ℝ 2 f) (y a b : E) :
    iteratedFDeriv ℝ 2 f y ![a, b] = pd a (pd b f) y := by
  rw [iteratedFDeriv_cons_pd (n := 1) (by exact_mod_cast hf)]
  simp only [iteratedFDeriv_one_pd]

theorem iteratedFDeriv_three_pd {f : E → ℝ} (hf : ContDiff ℝ 3 f) (y a b c : E) :
    iteratedFDeriv ℝ 3 f y ![a, b, c] = pd a (pd b (pd c f)) y := by
  rw [iteratedFDeriv_cons_pd (n := 2) (by exact_mod_cast hf)]
  simp only [iteratedFDeriv_two_pd (hf.of_le (by norm_num))]

theorem iteratedFDeriv_four_pd {f : E → ℝ} (hf : ContDiff ℝ 4 f) (y a b c d : E) :
    iteratedFDeriv ℝ 4 f y ![a, b, c, d] = pd a (pd b (pd c (pd d f))) y := by
  rw [iteratedFDeriv_cons_pd (n := 3) (by exact_mod_cast hf)]
  simp only [iteratedFDeriv_three_pd (hf.of_le (by norm_num))]

/-- The second derivative of a product. -/
theorem pd_two_mul {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (a b : E) :
    pd a (pd b fun y => f y * g y) = fun y =>
      (pd a (pd b f) y * g y + pd b f y * pd a g y) + (pd a f y * pd b g y + f y * pd a (pd b g) y) := by
  have f1 := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have g1 := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have fb : ContDiff ℝ 1 (pd b f) := by exact_mod_cast contDiff_pd (n := 1) (by exact_mod_cast hf) b
  have gb : ContDiff ℝ 1 (pd b g) := by exact_mod_cast contDiff_pd (n := 1) (by exact_mod_cast hg) b
  rw [pd_mul f1 g1, pd_add (fb.mul g1) (f1.mul gb), pd_mul fb g1, pd_mul f1 gb]

section Vanish

variable {φ ψ : E → ℝ} (hφ : ContDiff ℝ 4 φ) (hψ : ContDiff ℝ 4 ψ) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
  (hφ1 : ∀ a, pd a φ 0 = 0) (hψ1 : ∀ a, pd a ψ 0 = 0)
include hφ hψ

/-- The third derivative of a product, as a function. -/
theorem pd_three_mul (a b c : E) :
    pd a (pd b (pd c fun y => φ y * ψ y)) = fun y =>
      ((pd a (pd b (pd c φ)) y * ψ y + pd b (pd c φ) y * pd a ψ y) +
        (pd a (pd c φ) y * pd b ψ y + pd c φ y * pd a (pd b ψ) y)) +
      ((pd a (pd b φ) y * pd c ψ y + pd b φ y * pd a (pd c ψ) y) +
        (pd a φ y * pd b (pd c ψ) y + φ y * pd a (pd b (pd c ψ)) y)) := by
  have f2 := hφ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have g2 := hψ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have fc : ContDiff ℝ 3 (pd c φ) := by exact_mod_cast contDiff_pd (n := 3) (by exact_mod_cast hφ) c
  have gc : ContDiff ℝ 3 (pd c ψ) := by exact_mod_cast contDiff_pd (n := 3) (by exact_mod_cast hψ) c
  have fc2 := fc.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have gc2 := gc.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have k : ∀ {u v : E → ℝ}, ContDiff ℝ 2 u → ContDiff ℝ 2 v → ContDiff ℝ 1 (pd b fun y => u y * v y) :=
    fun hu hv => by exact_mod_cast contDiff_pd (n := 1) (by exact_mod_cast hu.mul hv) b
  rw [pd_mul (f2.of_le (by norm_num)) (g2.of_le (by norm_num)),
    pd_add ((fc2.mul g2).of_le (by norm_num)) ((f2.mul gc2).of_le (by norm_num)),
    pd_add (k fc2 g2) (k f2 gc2), pd_two_mul fc2 g2, pd_two_mul f2 gc2]

include hφ0 hψ0 hφ1 hψ1

/-- The derivatives of orders one, two and three of the product vanish at `0`. -/
theorem iteratedFDeriv_mul_vanish (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 3) :
    iteratedFDeriv ℝ j (fun y => φ y * ψ y) 0 = 0 := by
  have hm := hφ.mul hψ
  ext w
  interval_cases j
  · rw [show w = ![w 0] from funext fun i => by fin_cases i; rfl, iteratedFDeriv_one_pd,
      pd_mul (hφ.of_le (by norm_num)) (hψ.of_le (by norm_num))]
    simp [hφ0, hψ0]
  · rw [show w = ![w 0, w 1] from funext fun i => by fin_cases i <;> rfl,
      iteratedFDeriv_two_pd (hm.of_le (by norm_num)),
      pd_two_mul (hφ.of_le (by norm_num)) (hψ.of_le (by norm_num))]
    simp [hφ0, hψ0, hφ1]
  · rw [show w = ![w 0, w 1, w 2] from funext fun i => by fin_cases i <;> rfl,
      iteratedFDeriv_three_pd (hm.of_le (by norm_num)), pd_three_mul hφ hψ]
    simp [hφ0, hψ0, hφ1, hψ1]

/-- **The polarised Leibniz rule** (05:31): the fourth derivative of the product at `0`. -/
theorem iteratedFDeriv_four_mul (a b c d : E) :
    iteratedFDeriv ℝ 4 (fun y => φ y * ψ y) 0 ![a, b, c, d] =
      iteratedFDeriv ℝ 2 φ 0 ![a, b] * iteratedFDeriv ℝ 2 ψ 0 ![c, d] +
      iteratedFDeriv ℝ 2 φ 0 ![c, d] * iteratedFDeriv ℝ 2 ψ 0 ![a, b] +
      iteratedFDeriv ℝ 2 φ 0 ![a, c] * iteratedFDeriv ℝ 2 ψ 0 ![b, d] +
      iteratedFDeriv ℝ 2 φ 0 ![b, d] * iteratedFDeriv ℝ 2 ψ 0 ![a, c] +
      iteratedFDeriv ℝ 2 φ 0 ![a, d] * iteratedFDeriv ℝ 2 ψ 0 ![b, c] +
      iteratedFDeriv ℝ 2 φ 0 ![b, c] * iteratedFDeriv ℝ 2 ψ 0 ![a, d] := by
  have l2 : (2 : WithTop ℕ∞) ≤ 4 := by norm_num
  have l1 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have f2 := hφ.of_le l2
  have g2 := hψ.of_le l2
  have k1 : ∀ {u : E → ℝ}, ContDiff ℝ 4 u → ∀ c, ContDiff ℝ 2 (pd c u) := fun hu c =>
    (show ContDiff ℝ 3 (pd c _) by exact_mod_cast contDiff_pd (n := 3) (by exact_mod_cast hu) c).of_le
      (by norm_num)
  have k2 : ∀ {u : E → ℝ}, ContDiff ℝ 4 u → ∀ c d, ContDiff ℝ 2 (pd c (pd d u)) := fun {u} hu c d => by
    have h3 : ContDiff ℝ 3 (pd d u) := by exact_mod_cast contDiff_pd (n := 3) (by exact_mod_cast hu) d
    exact_mod_cast contDiff_pd (n := 2) (by exact_mod_cast h3) c
  have kb : ∀ {u : E → ℝ}, ContDiff ℝ 2 u → ContDiff ℝ 1 (pd b u) := fun hu => by
    exact_mod_cast contDiff_pd (n := 1) (by exact_mod_cast hu) b
  have m1 := (k2 hφ c d).mul g2
  have m2 := (k1 hφ d).mul (k1 hψ c)
  have m3 := (k1 hφ c).mul (k1 hψ d)
  have m4 := f2.mul (k2 hψ c d)
  simp only [iteratedFDeriv_two_pd f2, iteratedFDeriv_two_pd g2]
  rw [iteratedFDeriv_four_pd (hφ.mul hψ), pd_two_mul f2 g2,
    pd_add ((m1.add m2).of_le l1) ((m3.add m4).of_le l1), pd_add (m1.of_le l1) (m2.of_le l1),
    pd_add (m3.of_le l1) (m4.of_le l1), pd_add ((kb m1).add (kb m2)) ((kb m3).add (kb m4)),
    pd_add (kb m1) (kb m2), pd_add (kb m3) (kb m4), pd_two_mul (k2 hφ c d) g2,
    pd_two_mul (k1 hφ d) (k1 hψ c), pd_two_mul (k1 hφ c) (k1 hψ d), pd_two_mul f2 (k2 hψ c d)]
  simp only [hφ0, hψ0, hφ1, hψ1]
  ring

end Vanish

end YMFlow.M2.Proofs.CovExp
