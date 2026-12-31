module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart10

/-!
# YMFlow.Lib.Critical.Critical04

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.PolyGen.Md`
- `YMFlow.M3.Proofs.PolyGen.Pair`
- `YMFlow.M3.Proofs.PolyGen.Gen`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ}

/-- `P(p,q)(t) = (tp)A + (t²q)A²`. -/
def Pf (X : Lie N) (p q t : ℝ) : LieEnd N := (t * p) • adMat X + (t ^ 2 * q) • adMat X ^ 2

/-- The coefficients of `E(rt)P(p,q)`: `0`, `p`, `rp + q`. -/
def ec (r p q : ℝ) (j : ℕ) : ℝ := if j = 1 then p else if j = 2 then r * p + q else 0

theorem perpV_apply (y : Dir → ℝ) (j : Dir) :
    perpV y j = if j = 0 then y 1 else if j = 1 then -y 0 else 0 := by
  fin_cases j <;> simp [perpV, OmegaM, Matrix.mulVec, dotProduct]

theorem ec_neg (r p q : ℝ) (j : ℕ) : ec r (-p) (-q) j = -ec r p q j := by
  unfold ec; split_ifs <;> ring

theorem abs_ec_le (r p q : ℝ) (j : ℕ) : |ec r p q j| ≤ |p| + |r| * |p| + |q| := by
  unfold ec
  have h1 := abs_nonneg p
  have h2 := abs_nonneg q
  have h3 := mul_nonneg (abs_nonneg r) h1
  split_ifs
  · linarith
  · calc |r * p + q| ≤ |r * p| + |q| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; linarith
  · simp; linarith

theorem midpt_apply (e : Link ℤ) (a : Dir) : midpt e a = (e.1 a : ℝ) + if a = e.2 then 1 / 2 else 0 := by
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The coefficient of `A²` in (e.polygen). -/
def qGen (i j : Dir) (x : Dir → ℝ) : ℝ :=
  (1 / 2) * perpV x i * perpV x j + ((if i = j then esq x else 0) + 2 * x i * x j) / 24

theorem cc0_pos : 0 < YMFlow.Lib.Laplace.kap := by unfold YMFlow.Lib.Laplace.kap; positivity

theorem cc0_le_one : YMFlow.Lib.Laplace.kap ≤ 1 := by
  unfold YMFlow.Lib.Laplace.kap
  rw [div_le_one (by positivity)]
  nlinarith [Real.two_le_pi]

/-- `m₁(j,y) = c(y^⊥)_j/2`. -/
def m1 (j : Dir) (y : Dir → ℝ) : ℝ := YMFlow.Lib.Laplace.kap * perpV y j / 2

/-- `m₂(j,y) = -c(|y|²/48 - 1/192)y_j`. -/
def m2 (j : Dir) (y : Dir → ℝ) : ℝ := -(YMFlow.Lib.Laplace.kap * ((esq y / 48 - 1 / 192) * y j))

theorem Mdot_eq (X : Lie N) (t : ℝ) (j : Dir) (y : Dir → ℝ) : Mdot X t j y = Pf X (m1 j y) (m2 j y) t := by
  have hz : zfrak X t * zfrak X t = (t ^ 2) • adMat X ^ 2 := by
    simp only [zfrak, smul_mul_smul_comm, pow_two]
  rw [Mdot, hz]
  simp only [Pf, zfrak, m1, m2, YMFlow.Lib.Laplace.kap]
  module

/-- `m₁` at `x - m_e`. -/
def pp (x : Pt ℤ) (e : Link ℤ) : ℝ := m1 e.2 (ptR x - midpt e)

/-- `m₂` at `x - m_e`. -/
def qq (x : Pt ℤ) (e : Link ℤ) : ℝ := m2 e.2 (ptR x - midpt e)

theorem polygenRHS_eq (X : Lie N) (t : ℝ) (i j : Dir) (x : Dir → ℝ) :
    YMFlow.M3.polygenRHS X t i j x = Pf X (YMFlow.Lib.Laplace.kap * OmegaM i j) (YMFlow.Lib.Laplace.kap * qGen i j x) t := by
  have hz : zfrak X t * zfrak X t = (t ^ 2) • adMat X ^ 2 := by
    simp only [zfrak, smul_mul_smul_comm, pow_two]
  rw [YMFlow.M3.polygenRHS, hz]
  simp only [Pf, zfrak, qGen, YMFlow.Lib.Laplace.kap]
  module

/-- `|ec(ρ(x,m), m₁, m₂, n)| ≤ 3B³`, `B = 1 + |x| + |m|`. -/
theorem abs_ecM_le (x m : Dir → ℝ) (j : Dir) (n : ℕ) :
    |ec (YMFlow.Lib.Misc.kU x m) (m1 j (x - m)) (m2 j (x - m)) n| ≤ 3 * (1 + enorm4 x + enorm4 m) ^ 3 := by
  set B := 1 + enorm4 x + enorm4 m with hB
  have hx : ∀ a, |x a| ≤ enorm4 x := YMFlow.Lib.Misc.abs_le_enorm4 x
  have hm : ∀ a, |m a| ≤ enorm4 m := YMFlow.Lib.Misc.abs_le_enorm4 m
  have hx0 : 0 ≤ enorm4 x := Real.sqrt_nonneg _
  have hm0 : 0 ≤ enorm4 m := Real.sqrt_nonneg _
  have hB1 : 1 ≤ B := by linarith
  have hy : ∀ a, |(x - m) a| ≤ B := fun a => by
    rw [Pi.sub_apply]; linarith [abs_sub (x a) (m a), hx a, hm a]
  have hc := cc0_le_one
  have hc0 := cc0_pos.le
  have hp : |m1 j (x - m)| ≤ B := by
    have hperp : |perpV (x - m) j| ≤ 2 * B := by
      rw [perpV_apply]
      split_ifs
      · linarith [hy 1]
      · rw [abs_neg]; linarith [hy 0]
      · simp; linarith
    rw [m1, abs_div, abs_mul, abs_of_nonneg hc0, abs_two]
    have := mul_le_mul hc hperp (abs_nonneg _) zero_le_one
    linarith
  have hesq : esq (x - m) ≤ 4 * B ^ 2 := by
    have h : ∀ a, (x - m) a ^ 2 ≤ B ^ 2 := fun a => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy a) 2
    simp only [esq, Fin.sum_univ_four]
    linarith [h 0, h 1, h 2, h 3]
  have hq : |m2 j (x - m)| ≤ B ^ 3 := by
    have he0 : 0 ≤ esq (x - m) := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h1 : |esq (x - m) / 48 - 1 / 192| ≤ B ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    rw [m2, abs_neg, abs_mul, abs_mul, abs_of_nonneg hc0]
    calc YMFlow.Lib.Laplace.kap * (|esq (x - m) / 48 - 1 / 192| * |(x - m) j|) ≤ 1 * (B ^ 2 * B) :=
          mul_le_mul hc (mul_le_mul h1 (hy j) (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
      _ = B ^ 3 := by ring
  have hr : |YMFlow.Lib.Misc.kU x m| ≤ B ^ 2 := by
    have h1 : |x 0 + m 0| ≤ B := by linarith [abs_add_le (x 0) (m 0), hx 0, hm 0]
    have h2 : |m 1 - x 1| ≤ B := by linarith [abs_sub (m 1) (x 1), hx 1, hm 1]
    rw [YMFlow.Lib.Misc.kU, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    nlinarith [abs_nonneg (x 0 + m 0), abs_nonneg (m 1 - x 1)]
  refine (abs_ec_le _ _ _ n).trans ?_
  have hrp : |YMFlow.Lib.Misc.kU x m| * |m1 j (x - m)| ≤ B ^ 2 * B :=
    mul_le_mul hr hp (abs_nonneg _) (by positivity)
  nlinarith

/-- The value at `y` of `ℳ̇` composed with `𝒟` at the point `x` of `e'`: `(r, p, q)` at the displacement. -/
def rr (x : Pt ℤ) (e : Link ℤ) : ℝ := YMFlow.Lib.Misc.kU (ptR x) (midpt e)

/-- `ℳ̇(t)(x,e)`. -/
def Mt (X : Lie N) (t : ℝ) (x : Pt ℤ) (e : Link ℤ) : LieEnd N :=
  YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Misc.kU (ptR x) (midpt e) * t) * Pf X (m1 e.2 (ptR x - midpt e)) (m2 e.2 (ptR x - midpt e)) t

theorem magPhase_eq (X : Lie N) (t r : ℝ) : magPhase X t r = YMFlow.Lib.SUChart.Ex X (r * t) := by
  rw [magPhase, mul_comm]

/-- `E(rt)P(p,q)(t)`. -/
def EP (X : Lie N) (r p q t : ℝ) : LieEnd N := YMFlow.Lib.SUChart.Ex X (r * t) * Pf X p q t

theorem Mt_eq (X : Lie N) (t : ℝ) (x : Pt ℤ) (e : Link ℤ) :
    Mt X t x e = EP X (YMFlow.Lib.Misc.kU (ptR x) (midpt e)) (m1 e.2 (ptR x - midpt e)) (m2 e.2 (ptR x - midpt e)) t := rfl

theorem Ex_mul_EP (X : Lie N) (a r p q t : ℝ) : YMFlow.Lib.SUChart.Ex X (a * t) * EP X r p q t = EP X (a + r) p q t := by
  rw [EP, ← mul_assoc, ← YMFlow.Lib.SUChart.Ex_add, EP, add_mul]

theorem commute_Ex_Pf (X : Lie N) (r p q t : ℝ) : Commute (YMFlow.Lib.SUChart.Ex X r) (Pf X p q t) := by
  unfold Pf
  exact ((YMFlow.Lib.SUChart.commute_adMat_Ex X r).symm.smul_right _).add_right
    (((YMFlow.Lib.SUChart.commute_adMat_Ex X r).symm.pow_right 2).smul_right _)

theorem Upsilon_rh (X : Lie N) (t : ℝ) (x y : Dir → ℝ) : Upsilon X t x y = YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Misc.kU x y * t) := by
  rw [YMFlow.Lib.SUChart.Upsilon_eq_Ex]; rfl

theorem Pf_transpose (X : Lie N) (p q t : ℝ) : (Pf X p q t).transpose = Pf X (-p) q t := by
  simp only [Pf, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_pow, YMFlow.Lib.SUChart.adMat_transpose]
  rw [neg_pow_two, mul_neg, neg_smul, smul_neg]

theorem EP_transpose (X : Lie N) (r p q t : ℝ) : (EP X r p q t).transpose = EP X (-r) (-p) q t := by
  rw [EP, Matrix.transpose_mul, Pf_transpose, YMFlow.Lib.SUChart.Ex_transpose, ← (commute_Ex_Pf X _ _ _ _).eq, EP, neg_mul]

end YMFlow.Lib.Critical
