module

public import YMFlow.M456.Proofs.RootComparisons.Transport
public import YMFlow.M456.Proofs.RootComparisons.Mat
public import YMFlow.Lib.Misc.RR2
public import YMFlow.Lib.Resolvent.Resolvent10
public import YMFlow.Lib.Torus.Torus11
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: the block of the transported kernel

`|Ad_T - 1| ≤ 2‖T - 1‖`; the block of `K[V]` at `(x,y)` minus `K(e,e')` times the identity is bounded by the
difference of the periodic and the plain kernel and by `|K(e,e')| ‖V[x,y] - 1‖`; the periodic kernel at
two links of `Y_r` differs from the kernel on `ℤ⁴` by `e^{-νL/2} W`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {L : ℕ+}

theorem norm_adSU_sub_le (hN : 0 < N) (T : SU N) (X : Lie N) :
    ‖adSU T X - X‖ ≤ 2 * ‖Lib.SUChart.mat T - 1‖ * ‖X‖ := by
  have hm : (adSU T X - X).mat = Lib.SUChart.mat T * X.mat * star (Lib.SUChart.mat T) - X.mat := rfl
  have h1 : Lib.SUChart.mat T * X.mat * star (Lib.SUChart.mat T) - X.mat =
      (Lib.SUChart.mat T - 1) * X.mat * Lib.SUChart.mat T⁻¹ + X.mat * (Lib.SUChart.mat T⁻¹ - 1) := by
    rw [Lib.Resolvent.mat_inv]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have h2 : ‖(adSU T X - X).mat‖ ≤ 2 * ‖Lib.SUChart.mat T - 1‖ * ‖X.mat‖ := by
    rw [hm, h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul_right]
    have h3 := Matrix.frobenius_norm_mul (Lib.SUChart.mat T - 1) X.mat
    have h4 := Matrix.frobenius_norm_mul X.mat (Lib.SUChart.mat T⁻¹ - 1)
    have h5 : ‖Lib.SUChart.mat T⁻¹ - 1‖ = ‖Lib.SUChart.mat T - 1‖ := by
      have := norm_inv_sub_inv T 1
      rwa [inv_one] at this
    rw [h5] at h4
    nlinarith [norm_nonneg (Lib.SUChart.mat T - 1), norm_nonneg X.mat]
  rw [YMFlow.Lib.SUChart.frob_lie, YMFlow.Lib.SUChart.frob_lie] at h2
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have : Real.sqrt N * ‖adSU T X - X‖ ≤ Real.sqrt N * (2 * ‖Lib.SUChart.mat T - 1‖ * ‖X‖) := by
    linarith
  exact le_of_mul_le_mul_left this hs

theorem one_apply_eq_inner (a b : LieIdx N) :
    (1 : Matrix (LieIdx N) (LieIdx N) ℝ) a b = inner ℝ (lieBasis N a) (lieBasis N b) := by
  rw [orthonormal_iff_ite.mp (lieBasis N).orthonormal a b, Matrix.one_apply]

theorem abs_inner_ad_sub_le (hN : 0 < N) (T : SU N) (a b : LieIdx N) :
    |inner ℝ (lieBasis N a) (adSU T (lieBasis N b)) - (1 : Matrix (LieIdx N) (LieIdx N) ℝ) a b| ≤
      2 * ‖Lib.SUChart.mat T - 1‖ := by
  rw [one_apply_eq_inner, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1 a, one_mul]
  have := norm_adSU_sub_le hN T (lieBasis N b)
  rwa [(lieBasis N).orthonormal.1 b, mul_one] at this

private theorem abs_inner_ad_le (T : SU N) (a b : LieIdx N) :
    |inner ℝ (lieBasis N a) (adSU T (lieBasis N b))| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [YMFlow.Lib.SUChart.norm_adSU, (lieBasis N).orthonormal.1 a, (lieBasis N).orthonormal.1 b,
    one_mul]

/-- The block of the transported kernel against a multiple of the identity. -/
theorem kblock_le (hN : 0 < N) (Kk : Link ℤ → Link ℤ → ℝ) (V : Field (Torus L) (SU N))
    (x y : Link (Torus L)) (k0 : ℝ) :
    matOpNorm (blockOf (transportedKern Kk V) x y - k0 • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) ≤
      (Fintype.card (LieIdx N) : ℝ) ^ 2 *
        (|perKern L L Kk x y - k0| + 2 * |k0| * ‖Lib.SUChart.mat (transportProd V x.1 y.1) - 1‖) := by
  refine (YMFlow.Lib.Misc.matOpNorm_le _).trans ?_
  have hb : ∀ a b, |(blockOf (transportedKern Kk V) x y - k0 • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) a b| ≤
      |perKern L L Kk x y - k0| + 2 * |k0| * ‖Lib.SUChart.mat (transportProd V x.1 y.1) - 1‖ := by
    intro a b
    set I := inner ℝ (lieBasis N a) (adSU (transportProd V x.1 y.1) (lieBasis N b))
    have e : (blockOf (transportedKern Kk V) x y - k0 • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) a b =
        (perKern L L Kk x y - k0) * I + k0 * (I - (1 : Matrix (LieIdx N) (LieIdx N) ℝ) a b) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, blockOf, transportedKern, I]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := abs_inner_ad_le (transportProd V x.1 y.1) a b
    have h2 := abs_inner_ad_sub_le hN (transportProd V x.1 y.1) a b
    have h3 := abs_nonneg (perKern L L Kk x y - k0)
    have h4 := abs_nonneg k0
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h4]
  calc ∑ a, ∑ b, |(blockOf (transportedKern Kk V) x y - k0 • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) a b|
      ≤ ∑ _a : LieIdx N, ∑ _b : LieIdx N,
          (|perKern L L Kk x y - k0| + 2 * |k0| * ‖Lib.SUChart.mat (transportProd V x.1 y.1) - 1‖) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hb a b
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The periodic kernel at two links of `Y_r` against the kernel on `ℤ⁴`. -/
theorem perKern_linkAt {Kk : Kern} (hT : Kk.TransInv) {ν W : ℝ} (hν : 0 ≤ ν)
    (hR : YMFlow.Lib.OneStep.WRow Kk ν W) (z : Pt (Torus L)) (e e' : Link ℤ)
    (hd : 2 * ldist e e' ≤ (L : ℕ)) :
    |perKern L L Kk (linkAt z e) (linkAt z e') - Kk e e'| ≤ Real.exp (-(ν * (L : ℕ) / 2)) * W := by
  have hl : ∀ f : Link ℤ, linkAt z f = projLink L (f.1 + liftPt z, f.2) := by
    intro f
    simp only [linkAt, projLink, YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Torus.proj_liftPt, add_comm z]
  have hK : Kk (e.1 + liftPt z, e.2) (e'.1 + liftPt z, e'.2) = Kk e e' := hT (liftPt z) e e'
  have hd' : 2 * ldist (e.1 + liftPt z, e.2) (e'.1 + liftPt z, e'.2) ≤ (L : ℕ) := by
    have : ldist (e.1 + liftPt z, e.2) (e'.1 + liftPt z, e'.2) = ldist e e' :=
      YMFlow.Lib.Series.pdist_add_right _ _ _
    rw [this]; exact hd
  rw [hl, hl, ← hK]
  exact YMFlow.Lib.Resolvent.perKern_approx hT hν hR L _ _ hd'

end YMFlow.M456.Proofs.RootComparisons
