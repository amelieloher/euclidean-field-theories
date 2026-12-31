module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S8b.Coef.TorusMomentAverage
import Phi44.Proofs.S8b.Coef.PeriodizedSandwich
import Phi44.Proofs.S8b.Coef.TorusTranslation
import Phi44.Proofs.S8b.Coef.WrappedRowMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing mass-projection second moments

The mass derivative is the normalized Gram matrix of the conditional
mean. Its torus second moment is an average of the two-row displacement
moment at coincident fine sites (paper line 2158).
-/

open Matrix Finset Real

namespace Phi44.Proofs

private theorem coef_torus_row_gram_translation
    (hv : ReferenceZ4.limit.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    MatrixTranslationInvariant ((condMean b 0 m N ν t)ᵀ * condMean b 0 m N ν t) := by
  intro v u u'
  let a := coef_reduce (b ^ (m - 0) * N) ((↑(b ^ (m - 0)) : ℤ) • torusLift v)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine (Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_).symm
  change condMean b 0 m N ν t x u * condMean b 0 m N ν t x u' =
    condMean b 0 m N ν t (x + a) (u + v) * condMean b 0 m N ν t (x + a) (u' + v)
  rw [coef_condMean_torus_translate hv hb ho hN 0 m (Nat.zero_le _) hν ht x u v,
    coef_condMean_torus_translate hv hb ho hN 0 m (Nat.zero_le _) hν ht x u' v]

private theorem coef_weighted_gram_average {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι (TorusSite N) ℝ) (hGram : MatrixTranslationInvariant (Hᵀ * H))
    (w : TorusSite N → ℝ) :
    (∑ z, w z * (Hᵀ * H) 0 z) =
      (N : ℝ)⁻¹ ^ 4 * ∑ x, ∑ u, ∑ v, H x u * H x v * w (v - u) := by
  have H' := coef_torus_sandwich_moment_average H (1 : Matrix ι ι ℝ)
    (by simpa only [Matrix.mul_one] using hGram) w
  simp only [Matrix.mul_one, Matrix.one_apply, ite_mul, one_mul, zero_mul] at H'
  rw [H']
  congr 1
  apply sum_congr rfl
  intro x _
  simp

private theorem coef_norm_site_zero : siteNorm (0 : Site) = 0 := by simp [siteNorm]

/-- At fixed level the second moment of the torus mass derivative differs
from its massless lattice value by at most √t plus the inverse coarse side. -/
public theorem coef_torus_massProjection_approx
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (hgt : GaussianReference.Stmt) (htotal : ReferenceTotals.onZ4.Stmt)
    (hfourier : ReferenceKernels.fourierSeries.Stmt) (hd : ReferenceKernels.massDerivative.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ C > (0 : ℝ), ∀ (m N : ℕ) [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        |secondMoment (refInvDerivT b m N ν t) - secondMomentZ4 (refInvDerivTZ4 b m ν 0)| ≤
          C * (√t + (N : ℝ)⁻¹) := by
  obtain ⟨C, hC, htransport⟩ := coef_condMean_torus_transport_secondMoment hs hv hg htotal hfourier hd b hb ho
  obtain ⟨_, _, _, _, hgt⟩ := hgt
  refine ⟨C, hC, ?_⟩
  intro m N _ hN ν hν t ht
  let L := (b : ℝ) ^ m
  let S := b ^ (m - 0) * N
  let H := condMean b 0 m N ν t
  let M := secondMomentZ4 (refInvDerivTZ4 b m ν 0)
  let W (x : TorusSite S) := ∑ u, ∑ v, H x u * H x v * firstCoordSq (v - u)
  have he (u v : TorusSite N) : refInvDerivT b m N ν t u v = L⁻¹ ^ 2 * (Hᵀ * H) u v := by
    have d := (((hgt b hb ho).1 N hN m ν hν t ht).2.2.2.2.2.2.2.2.2.1 u v).deriv
    simpa only [refInvDerivT, Matrix.of_apply, inv_pow, L, H] using d
  have hmoment :
      (∑ z, firstCoordSq z * (Hᵀ * H) 0 z) = (N : ℝ)⁻¹ ^ 4 * ∑ x, W x :=
    coef_weighted_gram_average H (coef_torus_row_gram_translation hv hb ho hN m hν ht) firstCoordSq
  have hfinite : secondMoment (refInvDerivT b m N ν t) =
      L⁻¹ ^ 2 * ((N : ℝ)⁻¹ ^ 4 * ∑ x, W x) := by
    calc
      _ = ∑ z, firstCoordSq z * (L⁻¹ ^ 2 * (Hᵀ * H) 0 z) := by
        unfold secondMoment
        exact sum_congr rfl fun z _ => congrArg (firstCoordSq z * ·) (he 0 z)
      _ = L⁻¹ ^ 2 * (∑ z, firstCoordSq z * (Hᵀ * H) 0 z) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := congrArg (L⁻¹ ^ 2 * ·) hmoment
  have hr (x : TorusSite S) : |W x - L⁻¹ ^ 2 * M| ≤ C * L⁻¹ ^ 2 * (√t + (N : ℝ)⁻¹) := by
    have h := htransport m N hN ν hν t ht (torusLift x) (torusLift x)
    have hred : coef_reduce S (torusLift x) = x := by
      simpa only [smul_zero, add_zero] using coef_reduce_lift_period x (0 : Site)
    dsimp only at h
    rw [hred] at h
    simpa only [sub_self, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add,
      coef_norm_site_zero, add_zero, one_pow, mul_one, W, H, L, M] using h
  have hL : 0 < L := by dsimp [L]; positivity
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hS : (S : ℝ) = L * (N : ℝ) := by simp [S, L]
  have hcard : (Fintype.card (TorusSite S) : ℝ) = (S : ℝ) ^ 4 := by
    simp [TorusSite, Fintype.card_pi, ZMod.card]
  let P := L⁻¹ ^ 2 * (N : ℝ)⁻¹ ^ 4
  have hOne : P * ((S : ℝ) ^ 4 * L⁻¹ ^ 2) = 1 := by dsimp only [P]; rw [hS]; field_simp
  have he' : P * (∑ x : TorusSite S, L⁻¹ ^ 2 * M) = M := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard, ← mul_assoc, hOne, one_mul]
  change |secondMoment (refInvDerivT b m N ν t) - M| ≤ _
  rw [hfinite, ← mul_assoc]
  change |P * (∑ x, W x) - M| ≤ _
  rw [← he', ← mul_sub, ← sum_sub_distrib,
    abs_mul, abs_of_nonneg (show 0 ≤ P by dsimp [P]; positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hr x))
    (show 0 ≤ P by dsimp [P]; positivity)).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ, hcard, P]
  rw [hS]
  field_simp

end Phi44.Proofs
