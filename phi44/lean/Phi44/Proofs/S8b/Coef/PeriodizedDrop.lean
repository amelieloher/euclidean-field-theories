module

public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.Foundations.S7.ReferenceChainZ4
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Proofs.S8b.Coef.ShortestLift
import Phi44.Proofs.S8b.Coef.LiftedShortLine
import Phi44.Proofs.S8b.Coef.LatticeReverse
import Phi44.Proofs.S8b.Coef.ReverseStep
import Phi44.Proofs.S8b.Coef.ShortPeriodization
import Phi44.Proofs.S7.RefZ4Limit.Geometry

/-!
# Periodization of the covariance decrease

The torus and lattice reverse steps identify their first covariance drops
as sandwiches. Periodization commutes with the short sandwich, giving the
identity used at paper line 2164.
-/

open Matrix

namespace Phi44.Proofs

/-- The residue of a lattice site commutes with transporting a side equality. -/
public theorem coef_reduce_siteCast {N N' : ℕ} (h : N = N') (x : Site) :
    siteCast h (coef_reduce N x) = coef_reduce N' x := by
  subst N'
  rfl

/-- At positive mass the first covariance drop on the torus is the
periodization of the first lattice covariance drop. -/
public theorem coef_stepDecrease_one_periodize
    (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (hr : ReferenceChain.Stmt) (hl : ReferenceChain.onZ4.Stmt) (hc : ReferenceChain.compose.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹) (x y : Site) :
    let S := b ^ (m + 1 - 0) * N
    HasSum (fun w : Site => stepDecreaseZ4 b m ν t 1 (x + (S : ℤ) • w) y)
      (stepDecrease b m N ν t 1 (coef_reduce S x) (coef_reduce S y)) := by
  intro S
  have hgauss := hg
  obtain ⟨a, ha, B, hB, hg⟩ := hg
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h₁ : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
  let D := b * N
  let L := b ^ (m - 0)
  let F := condMeanZ4 b 0 m ν t x
  let G := condMeanZ4 b 0 m ν t y
  let A := refGammaZ4 b m ν t
  let Aₜ := refGamma b m N ν t
  let Fₜ := condMean b 0 m D ν t (coef_reduce (L * D) x)
  let Gₜ := condMean b 0 m D ν t (coef_reduce (L * D) y)
  have hGau := hg b hb ho m ν hν t ⟨h₁.1.le, h₁.2⟩
  have hF : Summable F := (hGau.2.2.2.2.2.2.2.2.1 x).summable
  have hG : Summable G := (hGau.2.2.2.2.2.2.2.2.1 y).summable
  have hFₜ := coef_condMean_row_periodize_lift hv hb ho (hN.mul_left b) 0 m (Nat.zero_le _) hν h₁ x
  have hGₜ := coef_condMean_row_periodize_lift hv hb ho (hN.mul_left b) 0 m (Nat.zero_le _) hν h₁ y
  have hAₜ := coef_refGammaZ4_periodize_lift hv hb ho hN m hν h₁
  let E (u : Site) := Real.exp (-(a / b) * siteNorm u)
  have hE : Summable E := by
    simpa only [E, sub_zero] using refZ4_exp_summable (div_pos ha hb₀) 0
  have hA (v : Site) : Summable (fun u => |A u v|) ∧ ∑' u, |A u v| ≤ B * ∑' u, E u := by
    let e := Equiv.subRight v
    have hs : Summable (fun u => B * E (e u)) := (e.summable_iff.mpr hE).mul_left B
    have hh (u : Site) : |A u v| ≤ B * E (e u) := by
      change _ ≤ B * Real.exp (-(a / b) * siteNorm (u - v))
      rw [show -(a / b) * siteNorm (u - v) = -a * siteNorm (u - v) / b by ring]
      exact hGau.2.2.2.2.2.2.1 u v
    have h := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hh
    refine ⟨h, (h.tsum_le_tsum hh hs).trans_eq ?_⟩
    rw [tsum_mul_left]
    exact congrArg (B * ·) (e.tsum_eq E)
  have h := coef_short_sandwich_periodize F G A Fₜ Gₜ Aₜ hF hG hFₜ hGₜ hAₜ hA
  have hS : L * D = S := levelZero_side_eq b m N
  have htarget :
      stepDecrease b m N ν t 1 (coef_reduce S x) (coef_reduce S y) =
        ∑ u, ∑ v, Fₜ u * Aₜ u v * Gₜ v := by
    rw [coef_stepDecrease_one hr hc b ho N m ν t (by linarith [hν.1]) ht.1]
    have hcast (z : Site) : (siteCast hS).symm (coef_reduce S z) = coef_reduce (L * D) z := by
      rw [← coef_reduce_siteCast hS z, Equiv.symm_apply_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Finset.sum_mul]
    change (∑ v, ∑ u, condMean b 0 m D ν t ((siteCast hS).symm (coef_reduce S x)) u *
      Aₜ u v * condMean b 0 m D ν t ((siteCast hS).symm (coef_reduce S y)) v) = _
    simp only [hcast, Fₜ, Gₜ]
    exact Finset.sum_comm
  rw [htarget]
  refine h.congr_fun fun w => ?_
  have h₀ := coef_stepDecreaseZ4_one hl hgauss b hb ho m ν hν t ⟨ht.1.le, ht.2⟩
      (x + (S : ℤ) • w) y
  rw [← h₀.tsum_eq]
  have hshift (u : Site) : condMeanZ4 b 0 m ν t (x + (S : ℤ) • w) u =
      F (u - (D : ℤ) • w) := by
    rw [← hS, Nat.cast_mul, mul_smul]
    conv_lhs => rw [show u = (u - (D : ℤ) • w) + (D : ℤ) • w by abel,
      coef_condMeanZ4_shift]
  exact tsum_congr fun uv => by rw [hshift]

end Phi44.Proofs
