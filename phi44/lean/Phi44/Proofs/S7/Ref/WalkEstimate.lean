module

public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Ref.HeatSums

/-!
# Periodized random-walk estimate

Paper lines 710–715. The nonzero periods contribute a term exponentially
small at short times, together with a time-independent term of order
`N⁻⁴`.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private def shortestLift {N : ℕ} (z : TorusSite N) : Site := fun k => (z k).valMinAbs

private theorem shortestLift_norm_sq {N : ℕ} [NeZero N] (z : TorusSite N) :
    siteNorm (shortestLift z) ^ 2 = torusDist (0 : TorusSite N) z ^ 2 := by
  rw [torusDist, siteNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : cdist ((0 : TorusSite N) k) (z k) = (z k).valMinAbs.natAbs := by
    rw [show (0 : TorusSite N) k = 0 by rfl, cdist_eq_valMinAbs, zero_sub, ZMod.natAbs_valMinAbs_neg]
  rw [h, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  rfl

private theorem shortestLift_period_eq {N : ℕ} [NeZero N] (z : TorusSite N) :
    ∃ c : Site, liftSite z = shortestLift z + (N : ℤ) • c := by
  have hc (j : Fin 4) : ∃ c : ℤ, liftSite z j - shortestLift z j = (N : ℤ) * c := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub (shortestLift z j) (liftSite z j) N).mp
    rw [liftSite_cast]
    exact ZMod.coe_valMinAbs (z j)
  choose c hc using hc
  refine ⟨c, ?_⟩
  funext j
  have h := hc j
  change liftSite z j = shortestLift z j + (N : ℤ) * c j
  linarith

private theorem shortestLift_period_dist {N : ℕ} [NeZero N] (z : TorusSite N) (v : Site) :
    ((N : ℝ) / 2) ^ 2 * ∑ k, (v k : ℝ) ^ 2 ≤
      siteNorm (shortestLift z + (N : ℤ) • v) ^ 2 := by
  rw [siteNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hz : |(shortestLift z k : ℝ)| ≤ (N : ℝ) / 2 := by
    have hh := Nat.le_div_two_iff_mul_two_le.mp ((z k).natAbs_valMinAbs_le)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h : ((shortestLift z k).natAbs : ℝ) * 2 ≤ N := by
      exact_mod_cast hh
    linarith only [h]
  let zz := (shortestLift z k : ℝ) + N * (v k : ℝ)
  have he : (((shortestLift z + (N : ℤ) • v) k : ℤ) : ℝ) = zz := by
    simp only [zz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [he, ← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_mul, abs_of_nonneg (div_nonneg hn (by norm_num : (0 : ℝ) ≤ 2))]
  by_cases hv : v k = 0
  · rw [hv, Int.cast_zero, abs_zero, mul_zero]; exact abs_nonneg _
  · have hv' : (1 : ℝ) ≤ |(v k : ℝ)| := by exact_mod_cast Int.one_le_abs hv
    have hh := abs_sub_abs_le_abs_sub ((N : ℝ) * (v k : ℝ)) (-(shortestLift z k : ℝ))
    rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_of_nonneg hn] at hh
    change _ ≤ |zz|
    nlinarith only [hh, hz, mul_le_mul_of_nonneg_left hv' hn]

private theorem walk_gaussian_tail (hwalk : RandomWalkKernel.gaussianBound.Stmt) :
    ∃ C > (0 : ℝ), ∃ L > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (j : ℕ), 1 ≤ j →
      ∀ z : TorusSite N,
        Summable (fun v : Site => randomWalkKernel j (shortestLift z + (N : ℤ) • v)) →
        (∑' v : Site, randomWalkKernel j (shortestLift z + (N : ℤ) • v)) ≤
          C / (j : ℝ) ^ 2 * Real.exp (-(torusDist (0 : TorusSite N) z ^ 2 / (C * j))) +
          L / (j : ℝ) ^ 2 * Real.exp (-((N : ℝ) ^ 2 / (8 * C * j))) + L / (N : ℝ) ^ 4 := by
  obtain ⟨C, hC, hwalk⟩ := hwalk
  let K := 256 * Real.exp 4
  let L := C * K + C * K * (8 * C) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨C, hC, L, by dsimp [L]; positivity, ?_⟩
  intro N _ j hj z hsum
  let A := (N : ℝ) ^ 2 / (8 * C * j)
  let f (v : Site) := randomWalkKernel j (shortestLift z + (N : ℤ) • v)
  let G (v : Site) := Real.exp (-A * ∑ k, (v k : ℝ) ^ 2)
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hj)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hG := ref_spatial_gaussian_sum hA
  have hzero : f 0 ≤ C / (j : ℝ) ^ 2 * Real.exp (-(torusDist 0 z ^ 2 / (C * j))) := by
    simpa only [f, smul_zero, add_zero, shortestLift_norm_sq] using hwalk j (shortestLift z) hj
  have hterm (v : Site) (hv : v ≠ 0) : f v ≤ (C / (j : ℝ) ^ 2 * Real.exp (-A)) * G v := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    have h1 : (1 : ℝ) ≤ |(v k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
    rw [one_pow, sq_abs] at hs
    have hs' := hs.trans (Finset.single_le_sum (f := fun k => (v k : ℝ) ^ 2)
      (fun i _ => sq_nonneg (v i : ℝ)) (Finset.mem_univ _))
    let S := ∑ k, (v k : ℝ) ^ 2
    have hdist : A + A * S ≤ siteNorm (shortestLift z + (N : ℤ) • v) ^ 2 / (C * j) := by
      have hh' : (A * 2) * S ≤ siteNorm (shortestLift z + (N : ℤ) • v) ^ 2 / (C * j) := by
        apply (le_div_iff₀ (mul_pos hC hj')).mpr
        have hh : (A * 2) * S * (C * j) = ((N : ℝ) / 2) ^ 2 * S := by
          dsimp only [A]
          field_simp [hC.ne', hj'.ne']
          norm_num
        rw [hh]
        exact shortestLift_period_dist z v
      exact (by nlinarith only [mul_le_mul_of_nonneg_left hs' hA.le] : A + A * S ≤ (A * 2) * S).trans hh'
    refine (hwalk j _ hj).trans ?_
    dsimp only [G, S] at *
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hdist])) (by positivity)
  have htail : (∑' v : {v : Site // v ≠ 0}, f v) ≤
      C / (j : ℝ) ^ 2 * Real.exp (-A) * (K * (1 + A⁻¹ ^ 2)) := by
    have hsg := hG.1.mul_left (C / (j : ℝ) ^ 2 * Real.exp (-A))
    change Summable (fun v : Site => (C / (j : ℝ) ^ 2 * Real.exp (-A)) * G v) at hsg
    let U : Set Site := {v | v ≠ 0}
    have hsU : Summable (fun v : U => f v) := hsum.subtype U
    have hgU : Summable (fun v : U => (C / (j : ℝ) ^ 2 * Real.exp (-A)) * G v) := hsg.subtype U
    have hh : (∑' v : U, f v) ≤ ∑' v : U, (C / (j : ℝ) ^ 2 * Real.exp (-A)) * G v :=
      hsU.tsum_le_tsum (fun v => hterm v v.property) hgU
    refine hh.trans ?_
    rw [tsum_mul_left]
    have hsub : (∑' v : U, G v) ≤ ∑' v : Site, G v := by
      rw [tsum_subtype]
      exact ((hG.1.indicator U)).tsum_le_tsum (fun v => by
        classical
        by_cases hv : v ∈ U <;> simp [hv, G, Real.exp_nonneg]) hG.1
    exact mul_le_mul_of_nonneg_left (hsub.trans hG.2) (by positivity)
  have htail' : C / (j : ℝ) ^ 2 * Real.exp (-A) * (K * (1 + A⁻¹ ^ 2)) ≤
      L / (j : ℝ) ^ 2 * Real.exp (-A) + L / (N : ℝ) ^ 4 := by
    have he : C / (j : ℝ) ^ 2 * Real.exp (-A) * (K * (1 + A⁻¹ ^ 2)) =
        C * K / (j : ℝ) ^ 2 * Real.exp (-A) + (C * K * (8 * C) ^ 2 / (N : ℝ) ^ 4) * Real.exp (-A) := by
      dsimp only [A]
      field_simp [hC.ne', hN.ne', hj'.ne']
    rw [he]
    have hL₁ : C * K ≤ L := le_add_of_nonneg_right (by positivity)
    have hL₂ : C * K * (8 * C) ^ 2 ≤ L := le_add_of_nonneg_left (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL₁ (by positivity))
      (Real.exp_pos _).le) ((mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA.le))).trans
          (div_le_div_of_nonneg_right hL₂ (by positivity)))
  change (∑' v, f v) ≤ _
  have heq : (∑' v, f v) = f 0 + ∑' v : {v : Site // v ≠ 0}, f v := by
    classical
    have hh := (hsum.sum_add_tsum_compl (s := ({0} : Finset Site))).symm
    rw [Finset.sum_singleton, show (↑({0} : Finset Site) : Set Site)ᶜ = {v | v ≠ 0} by
      ext v; simp] at hh
    exact hh
  rw [heq, add_assoc]
  exact add_le_add hzero (htail.trans htail')

/-- Pointwise Gaussian estimate for the simple random walk on the torus. -/
public theorem torus_walk_pointwise (hwalk : RandomWalkKernel.gaussianBound.Stmt)
    (htorus : RandomWalkKernel.torus.Stmt) :
    ∃ C > (0 : ℝ), ∃ L > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (j : ℕ), 1 ≤ j →
      ∀ z : TorusSite N,
        ((1 + (8 : ℝ)⁻¹ • laplacian N) ^ j) 0 z ≤
          C / (j : ℝ) ^ 2 * Real.exp (-(torusDist (0 : TorusSite N) z ^ 2 / (C * j))) +
          L / (j : ℝ) ^ 2 * Real.exp (-((N : ℝ) ^ 2 / (8 * C * j))) + L / (N : ℝ) ^ 4 := by
  obtain ⟨C, hC, L, hL, h⟩ := walk_gaussian_tail hwalk
  refine ⟨C, hC, L, hL, ?_⟩
  intro N _ j hj z
  obtain ⟨c, hc⟩ := shortestLift_period_eq z
  obtain ⟨hs, he⟩ := htorus N j z
  rw [hc] at hs he
  let e : Site ≃ Site := Equiv.addLeft c
  have hshift (v : Site) :
      shortestLift z + (N : ℤ) • c + (N : ℤ) • v = shortestLift z + (N : ℤ) • (e v) := by
    simp only [e, Equiv.coe_addLeft, smul_add, add_assoc]
  simp_rw [hshift] at hs he
  rw [he, e.tsum_eq (fun v => randomWalkKernel j (shortestLift z + (N : ℤ) • v))]
  exact h N j hj z (e.summable_iff.mp hs)

end Phi44.Proofs
