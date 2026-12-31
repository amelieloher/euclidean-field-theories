module

public import SigmaModel.Proofs.Stable.Cone.Pairing
import Mathlib.Tactic.Linarith

/-!
# RotorWaveNonnegative

The wave-operator sign in L6479–L6485. Projection onto the kernel of the
longitudinal linear functional gives the trace bound in the coordinate basis.
-/

public section

open MvPolynomial

namespace SigmaModel

private def siteDirection {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset V) (k : Fin (d + 1)) : V × Fin (d + 1) → ℝ :=
  fun j => if j.1 ∈ S ∧ j.2 = k then 1 else 0

private theorem siteDirection_eq_sum {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset V) (k : Fin (d + 1)) :
    (∑ i ∈ S, Pi.single (i, k) (1 : ℝ)) = siteDirection S k := by
  funext j
  obtain ⟨i, a⟩ := j
  by_cases ha : a = k <;>
    simp [Finset.sum_apply, Pi.single_apply, Prod.ext_iff, siteDirection, ha]

private theorem wave_eq_trace {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset V) {G : RotorPoly V d} (hG : G.IsHomogeneous 2) :
    eval 0 (rotorWave d S G) =
      2 * eval (siteDirection S 0) G - ∑ a : Fin d, 2 * eval (siteDirection S a.succ) G := by
  have h k := (RotorCone.sum_secondPartial hG S (fun i => (i, k))).trans
    (congrArg (fun w => 2 * eval w G) (siteDirection_eq_sum S k))
  simp only [rotorWave, rotorBondDeriv, LinearMap.sum_apply, LinearMap.sub_apply, map_sum,
    map_sub, Module.End.mul_apply, rotorPartial]
  simp only [Derivation.coeFn_coe]
  simp_rw [Finset.sum_sub_distrib]
  rw [h 0]
  congr 1
  simp_rw [Finset.sum_comm (s := S) (t := (Finset.univ : Finset (Fin d)))]
  exact Finset.sum_congr rfl fun a _ => h a.succ

private theorem trace_le_of_kernel {W : Type*} [AddCommGroup W] [Module ℝ W]
    {d : ℕ} (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (L : W →ₗ[ℝ] ℝ) (hR : ∀ x, B x x ≤ L x ^ 2) (v : Fin d → W) (u : Fin d → ℝ)
    (hu : ∑ a, u a ^ 2 = 1) (U : W) (hU : U = ∑ a, u a • v a)
    (hk : ∀ a, L (v a) = u a * L U) : (∑ a, B (v a) (v a)) ≤ B U U := by
  have hterm (a : Fin d) :
      B (v a) (v a) - 2 * (u a * B (v a) U) + u a ^ 2 * B U U ≤ 0 := by
    have h := hR (v a - u a • U)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hk a, sub_self, zero_pow (by decide : 2 ≠ 0)] at h
    rw [hs U (v a)] at h
    linarith only [h]
  have hsum := Finset.sum_nonpos (s := Finset.univ) (fun a _ => hterm a)
  have hmix : (∑ a, u a * B (v a) U) = B U U := by
    calc
      _ = B (∑ a, u a • v a) U := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = _ := by rw [← hU]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hu, hmix, one_mul] at hsum
  linarith only [hsum]

private theorem transverse_zero {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset V) (u : Fin d → ℝ) (i : V) :
    (∑ a, u a • siteDirection S a.succ) (i, 0) = 0 := by
  have hne (a : Fin d) : (0 : Fin (d + 1)) ≠ a.succ := (Fin.succ_ne_zero a).symm
  simp [siteDirection, Finset.sum_apply, hne]

private theorem transverse_succ {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset V) (u : Fin d → ℝ) (i : V) (a : Fin d) :
    (∑ b, u b • siteDirection S b.succ) (i, a.succ) = if i ∈ S then u a else 0 := by
  by_cases hi : i ∈ S <;> simp [siteDirection, Finset.sum_apply, hi, mul_ite]

private theorem cone_boundary {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset V) (u : Fin d → ℝ) (hu : ∑ a, u a ^ 2 ≤ 1) (ε : ℝ) (hε : ε ^ 2 = 1) :
    siteDirection S 0 + ε • (∑ a, u a • siteDirection S a.succ) ∈ rotorCone V d := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, transverse_zero, transverse_succ,
    mul_zero, add_zero, siteDirection, Fin.succ_ne_zero, and_false, ite_false,
    and_true, zero_add]
  by_cases hi : i ∈ S
  · simpa only [hi, ite_true, mul_pow, hε, one_mul, one_pow, zero_le_one, true_and] using hu
  · simp [hi]

private theorem normalize_coefficients {d : ℕ} (c : Fin d → ℝ) (hc : 0 < ∑ a, c a ^ 2) :
    ∃ (u : Fin d → ℝ) (r : ℝ), (∑ a, u a ^ 2) = 1 ∧
      (∀ a, c a = u a * r) ∧ (∑ a, u a * c a) = r := by
  let r := √(∑ a, c a ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hrsq : r ^ 2 = ∑ a, c a ^ 2 := Real.sq_sqrt hc.le
  refine ⟨fun a => c a / r, r, ?_, ?_, ?_⟩
  · rw [← hrsq] at hc
    simp only [div_pow, ← Finset.sum_div, ← hrsq]
    exact div_self hc.ne'
  · intro a
    rw [div_mul_cancel₀ _ hr]
  · calc
      _ = ∑ a, c a ^ 2 / r := Finset.sum_congr rfl fun a _ => by ring
      _ = r := by rw [← Finset.sum_div, ← hrsq, pow_two, mul_div_cancel_right₀ _ hr]

theorem RotorWaveNonnegative.proof : RotorWaveNonnegative.Stmt := by
  classical
  intro d V G hG S
  have hCone := hG
  obtain ⟨hhom, _, hR, hsign⟩ := hG
  obtain ⟨B, hs, hd⟩ := RotorCone.exists_bilinear hhom
  let L := B (rotorAxis V d)
  let A := siteDirection S (0 : Fin (d + 1))
  let v (a : Fin d) := siteDirection S a.succ
  have hR' (x) : B x x ≤ L x ^ 2 := by
    simpa only [← hd, RotorCone.polar_eq hs hd] using hR x
  have htrace : (∑ a, B (v a) (v a)) ≤ B A A := by
    by_cases hc : 0 < ∑ a, (L (v a)) ^ 2
    · obtain ⟨u, r, hu, hcoeff, hnorm⟩ := normalize_coefficients (fun a => L (v a)) hc
      let U := ∑ a, u a • v a
      have hL : L U = r := by
        simpa only [U, map_sum, map_smul, smul_eq_mul] using hnorm
      have hkernel (a) : L (v a) = u a * L U := by rw [hL, ← hcoeff a]
      have hplus : A + U ∈ rotorCone V d := by
        simpa only [A, U, v, one_smul] using cone_boundary S u hu.le 1 (by norm_num)
      have hminus : A - U ∈ rotorCone V d := by
        simpa only [A, U, v, neg_one_smul, sub_eq_add_neg]
          using cone_boundary S u hu.le (-1) (by norm_num)
      have hPair := RotorConePairing.proof d V G hCone _ hplus _ hminus
      rw [RotorCone.polar_eq hs hd] at hPair
      simp only [map_add, map_sub, LinearMap.add_apply, hs U A] at hPair
      have hbound : B U U ≤ B A A := by linarith only [hPair]
      exact (trace_le_of_kernel B hs L hR' v u hu U rfl hkernel).trans hbound
    · have hzero (a : Fin d) : L (v a) = 0 := by
        have hle := Finset.single_le_sum (f := fun b => (L (v b)) ^ 2)
          (fun b _ => sq_nonneg (L (v b))) (Finset.mem_univ a)
        nlinarith only [hle.trans (le_of_not_gt hc)]
      have haxis : A ∈ rotorCone V d := by
        intro i
        by_cases hi : i ∈ S <;> simp [A, siteDirection, hi]
      have hnonpos (a : Fin d) : B (v a) (v a) ≤ 0 := by
        simpa only [hzero a, zero_pow (by decide : 2 ≠ 0)] using hR' (v a)
      exact (Finset.sum_nonpos fun a _ => hnonpos a).trans (hd A ▸ (hsign A haxis).1)
  rw [wave_eq_trace S hhom, ← Finset.mul_sum]
  simp only [← hd]
  linarith only [htrace]

end SigmaModel
