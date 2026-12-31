module

public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Defs.S8b.Flow
public import Mathlib.Topology.Basic
import Phi44.Proofs.S9.Flow.CovarianceGrid
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp

/-!
# Entrywise convergence of the covariance at fixed level

Fourier inversion turns each entry into a cosine test. The massive
constant-mode contribution on a tuned torus vanishes at fixed level
because the mass is proportional to the inverse square of its side.
-/

open Filter
open scoped Matrix Topology

namespace Phi44.Proofs

private noncomputable def phase (q : Fin 4 → ℝ) (x : Site) : ℝ :=
  ∑ k, q k * (x k : ℝ)

private theorem phase_eval {N : ℕ} [NeZero N] (j : TorusSite N) (x : Site) :
    Complex.exp ((phase (torusMomentum j) x : ℂ) * Complex.I) =
      Complex.exp (wavePhase j (fun k => (x k : ZMod N)) * Complex.I) := by
  let z : TorusSite N := fun k => (x k : ZMod N)
  have he (k : Fin 4) : (x k : ℝ) = (z k).val + (N : ℝ) * ((x k / (N : ℤ) : ℤ) : ℝ) := by
    have hz := Int.emod_add_mul_ediv (x k) (N : ℤ)
    rw [← ZMod.val_intCast] at hz
    exact_mod_cast hz.symm
  have hc : phase (torusMomentum j) x =
      wavePhase j z + 2 * Real.pi * (∑ k, ((j k).val : ℤ) * (x k / (N : ℤ))) := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    unfold phase torusMomentum wavePhase
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [he k]
    field_simp
  rw [hc]
  push_cast
  rw [add_mul, Complex.exp_add]
  have hp (k : ℤ) : Complex.exp ((2 * (Real.pi : ℂ) * k) * Complex.I) = 1 := by
    rw [show (2 * (Real.pi : ℂ) * k) * Complex.I = k * (2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hh : (∑ k, ((j k).val : ℂ) * (↑(x k / (N : ℤ)) : ℂ)) =
      (↑(∑ k, ((j k).val : ℤ) * (x k / (N : ℤ))) : ℂ) := by push_cast; rfl
  change _ = Complex.exp (wavePhase j z * Complex.I)
  rw [hh, hp, mul_one]

private theorem phase_sub (q : Fin 4 → ℝ) (x y : Site) :
    phase q (x - y) = phase q x - phase q y := by
  simp only [phase, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

private theorem refCov_cosine {b m N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x y : Site) :
    refCov b m N ν t (fun k => (x k : ZMod N)) (fun k => (y k : ZMod N)) =
      (∑ j : TorusSite N, Real.cos (phase (torusMomentum j) (x - y)) *
        (tau b m + ∑ k : Fin 4 → Fin (b ^ m),
          aliasF (b ^ m) (torusMomentum j) k ^ 2 /
            aliasA (b ^ m) ν t (torusMomentum j) k)) / (N : ℝ) ^ 4 := by
  let a (j : TorusSite N) : ℝ := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k
  let u : TorusSite N := fun k => (x k : ZMod N)
  let v : TorusSite N := fun k => (y k : ZMod N)
  have h := ((torusFourier N).2.2.2 (refCov b m N ν t) (fun j => (a j : ℂ))
    (ha b hb ho N hN m ν hν t ht)).1 u v
  have hphase (j : TorusSite N) :
      (a j : ℂ) * Complex.exp (wavePhase j u * Complex.I) * Complex.exp (-(wavePhase j v * Complex.I)) =
        (a j : ℂ) * Complex.exp ((phase (torusMomentum j) (x - y) : ℂ) * Complex.I) := by
    rw [mul_assoc, Complex.exp_neg, ← phase_eval j x, ← phase_eval j y, ← Complex.exp_neg, ← Complex.exp_add,
      phase_sub, Complex.ofReal_sub, sub_mul, sub_eq_add_neg]
  simp_rw [hphase] at h
  have hRe := congrArg Complex.re h
  change _ = (∑ j : TorusSite N, Real.cos (phase (torusMomentum j) (x - y)) * a j) / (N : ℝ) ^ 4
  have hEq : (((N : ℂ) ^ 4)⁻¹) = ((((N : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hEq] at hRe
  have hh (q : Fin 4 → ℝ) :
      (Complex.exp ((phase q (x - y) : ℂ) * Complex.I)).re = Real.cos (phase q (x - y)) :=
    Complex.exp_ofReal_mul_I_re _
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, hh] at hRe
  rw [div_eq_inv_mul, hRe]
  simp_rw [mul_comm (a _)]

/-- At fixed level the reference covariance entries converge, on any
sequence of expanding even tori with vanishing constant-mode weight. -/
public theorem criticalFlow_covarianceEntries_limit {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    (ha : GaussianReference.alias.Stmt)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hEven : ∀ n, Even (N n))
    {ν t : ℕ → ℝ} {ν₀ : ℝ} (hν : ∀ n, ν n ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : ∀ n, t n ∈ Set.Ioc (0 : ℝ) 1)
    (hνlim : Tendsto ν atTop (𝓝 ν₀)) (htlim : Tendsto t atTop (𝓝 0))
    (hZero : Tendsto (fun n => ((N n : ℝ) ^ 4 * t n)⁻¹) atTop (𝓝 0)) (x y : Site) :
    ∃ l : ℝ, Tendsto (fun n => refCov b m (N n) (ν n) (t n)
      (fun k => (x k : ZMod (N n))) (fun k => (y k : ZMod (N n)))) atTop (𝓝 l) := by
  have hcont : Continuous (phase · (x - y)) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  obtain ⟨l, hl⟩ := criticalFlow_covarianceGrid_limit hb ho m hN hν ht hνlim htlim hZero
    (Real.continuous_cos.comp hcont) (fun _ => Real.abs_cos_le_one _)
  exact ⟨l, hl.congr fun n => (refCov_cosine ha hb ho (hEven n) (hν n) (ht n).1 x y).symm⟩

/-- The scheduled mass times the squared side is independent of depth. -/
public theorem criticalFlow_tuned_mass_identity {b Q M m : ℕ} [NeZero b] (hm : m ≤ M) (θ : ℝ) :
    (levelSide Q b M m : ℝ) ^ 2 * schedAt b M θ m = θ * (Q : ℝ) ^ 2 := by
  have hν : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have hz : (m : ℤ) - M = -(↑(M - m) : ℤ) := by omega
  rw [schedAt, levelSide, Nat.cast_mul, Nat.cast_pow, hz, mul_neg,
    zpow_neg, show (2 * (↑(M - m) : ℤ)) = ↑(2 * (M - m) : ℕ) by norm_num,
    zpow_natCast, Nat.mul_comm, pow_mul]
  field_simp [pow_ne_zero _ hν]

/-- At fixed level the squared side times the mass is constant, so the
massive zero mode contributes a vanishing amount as depth increases. -/
public theorem criticalFlow_tuned_zeroMode {b Q : ℕ} [NeZero b] [NeZero Q]
    (hb : 1 < b) (m : ℕ) {θ : ℝ} (_hθ : 0 < θ) :
    Tendsto (fun M => ((levelSide Q b M m : ℝ) ^ 4 * schedAt b M θ m)⁻¹) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hpow : Tendsto (fun M : ℕ => (b : ℝ) ^ (M - m)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb').comp (tendsto_sub_atTop_nat m)
  have hside : Tendsto (fun M : ℕ => (levelSide Q b M m : ℝ)) atTop atTop := by
    simpa only [levelSide, Nat.cast_mul, Nat.cast_pow] using
      hpow.const_mul_atTop (Nat.cast_pos.mpr (NeZero.pos Q))
  have hi := tendsto_inv_atTop_zero.comp hside
  have hz := (hi.pow 2).const_mul ((θ * (Q : ℝ) ^ 2)⁻¹)
  have hz' : Tendsto (fun M => (θ * (Q : ℝ) ^ 2)⁻¹ * (levelSide Q b M m : ℝ)⁻¹ ^ 2)
      atTop (𝓝 0) := by simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero] using hz
  refine hz'.congr' ?_
  filter_upwards [eventually_ge_atTop m] with M hm
  rw [show (levelSide Q b M m : ℝ) ^ 4 = (levelSide Q b M m : ℝ) ^ 2 *
    (levelSide Q b M m : ℝ) ^ 2 by ring, mul_assoc, criticalFlow_tuned_mass_identity hm θ]
  simp only [mul_inv, inv_pow]
  ring

end Phi44.Proofs
