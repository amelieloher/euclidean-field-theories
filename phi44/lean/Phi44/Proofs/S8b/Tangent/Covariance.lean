module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.S7.RefZ4Kernels.Torus
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit
import Phi44.Proofs.S7.Levels.AliasIndex
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith

/-! Uniform covariance and mass-derivative bounds at the terminal mass
in paper line 2377. Their constants can depend on its positive lower bound. -/

open Filter Topology
open scoped Matrix ContDiff

namespace Phi44.Proofs

private theorem tangent_centered_symbol_eq {b N : ℕ} [NeZero b] [NeZero N] (ho : Odd b)
    (m : ℕ) (u t : ℝ) (j : TorusSite N) :
    refSymbol b m u t (torusMomentum j) = refSymbol b m u t (levelsCenteredMomentum j) := by
  let v : Site := fun i => if (j i).val ≤ N / 2 then 0 else 1
  have he : torusMomentum j = fun i => levelsCenteredMomentum j i + 2 * Real.pi * (v i : ℝ) := by
    funext i
    have h : ((j i).val : ℤ) = (j i).valMinAbs + (N : ℤ) * v i := by
      rw [ZMod.valMinAbs_def_pos]
      dsimp only [v]
      split <;> simp
    have hr : ((j i).val : ℝ) = ((j i).valMinAbs : ℝ) + (N : ℝ) * (v i : ℝ) := by
      exact_mod_cast h
    simp only [torusMomentum, levelsCenteredMomentum, hr]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
  rw [he, referenceChain_refSymbolTranslate b ho]

private theorem tangent_centered_momentum_mem {N : ℕ} [NeZero N] (j : TorusSite N) :
    levelsCenteredMomentum j ∈ momentumBox := by
  intro i _
  exact abs_le.mp (levels_centeredMomentum_bound j i)

private noncomputable def tangent_coefficient {N : ℕ} (j x y : TorusSite N) : ℝ :=
  (RefZ4Fourier.phase (torusMomentum j) (torusLift x - torusLift y)).re

private theorem tangent_coefficient_abs_le {N : ℕ} (j x y : TorusSite N) :
    |tangent_coefficient j x y| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [RefZ4Fourier.phase, Complex.norm_exp_ofReal_mul_I]

private theorem tangent_cov_fourier (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {u t : ℝ}
    (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x y : TorusSite N) :
    refCov b m N u t x y = (((N : ℝ) ^ 4)⁻¹) *
      ∑ j : TorusSite N, refSymbol b m u t (levelsCenteredMomentum j) * tangent_coefficient j x y := by
  have h := congrArg Complex.re (RefZ4Fourier.covEntry ha hb ho hN m hu ht x y)
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.ofReal_re, tangent_coefficient, Complex.re_sum,
    tangent_centered_symbol_eq ho] at h ⊢
  exact h

/-- The diagonal covariance and entrywise mass derivatives are uniformly
bounded on the terminal mass interval. -/
public theorem tangent_covariance_bounds (hS : ReferenceSymbols.Stmt)
    : ∃ C > 0, ∀ {b N : ℕ} [NeZero b] [NeZero N] (_ : 3 ≤ b) (_ : Odd b) (_ : Even N)
      (m : ℕ) {ν t a : ℝ} (_ : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
      (_ : 0 < a) (_ : a ≤ t) (_ : t < 1),
      (∀ x, refCov b m N ν t x x ≤ C / a) ∧
        ∀ x y, |deriv (fun u => refCov b m N ν u x y) t| ≤ C / a ^ 2 := by
  obtain ⟨_, _, C, hC, hS⟩ := hS
  refine ⟨C, hC, ?_⟩
  intro b N _ _ hb ho hN m ν t a hν ha hat ht
  have hs := (hS b hb ho m ν hν).1
  have ht₀ := ha.trans_le hat
  let A := ((N : ℝ) ^ 4)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsum (d : ℝ) : A * (∑ _ : TorusSite N, d) = d := by
    have hN₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [Finset.sum_const, Finset.card_univ, TorusSite, Fintype.card_pi_const,
      ZMod.card, Nat.cast_pow, nsmul_eq_mul, A, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hN₀), one_mul]
  have hF (x y : TorusSite N) :
      (fun u => refCov b m N ν u x y) =ᶠ[𝓝 t]
        (fun u => A * ∑ j : TorusSite N,
          refSymbol b m ν u (levelsCenteredMomentum j) * tangent_coefficient j x y) := by
    filter_upwards [Ioi_mem_nhds ht₀] with u hu
    exact tangent_cov_fourier gaussianReferenceAlias hb ho hN m hν hu x y
  have hP (q : Fin 4 → ℝ) (hq : q ∈ momentumBox) :
      refSymbol b m ν t q ≤ C / a ∧
      HasDerivAt (fun u => refSymbol b m ν u q)
        (deriv (fun u => refSymbol b m ν u q) t) t ∧
      |deriv (fun u => refSymbol b m ν u q) t| ≤ C / a ^ 2 := by
    obtain ⟨hd, hv, hmass, _⟩ := hs t ⟨ht₀.le, ht.le⟩ q hq (Or.inl ht₀)
    have hden : a ≤ (∑ i, q i ^ 2) + t := le_trans hat
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine ⟨hv.trans (div_le_div_of_nonneg_left hC.le ha hden), ?_, ?_⟩
    · exact ((hd.comp t (show ContDiffAt ℝ ∞ (fun u : ℝ => (ν, u)) t by fun_prop)).differentiableAt
        (by simp)).hasDerivAt
    · have h₁ := (hmass 1 (by simp)).1
      refine (le_add_of_nonneg_right (abs_nonneg _)).trans (h₁.trans ?_)
      exact div_le_div_of_nonneg_left hC.le (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le hden 2)
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have he := (hF x x).self_of_nhds
    dsimp only at he
    rw [he]
    have hc (j : TorusSite N) : tangent_coefficient j x x = 1 := by
      simp [tangent_coefficient, RefZ4Fourier.phase, momentumDot]
    simp only [hc, mul_one]
    exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => (hP _ (tangent_centered_momentum_mem j)).1) hA).trans_eq (hsum _)
  · rw [(hF x y).deriv_eq]
    have hd := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      ((hP _ (tangent_centered_momentum_mem j)).2.1).mul_const (tangent_coefficient j x y)).const_mul A
    rw [hd.deriv, abs_mul, abs_of_nonneg hA]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) hA).trans_eq (hsum _)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (tangent_coefficient_abs_le j x y)).trans
      (hP _ (tangent_centered_momentum_mem j)).2.2

end Phi44.Proofs
