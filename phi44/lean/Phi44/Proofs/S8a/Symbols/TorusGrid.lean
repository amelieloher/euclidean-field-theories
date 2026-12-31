module

public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Proofs.S8a.Symbols.Quadrature
public import Phi44.Proofs.S8a.Symbols.MassComparison
import Phi44.Proofs.S7.RefZ4Kernels.Torus
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows

/-!
# Sampling the real covariance on the centered torus grid

The torus samples in paper line 1731 may be translated by full periods.
For an even side the resulting samples are the corners of the cells
of the momentum box.
-/

open Complex MeasureTheory

namespace Phi44.Proofs.Symbols

private theorem waveCos_translate (x : Site) (q : Fin 4 → ℝ) (v : Site) :
    waveCos x (fun j => q j + 2 * Real.pi * (v j : ℝ)) = waveCos x q := by
  have he : (∑ j, (q j + 2 * Real.pi * (v j : ℝ)) * (x j : ℝ)) =
      (∑ j, q j * (x j : ℝ)) + ((∑ j, v j * x j : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact congrArg Real.cos he |>.trans (Real.cos_add_int_mul_two_pi _ _)

/-- The torus distance bounds the sum of magnitudes of the shortest lift. -/
public theorem torus_lift_bound {N : ℕ} [NeZero N] (x : TorusSite N) :
    ∑ j, |(torusLift x j : ℝ)| ≤ 2 * torusDist 0 x := by
  have h := torusDist1_le_two_dist 0 x
  have hs : torusDist1 0 x = torusDist1 x 0 := torusDist1_symm _ _
  rw [hs, torusDist1_eq_l1_minLift] at h
  simpa only [l1Site, torusLift, Pi.zero_apply, sub_zero, ← Int.cast_abs, Int.abs_eq_natAbs] using h

private theorem noncentered_entry {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x : TorusSite N) :
    refCov b m N ν t 0 x = ((N : ℝ) ^ 4)⁻¹ *
      ∑ j : TorusSite N, refSymbol b m ν t (torusMomentum j) * waveCos (torusLift x) (torusMomentum j) := by
  have hl : torusLift (0 : TorusSite N) = 0 := by
    funext j
    simp [torusLift]
  have hp (q : Fin 4 → ℝ) : (RefZ4Fourier.phase q (-torusLift x)).re = waveCos (torusLift x) q := by
    rw [RefZ4Fourier.phase, exp_ofReal_mul_I_re]
    simp only [momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg,
      Finset.sum_neg_distrib, Real.cos_neg, waveCos]
  have h := congrArg Complex.re (RefZ4Fourier.covEntry ha hb ho hN m hν ht 0 x)
  rw [hl, zero_sub] at h
  have he : ((N : ℂ) ^ 4)⁻¹ = ((((N : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [he] at h
  simpa only [ofReal_re, re_ofReal_mul, re_sum, hp] using h

private def halfShift (N : ℕ) [NeZero N] : (Fin 4 → Fin N) ≃ TorusSite N :=
  (Equiv.piCongrRight fun _ : Fin 4 => (ZMod.finEquiv N).toEquiv).trans
    (Equiv.addRight (fun _ : Fin 4 => ((N / 2 : ℕ) : ZMod N)))

private theorem centered_grid_shift {N : ℕ} [NeZero N] (hN : Even N)
    (j : Fin 4 → Fin N) :
    ∃ v : Site, torusMomentum (halfShift N j) = fun k => centeredCorner j k + 2 * Real.pi * (v k : ℝ) := by
  let v : Site := fun k => if (j k).val + N / 2 < N then 1 else 0
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have heven : N / 2 + N / 2 = N := by obtain ⟨l, hl⟩ := hN; omega
  have hhalf : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    have hh : ((N / 2 : ℕ) : ℝ) + ((N / 2 : ℕ) : ℝ) = N := by exact_mod_cast heven
    linarith only [hh]
  refine ⟨v, funext fun k => ?_⟩
  have hval : ((ZMod.finEquiv N) (j k)).val = (j k).val := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  have hh : ((halfShift N j) k).val = ((j k).val + N / 2) % N := by
    change ((ZMod.finEquiv N (j k)) + ((N / 2 : ℕ) : ZMod N)).val = _
    rw [ZMod.val_add, hval, ZMod.val_natCast_of_lt (by omega)]
  simp only [torusMomentum, centeredCorner, cellCorner, hh, v]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, hhalf, Int.cast_one]
    field_simp
    ring
  · have hm : ((j k).val + N / 2) % N = (j k).val + N / 2 - N := by
      have hk := (j k).isLt
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, Nat.cast_sub (by omega), Nat.cast_add, hhalf, Int.cast_zero]
    field_simp
    ring

/-- In the covariance entry formula the samples lie in the principal momentum box. -/
public theorem centered_entry {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x : TorusSite N) :
    refCov b m N ν t 0 x = ((N : ℝ) ^ 4)⁻¹ *
      ∑ j : Fin 4 → Fin N, refSymbol b m ν t (centeredCorner j) * waveCos (torusLift x) (centeredCorner j) := by
  rw [noncentered_entry ha hb ho hN m hν ht]
  congr 1
  refine ((halfShift N).sum_comp (fun j => refSymbol b m ν t (torusMomentum j) *
    waveCos (torusLift x) (torusMomentum j))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨v, hv⟩ := centered_grid_shift hN j
  rw [hv, referenceChain_refSymbolTranslate b ho m ν t, waveCos_translate]

end Phi44.Proofs.Symbols
