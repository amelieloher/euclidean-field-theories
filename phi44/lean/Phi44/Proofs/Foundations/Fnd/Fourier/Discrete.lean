module

public import Phi44.Statements.Foundations.Fnd.Fourier
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Character orthogonality, Fourier inversion and diagonal matrix formulas on the finite torus. -/

namespace Phi44.Proofs

open Finset Complex
open scoped Matrix ComplexConjugate

section Characters

variable {N : ℕ} [NeZero N]

/-- The character sum on the finite four-dimensional torus. -/
public theorem fourierSumCharacter (a : TorusSite N) :
    ∑ j : TorusSite N, ∏ c, ZMod.stdAddChar (a c * j c) =
      if a = 0 then (N : ℂ) ^ 4 else 0 := by
  classical
  have h (t : ZMod N) : ∑ j : ZMod N, ZMod.stdAddChar (t * j) =
      if t = 0 then (N : ℂ) else 0 := by
    split_ifs with ht
    · simp [ht, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)
  change (∑ j : Fin 4 → ZMod N, ∏ c, ZMod.stdAddChar (a c * j c)) = _
  rw [← Fintype.piFinset_univ,
    sum_prod_piFinset univ (fun (c : Fin 4) (j : ZMod N) => ZMod.stdAddChar (a c * j))]
  simp_rw [h]
  split_ifs with ha
  · simp [ha]
  · obtain ⟨c, hc⟩ := Function.ne_iff.mp ha
    exact prod_eq_zero (mem_univ c) (ite_eq_right hc)

private noncomputable def wave (j x : TorusSite N) : ℂ :=
  exp (wavePhase j x * I)

omit [NeZero N] in
private theorem wave_symm (j x : TorusSite N) : wave j x = wave x j := by
  simp only [wave, wavePhase, mul_comm (j _).val (x _).val]

omit [NeZero N] in
private theorem conj_wave (j x : TorusSite N) :
    conj (wave j x) = exp (-(wavePhase j x * I)) := by
  rw [wave, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]

private theorem wave_prod (j x : TorusSite N) :
    wave j x = ∏ c, ZMod.stdAddChar (j c * x c) := by
  simp only [wave, wavePhase]
  have hc (c : Fin 4) : ZMod.stdAddChar (j c * x c) =
      exp (((2 * Real.pi * (((j c).val * (x c).val : ℕ) : ℝ) / N : ℝ) : ℂ) * I) := by
    have hcast : (((↑((j c).val * (x c).val) : ℤ) : ZMod N)) = j c * x c := by simp
    rw [← hcast, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  simp_rw [hc, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [sum_div, sum_mul, mul_sum]

private theorem wave_mul_conj (a b x : TorusSite N) :
    wave a x * conj (wave b x) = ∏ c, ZMod.stdAddChar ((a c - b c) * x c) := by
  have hn (t : ZMod N) : conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
    rw [← ZMod.intCast_zmod_cast t, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
      ← Complex.exp_conj]
    push_cast
    simp only [map_div₀, map_mul, conj_ofNat, conj_ofReal, conj_I, map_intCast, map_natCast]
    congr 1
    ring
  simp_rw [wave_prod, map_prod, hn, ← prod_mul_distrib, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]

private theorem wave_orthogonal (a b : TorusSite N) :
    ∑ x, wave a x * conj (wave b x) = if a = b then (N : ℂ) ^ 4 else 0 := by
  classical
  simp_rw [wave_mul_conj]
  simpa only [Pi.sub_apply, sub_eq_zero] using fourierSumCharacter (a - b)

private theorem fourier_as_sum (f : TorusSite N → ℂ) (j : TorusSite N) :
    torusFourier f j = ∑ x, f x * conj (wave j x) := by
  simp only [torusFourier, conj_wave]

private theorem invert_wave (f : TorusSite N → ℂ) (x : TorusSite N) :
    f x = ((N : ℂ) ^ 4)⁻¹ * ∑ j, torusFourier f j * wave j x := by
  classical
  have hN : (N : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
  have horth (y : TorusSite N) :
      ∑ j, wave j x * conj (wave j y) = if x = y then (N : ℂ) ^ 4 else 0 := by
    calc
      _ = ∑ j, wave x j * conj (wave y j) := by
        apply sum_congr rfl
        intro j _
        rw [wave_symm j x, wave_symm j y]
      _ = _ := wave_orthogonal x y
  have he (j y : TorusSite N) :
      f y * conj (wave j y) * wave j x = f y * (wave j x * conj (wave j y)) := by ring
  simp_rw [fourier_as_sum, sum_mul, he]
  rw [sum_comm]
  simp only [← mul_sum, horth, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

private theorem wave_pair (f g : TorusSite N → ℂ) :
    ∑ x, conj (f x) * g x =
      ((N : ℂ) ^ 4)⁻¹ * ∑ j, conj (torusFourier f j) * Phi44.torusFourier g j := by
  calc
    _ = ∑ x, conj (f x) * (((N : ℂ) ^ 4)⁻¹ * ∑ j, Phi44.torusFourier g j * wave j x) :=
      sum_congr rfl fun x _ => congrArg (conj (f x) * ·) (invert_wave g x)
    _ = _ := by
      have he (x j : TorusSite N) :
          conj (f x) * (Phi44.torusFourier g j * wave j x) =
            (conj (f x) * wave j x) * Phi44.torusFourier g j := by ring
      have hf (x : TorusSite N) :
          conj (f x) * (((N : ℂ) ^ 4)⁻¹ * ∑ j, Phi44.torusFourier g j * wave j x) =
            ((N : ℂ) ^ 4)⁻¹ * ∑ j, conj (f x) * (Phi44.torusFourier g j * wave j x) := by
        rw [mul_left_comm, mul_sum]
      simp_rw [hf, he, ← mul_sum]
      rw [sum_comm]
      simp_rw [← sum_mul, fourier_as_sum f, map_sum, map_mul, starRingEnd_apply, star_star]

private theorem wave_parseval (f : TorusSite N → ℂ) :
    ∑ x, ‖f x‖ ^ 2 = ((N : ℝ) ^ 4)⁻¹ * ∑ j, ‖torusFourier f j‖ ^ 2 := by
  have h := wave_pair f f
  simp only [mul_comm (conj _), Complex.mul_conj'] at h
  have hc : ((↑(∑ x, ‖f x‖ ^ 2) : ℂ)) =
      (↑(((N : ℝ) ^ 4)⁻¹ * ∑ j, ‖torusFourier f j‖ ^ 2) : ℂ) := by
    push_cast
    exact h
  exact Complex.ofReal_injective hc

end Characters

/-- Finite Fourier analysis with the paper's counting measure (lines 642–678 and 767). -/
public theorem torusFourier : TorusFourier.Stmt := by
  intro N hN
  classical
  refine ⟨?_, invert_wave, wave_parseval, ?_⟩
  · simpa only [wave, ← conj_wave] using (wave_orthogonal (N := N))
  intro A eig he
  change (∀ x y, (A x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ *
    ∑ j, eig j * wave j x * exp (-(wavePhase j y * I))) ∧ _
  have he' (j x : TorusSite N) : ∑ y, (A x y : ℂ) * wave j y = eig j * wave j x := he j x
  have hentry (x y : TorusSite N) : (A x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ *
      ∑ j, eig j * wave j x * conj (wave j y) := by
    have h := congrArg (starRingEnd ℂ) (invert_wave (fun y => (A x y : ℂ)) y)
    simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum, conj_ofReal] at h
    rw [h]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [fourier_as_sum, map_sum]
    simp only [map_mul, conj_ofReal, Complex.conj_conj]
    rw [he']
  refine ⟨fun x y => by simpa only [conj_wave] using hentry x y, ?_⟩
  intro f
  let g : TorusSite N → ℂ := fun x => (f x : ℂ)
  let Ag : TorusSite N → ℂ := fun x => ((A *ᵥ f) x : ℂ)
  have hApply (x : TorusSite N) : Ag x = ((N : ℂ) ^ 4)⁻¹ *
      ∑ j, eig j * Phi44.torusFourier g j * wave j x := by
    change (↑(∑ y, A x y * f y) : ℂ) = _
    push_cast
    change ∑ y, (A x y : ℂ) * g y = _
    calc
      _ = ∑ y, (A x y : ℂ) * (((N : ℂ) ^ 4)⁻¹ * ∑ j, Phi44.torusFourier g j * wave j y) :=
        sum_congr rfl fun y _ => congrArg ((A x y : ℂ) * ·) (invert_wave g y)
      _ = _ := by
        simp_rw [mul_left_comm (↑(A x _) : ℂ)]
        rw [← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        simp_rw [mul_left_comm (↑(A x _) : ℂ) (Phi44.torusFourier g j), ← mul_sum, he']
        ring
  change (↑(∑ x, f x * (A *ᵥ f) x) : ℂ) = _
  push_cast
  change ∑ x, g x * Ag x = _
  have hg (x : TorusSite N) : g x = conj (g x) := (conj_ofReal _).symm
  simp_rw [hApply, mul_left_comm (g _)]
  rw [← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have heq (x : TorusSite N) :
      g x * (eig j * Phi44.torusFourier g j * wave j x) =
        (g x * wave j x) * (eig j * Phi44.torusFourier g j) := by ring
  simp_rw [heq, ← sum_mul]
  have hsum : ∑ x, g x * wave j x = conj (Phi44.torusFourier g j) := by
    rw [fourier_as_sum, map_sum]
    apply sum_congr rfl
    intro x _
    rw [map_mul, Complex.conj_conj]
    exact congrArg (· * wave j x) (hg x)
  rw [hsum, mul_left_comm, mul_comm (conj (Phi44.torusFourier g j)), Complex.mul_conj']

end Phi44.Proofs
