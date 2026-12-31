module

public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Statements.S7.BlockAveragePlaneWave

/-!
# Block averages of plane waves

The forward formula in Proposition 7.1, Step 1 (paper lines 641–643), follows by
Fourier duality from the adjoint formula on the same line.
-/

open scoped BigOperators

namespace Phi44.Proofs

private def aliasSite {s N : ℕ} (j : TorusSite N) (k : Fin 4 → Fin s) :
    TorusSite (s * N) :=
  fun c => ((j c).val + N * (k c : ℕ) : ℕ)

private theorem aliasSite_val {s N : ℕ} [NeZero N] (j : TorusSite N)
    (k : Fin 4 → Fin s) (c : Fin 4) :
    (aliasSite j k c).val = (j c).val + N * (k c : ℕ) := by
  apply ZMod.val_natCast_of_lt
  have hj := (j c).val_lt
  have hk := Nat.mul_le_mul_right N (Nat.succ_le_of_lt (k c).isLt)
  rw [Nat.succ_mul, Nat.mul_comm (k c).val N] at hk
  omega

private theorem aliasSite_eq_iff {s N : ℕ} [NeZero N] {j j' : TorusSite N}
    {k k' : Fin 4 → Fin s} :
    aliasSite j k = aliasSite j' k' ↔ j = j' ∧ k = k' := by
  constructor
  · intro h
    have coord (c : Fin 4) : (j c, (k c : ℕ)) = (j' c, (k' c : ℕ)) := by
      apply (Nat.residueClassesEquiv N).symm.injective
      change (j c).val + N * (k c : ℕ) = (j' c).val + N * (k' c : ℕ)
      simpa only [aliasSite_val] using
        congrArg (fun a : TorusSite (s * N) => (a c).val) h
    exact ⟨funext (fun c => congrArg Prod.fst (coord c)),
      funext (fun c => Fin.ext (congrArg Prod.snd (coord c)))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private noncomputable def wave {N : ℕ} (j x : TorusSite N) : ℂ :=
  Complex.exp (wavePhase j x * Complex.I)

private noncomputable def dualWave {N : ℕ} (j x : TorusSite N) : ℂ :=
  Complex.exp (-(wavePhase j x * Complex.I))

private theorem adjoint_dualWave (h : BlockAverage.adjointPlaneWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N)
    (x : TorusSite (s * N)) :
    ∑ y, (blockAvg s N y x : ℂ) * dualWave j y =
      (((s : ℝ) ^ 3)⁻¹ : ℂ) * ∑ k : Fin 4 → Fin s,
        (aliasF s (torusMomentum j) k : ℂ) * dualWave (aliasSite j k) x := by
  have hadj := h s N hs j x
  simpa only [dualWave, wavePhase, aliasSite_val, map_sum, map_mul, map_inv₀, map_pow,
    Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg, Nat.cast_mul] using
    congrArg (starRingEnd ℂ) hadj

private theorem fourier_blockAvg_wave (h1 : TorusFourier.Stmt)
    (h2 : BlockAverage.adjointPlaneWave.Stmt) {s N : ℕ} [NeZero s] [NeZero N]
    (hs : Odd s) (j j' : TorusSite N) (k : Fin 4 → Fin s) :
    torusFourier (fun y => ∑ x, (blockAvg s N y x : ℂ) * wave (aliasSite j k) x) j' =
      if j = j' then (N : ℂ) ^ 4 * ((s : ℝ) * aliasF s (torusMomentum j) k : ℂ) else 0 := by
  classical
  calc
    _ = ∑ x, wave (aliasSite j k) x * ∑ y, (blockAvg s N y x : ℂ) * dualWave j' y := by
      unfold torusFourier
      simp only [Finset.sum_mul, Finset.mul_sum, dualWave]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = (((s : ℝ) ^ 3)⁻¹ : ℂ) * ∑ l : Fin 4 → Fin s,
          (aliasF s (torusMomentum j') l : ℂ) *
            ∑ x, wave (aliasSite j k) x * dualWave (aliasSite j' l) x := by
      simp_rw [adjoint_dualWave h2 hs, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      have hort (l : Fin 4 → Fin s) :
          ∑ x, wave (aliasSite j k) x * dualWave (aliasSite j' l) x =
            if j = j' ∧ k = l then ((s * N : ℕ) : ℂ) ^ 4 else 0 := by
        simpa only [wave, dualWave, aliasSite_eq_iff] using
          (h1 (s * N)).1 (aliasSite j k) (aliasSite j' l)
      simp_rw [hort]
      by_cases hj : j = j'
      · subst j'
        simp only [true_and, ite_true]
        rw [Finset.sum_eq_single k]
        · simp only [ite_true, Complex.ofReal_natCast, Nat.cast_mul]
          have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
          field_simp
        · intro l _ hl
          simp only [ite_eq_right (Ne.symm hl), mul_zero]
        · simp
      · simp only [hj, false_and, ite_false, mul_zero, Finset.sum_const_zero]

public theorem gaussianReferencePlaneWave_of (h1 : TorusFourier.Stmt)
    (h2 : BlockAverage.adjointPlaneWave.Stmt) : GaussianReference.planeWave.Stmt := by
  classical
  intro s _ hs N _ j k y
  let f : TorusSite N → ℂ :=
    fun z => ∑ x, (blockAvg s N z x : ℂ) * wave (aliasSite j k) x
  have hf : f y = ((N : ℂ) ^ 4)⁻¹ *
      ∑ j', torusFourier f j' * wave j' y := (h1 N).2.1 f y
  simp_rw [f, fourier_blockAvg_wave h1 h2 hs j] at hf
  rw [Finset.sum_eq_single j] at hf
  · simp only [ite_true] at hf
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN0), one_mul] at hf
    simpa only [wave, wavePhase, aliasSite_val, Nat.cast_mul] using hf
  · intro j' _ hj'
    simp only [ite_eq_right (Ne.symm hj'), zero_mul]
  · simp

end Phi44.Proofs
