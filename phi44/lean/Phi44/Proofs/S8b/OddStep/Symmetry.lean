module

public import Phi44.Defs.S8b.Waves
import Mathlib.MeasureTheory.Constructions.Pi

/-! The sign and translation symmetries of the one-step conditional kernel (paper line 2537). -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex Finset
open scoped Matrix

section

variable {b N : ℕ} [NeZero b] [NeZero N]

omit [NeZero b] in
private theorem oddStep_scale_add (u v : TorusSite N) :
    scaleSite b (u + v) = scaleSite b u + scaleSite b v := by
  funext k
  have hh : ((u k + v k).val : ZMod N) = (((u k).val + (v k).val : ℕ) : ZMod N) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ((u k + v k).val : ℤ) (((u k).val + (v k).val : ℕ) : ℤ) N).mp
    (by simpa only [Int.cast_natCast] using hh)
  have he : (((u k).val + (v k).val : ℕ) : ℤ) = ((u k + v k).val : ℤ) + (N : ℤ) * l := by
    linarith only [hl]
  have hc := congrArg (fun z : ℤ => ((z * (b : ℤ) : ℤ) : ZMod (b * N))) he
  simp only [add_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hc
  have hz : (N : ZMod (b * N)) * (l : ZMod (b * N)) * (b : ZMod (b * N)) = 0 := by
    rw [show (N : ZMod (b * N)) * (l : ZMod (b * N)) * (b : ZMod (b * N)) =
      (((b * N : ℕ) : ZMod (b * N))) * (l : ZMod (b * N)) by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  rw [hz, add_zero] at hc
  simp only [scaleSite, Pi.add_apply, Nat.cast_mul]
  simpa only [Nat.cast_add, add_mul, Pi.add_apply] using hc.symm

omit [NeZero b] in
/-- A coarse translation moves the block by the corresponding fine translation. -/
private theorem oddStep_block_translate (a y : TorusSite N) (x : TorusSite (b * N)) :
    blockAvg b N (y + a) (x + scaleSite b a) = blockAvg b N y x := by
  have hd : torusDistInf (x + scaleSite b a) (scaleSite b (y + a)) =
      torusDistInf x (scaleSite b y) := by
    simp only [torusDistInf, oddStep_scale_add, Pi.add_apply, cdist, add_sub_add_right_eq_sub]
  simp only [blockAvg, Matrix.of_apply, inBlock, hd]


end

private theorem oddStep_fold_scaleSite_val {s N : ℕ} [NeZero s] [NeZero N] (y : TorusSite N) (k : Fin 4) :
    (scaleSite s y k).val = (y k).val * s := by
  rw [scaleSite, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [Nat.mul_comm s N]
  exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (y k)) (NeZero.pos s)

private theorem oddStep_fold_scale_character {b N : ℕ} [NeZero b] [NeZero N]
    (p : TorusSite (b * N)) (a : TorusSite N) :
    Complex.exp (-(wavePhase p (scaleSite b a) * Complex.I)) =
      Complex.exp (-(wavePhase (foldMomentum p : TorusSite N) a * Complex.I)) := by
  let j : TorusSite N := foldMomentum p
  let n : ℕ := ∑ d, ((p d).val / N) * (a d).val
  have hval (d : Fin 4) : (p d).val = (j d).val + N * ((p d).val / N) := by
    simpa only [j, foldMomentum, ZMod.cast_eq_val, ZMod.val_natCast] using
      (Nat.mod_add_div (p d).val N).symm
  have he : wavePhase p (scaleSite b a) = wavePhase j a + 2 * Real.pi * n := by
    simp only [wavePhase, oddStep_fold_scaleSite_val, n]
    push_cast
    have h : (∑ d : Fin 4, ((p d).val : ℝ) * ((a d).val * b)) =
        (b : ℝ) * (∑ d : Fin 4, ((j d).val : ℝ) * (a d).val) +
          (b : ℝ) * N * (∑ d : Fin 4, (((p d).val / N : ℕ) : ℝ) * (a d).val) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      nth_rw 1 [hval d]
      push_cast
      ring
    rw [h]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne b), Nat.cast_ne_zero.mpr (NeZero.ne N)]
  change Complex.exp (-(wavePhase p (scaleSite b a) * Complex.I)) =
    Complex.exp (-(wavePhase j a * Complex.I))
  rw [he, ofReal_add, add_mul, neg_add, exp_add]
  have hphase : (((2 * Real.pi * n : ℝ) : ℂ) * I) = (n : ℂ) * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [hphase, Complex.exp_neg, Complex.exp_neg, exp_nat_mul, exp_two_pi_mul_I, one_pow, inv_one, mul_one]

private theorem oddStep_gibbs_transport_integral {X : Type*} [Fintype X]
    (e : (X → ℝ) ≃ᵐ (X → ℝ)) (he : MeasurePreserving e volume volume)
    (H W : (X → ℝ) → ℝ) (hw : ∀ φ, W (e φ) = H φ) (F : (X → ℝ) → ℂ) :
    (∫ φ, F φ ∂gibbsLaw W) = ∫ φ, F (e φ) ∂gibbsLaw H := by
  have hZ : (∫ φ, Real.exp (-W φ)) = ∫ φ, Real.exp (-H φ) := by
    simpa only [hw] using (he.integral_comp' (fun φ => Real.exp (-W φ))).symm
  simp only [gibbsLaw, integral_tilted, hZ]
  simpa only [hw] using (he.integral_comp' (fun φ =>
    (Real.exp (-W φ) / ∫ ψ, Real.exp (-H ψ)) • F φ)).symm

private theorem oddStep_block_shift_mulVec {b N : ℕ} [NeZero b] [NeZero N]
    (a : TorusSite N) (φ : TorusField (b * N)) :
    blockAvg b N *ᵥ (fun x => φ (x + scaleSite b a)) =
      fun y => (blockAvg b N *ᵥ φ) (y + a) := by
  funext y
  change (∑ x, blockAvg b N y x * φ (x + scaleSite b a)) =
    ∑ x, blockAvg b N (y + a) x * φ x
  exact Fintype.sum_equiv (Equiv.addRight (scaleSite b a)) _ _
    (fun x => by rw [Equiv.coe_addRight, oddStep_block_translate])

/-- The conditional mean of an odd observable has the folded translation character. -/
public theorem oddStep_symmetries {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hH : IsRegularEnergy H) (p : TorusSite (b * N))
    {F : TorusField (b * N) → ℂ} (hodd : ∀ φ, F (-φ) = -F φ)
    (htr : ∀ (a : TorusSite (b * N)) φ, F (fun x => φ (x + a)) =
      Complex.exp (-(wavePhase p a * Complex.I)) * F φ) :
    let G := condExpStep b H F
    (∀ y, G (-y) = -G y) ∧
      ∀ a y, G (fun x => y (x + a)) =
        Complex.exp (-(wavePhase (foldMomentum p : TorusSite N) a * Complex.I)) * G y := by
  intro G
  constructor
  · intro y
    let e : TorusField (b * N) ≃ᵐ TorusField (b * N) := MeasurableEquiv.neg _
    have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg _
    have hpot (φ : TorusField (b * N)) :
        conditionalPotential b H (-y) (e φ) = conditionalPotential b H y φ := by
      change conditionalPotential b H (-y) (-φ) = conditionalPotential b H y φ
      simp only [conditionalPotential, hH.2.1, Matrix.mulVec_neg, Pi.neg_apply, neg_sub_neg,
        ← neg_sub (y _) _, Even.neg_pow (by decide : Even 2)]
    change (∫ φ, F φ ∂gibbsLaw (conditionalPotential b H (-y))) =
      -(∫ φ, F φ ∂gibbsLaw (conditionalPotential b H y))
    rw [oddStep_gibbs_transport_integral e he _ _ hpot]
    simp only [e, MeasurableEquiv.neg_apply, hodd, integral_neg]
  · intro a y
    let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite (b * N) => ℝ)
      (Equiv.addRight (scaleSite b a)).symm
    have he : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
    have he' (φ : TorusField (b * N)) : e φ = fun x => φ (x + scaleSite b a) := by
      funext x
      simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
      rfl
    have hpot (φ : TorusField (b * N)) :
        conditionalPotential b H (fun x => y (x + a)) (e φ) = conditionalPotential b H y φ := by
      rw [he']
      unfold conditionalPotential
      rw [hH.2.2.1.1, oddStep_block_shift_mulVec]
      congr 2
      exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
    change (∫ φ, F φ ∂gibbsLaw (conditionalPotential b H (fun x => y (x + a)))) = _
    rw [oddStep_gibbs_transport_integral e he _ _ hpot]
    simp only [he', htr, oddStep_fold_scale_character, integral_const_mul, G, condExpStep,
      conditionalLaw]

end Phi44.Proofs
