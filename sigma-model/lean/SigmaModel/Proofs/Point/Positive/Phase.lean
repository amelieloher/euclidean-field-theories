module

public import SigmaModel.Proofs.Bg.Sphere.Moments.Signs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Phase moments for PointPositive (L7811, survey §3.5) -/

public section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace SigmaModel.PointPositive

noncomputable section

variable {n : ℕ}

/-- Complex coordinates in a chosen two-plane. -/
@[expose] def phase (a b : Fin n) (v : Amb n) : ℂ := (v a : ℂ) + Complex.I * (v b : ℂ)

private def phaseMap (a b : Fin n) (c s : ℝ) : Amb n →ₗ[ℝ] Amb n where
  toFun v := WithLp.toLp 2 fun i =>
    if i = a then c * v a - s * v b else if i = b then s * v a + c * v b else v i
  map_add' v w := by
    ext i
    change (if i = a then c * (v a + w a) - s * (v b + w b)
      else if i = b then s * (v a + w a) + c * (v b + w b) else v i + w i) = _
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp only [ha, hb, ite_true, ite_false, WithLp.ofLp_add, Pi.add_apply] <;>
        (try split_ifs) <;> ring
  map_smul' r v := by
    ext i
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp only [ha, hb, ite_true, ite_false, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply] <;> (try split_ifs) <;> ring

private theorem phaseMap_apply (a b : Fin n) (c s : ℝ) (v : Amb n) (i : Fin n) :
    phaseMap a b c s v i =
      if i = a then c * v a - s * v b else if i = b then s * v a + c * v b else v i := rfl

private theorem phaseMap_norm (a b : Fin n) (hab : a ≠ b) (c s : ℝ)
    (h : c ^ 2 + s ^ 2 = 1) (v : Amb n) : ‖phaseMap a b c s v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  let S := (univ.erase a).erase b
  have splitSum (f : Fin n → ℝ) :
      (∑ i, f i) = (∑ i ∈ S, f i) + f b + f a := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
      sum_erase_add _ _ (mem_univ a)]
  rw [splitSum, splitSum (fun i => v i ^ 2)]
  have he : (∑ i ∈ S, (phaseMap a b c s v i) ^ 2) = ∑ i ∈ S, v i ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [phaseMap_apply, ite_eq_right (ne_of_mem_erase (mem_of_mem_erase hi)),
      ite_eq_right (ne_of_mem_erase hi)]
  rw [he, phaseMap_apply, phaseMap_apply]
  simp only [hab.symm, ite_false, ite_true]
  nlinarith [congrArg (· * v a ^ 2) h, congrArg (· * v b ^ 2) h]

private def phaseIso (a b : Fin n) (hab : a ≠ b) (w : ℂ) (hw : ‖w‖ = 1) :
    Amb n ≃ₗᵢ[ℝ] Amb n :=
  (⟨phaseMap a b w.re w.im, phaseMap_norm a b hab w.re w.im (by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    nlinarith)⟩ : Amb n →ₗᵢ[ℝ] Amb n).toLinearIsometryEquiv rfl

private theorem phaseIso_apply (a b : Fin n) (hab : a ≠ b) (w : ℂ) (hw : ‖w‖ = 1)
    (v : Amb n) (i : Fin n) :
    phaseIso a b hab w hw v i =
      if i = a then w.re * v a - w.im * v b
      else if i = b then w.im * v a + w.re * v b else v i := rfl

private theorem phaseIso_phase (a b : Fin n) (hab : a ≠ b) (w : ℂ) (hw : ‖w‖ = 1)
    (v : Amb n) : phase a b (phaseIso a b hab w hw v) = w * phase a b v := by
  unfold phase
  rw [phaseIso_apply, phaseIso_apply]
  simp only [ite_true, hab.symm, ite_false]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  all_goals ring

/-- Coordinates adapted to the phase rotation, using a conjugate pair. -/
@[expose] def phaseCoordinate (a b i : Fin n) (v : Amb n) : ℂ :=
  if i = a then phase a b v else if i = b then conj (phase a b v) else (v i : ℂ)

theorem continuous_phaseCoordinate (a b i : Fin n) : Continuous (phaseCoordinate a b i) := by
  unfold phaseCoordinate phase
  split_ifs <;> fun_prop

private def phaseMonomial (a b : Fin n) (k : Fin n → ℕ) (v : Amb n) : ℂ :=
  ∏ i, phaseCoordinate a b i v ^ k i

private theorem phaseMonomial_split (a b : Fin n) (hab : a ≠ b) (k : Fin n → ℕ) (v : Amb n) :
    phaseMonomial a b k v = phase a b v ^ k a * conj (phase a b v) ^ k b *
      ∏ i ∈ (univ.erase a).erase b, (v i : ℂ) ^ k i := by
  unfold phaseMonomial
  rw [← mul_prod_erase _ _ (mem_univ a),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), ← mul_assoc]
  simp only [phaseCoordinate, ite_true, hab.symm, ite_false]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp [ne_of_mem_erase hi, ne_of_mem_erase (mem_of_mem_erase hi)]

private theorem phase_multiplier (p q : ℕ) (hpq : p ≠ q) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ p * conj w ^ q = -1 := by
  let t : ℝ := Real.pi / ((p : ℝ) - (q : ℝ))
  let z : ℂ := (t : ℂ) * Complex.I
  have hz : conj z = -z := by simp [z]
  refine ⟨Complex.exp z, Complex.norm_exp_ofReal_mul_I t, ?_⟩
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, hz]
  have hpq' : (p : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
  have h : ((p : ℝ) - (q : ℝ)) * t = Real.pi := by
    dsimp [t]
    field_simp
  have h' : (p : ℂ) * z + (q : ℂ) * -z = (Real.pi : ℂ) * Complex.I := by
    calc
      _ = (((((p : ℝ) - (q : ℝ)) * t : ℝ) : ℂ)) * Complex.I := by
        push_cast
        dsimp [z]
        ring
      _ = _ := by rw [h]
  rw [h', Complex.exp_pi_mul_I]

private theorem phaseMonomial_unequal (a b : Fin n) (hab : a ≠ b) (k : Fin n → ℕ)
    (hk : k a ≠ k b) : (∫ v : Sph n, phaseMonomial a b k v ∂sphUnif n) = 0 := by
  obtain ⟨w, hw, hmul⟩ := phase_multiplier (k a) (k b) hk
  let g := phaseIso a b hab w hw
  apply Bg.SphereMomentProof.integral_eq_zero_of_rotation g
  intro v
  simp only [rotSpin]
  rw [phaseMonomial_split a b hab, phaseMonomial_split a b hab, phaseIso_phase,
    map_mul, mul_pow, mul_pow]
  have he : (∏ i ∈ (univ.erase a).erase b, ((g (v : Amb n)) i : ℂ) ^ k i) =
      ∏ i ∈ (univ.erase a).erase b, ((v : Amb n) i : ℂ) ^ k i := by
    refine prod_congr rfl fun i hi => ?_
    rw [show g v i = _ from phaseIso_apply a b hab w hw v i,
      ite_eq_right (ne_of_mem_erase (mem_of_mem_erase hi)),
      ite_eq_right (ne_of_mem_erase hi)]
  rw [he]
  calc
    _ = (w ^ k a * conj w ^ k b) *
        (phase a b v ^ k a * conj (phase a b v) ^ k b *
          ∏ i ∈ (univ.erase a).erase b, ((v : Amb n) i : ℂ) ^ k i) := by ring
    _ = _ := by rw [hmul, neg_one_mul]

private def flip (i : Fin n) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ

private theorem flip_apply (i j : Fin n) (v : Amb n) :
    flip i v j = if j = i then -v j else v j := by
  change (if j = i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ) (v j) = _
  split_ifs <;> rfl

private theorem phaseMonomial_odd (a b : Fin n) (hab : a ≠ b) (k : Fin n → ℕ)
    {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) (hi : Odd (k i)) :
    (∫ v : Sph n, phaseMonomial a b k v ∂sphUnif n) = 0 := by
  apply Bg.SphereMomentProof.integral_eq_zero_of_rotation (flip i)
  intro v
  simp only [rotSpin]
  rw [phaseMonomial_split a b hab, phaseMonomial_split a b hab]
  have hph : phase a b (flip i v) = phase a b v := by
    simp [phase, flip_apply, hia.symm, hib.symm]
  rw [hph]
  let S := (univ.erase a).erase b
  have hiS : i ∈ S := by simp [S, hia, hib]
  rw [← mul_prod_erase S _ hiS, ← mul_prod_erase S _ hiS]
  simp only [flip_apply, ite_true, Complex.ofReal_neg, hi.neg_pow]
  have he : (∏ j ∈ S.erase i, ((if j = i then -(v : Amb n) j else
        (v : Amb n) j : ℝ) : ℂ) ^ k j) =
      ∏ j ∈ S.erase i, ((v : Amb n) j : ℂ) ^ k j := by
    refine prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (ne_of_mem_erase hj)]
  rw [he]
  ring

/-- The integral of a monomial in the phase coordinates is a nonnegative real number. -/
theorem integral_phaseMonomial (a b : Fin n) (hab : a ≠ b) (k : Fin n → ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫ v : Sph n, ∏ i, phaseCoordinate a b i v ^ k i ∂sphUnif n) = (r : ℂ) := by
  by_cases hk : k a = k b
  · by_cases ho : ∃ i ∈ (univ.erase a).erase b, Odd (k i)
    · obtain ⟨i, hi, hi'⟩ := ho
      refine ⟨0, le_rfl, ?_⟩
      rw [Complex.ofReal_zero]
      exact phaseMonomial_odd a b hab k (ne_of_mem_erase (mem_of_mem_erase hi))
        (ne_of_mem_erase hi) hi'
    · let f (v : Sph n) : ℝ := Complex.normSq (phase a b v) ^ k b *
          ∏ i ∈ (univ.erase a).erase b, (v : Amb n) i ^ k i
      have hf (v : Sph n) : phaseMonomial a b k v = (f v : ℂ) := by
        rw [phaseMonomial_split a b hab, hk, ← mul_pow, Complex.mul_conj]
        dsimp [f]
        push_cast
        rfl
      have hpos (v : Sph n) : 0 ≤ f v := by
        apply mul_nonneg (pow_nonneg (Complex.normSq_nonneg _) _)
        exact prod_nonneg fun i hi =>
          ((Nat.even_or_odd (k i)).resolve_right (fun h => ho ⟨i, hi, h⟩)).pow_nonneg _
      refine ⟨∫ v, f v ∂sphUnif n, integral_nonneg hpos, ?_⟩
      change (∫ v : Sph n, phaseMonomial a b k v ∂sphUnif n) = _
      simp_rw [hf]
      exact integral_ofReal
  · refine ⟨0, le_rfl, ?_⟩
    rw [Complex.ofReal_zero]
    exact phaseMonomial_unequal a b hab k hk

end

end SigmaModel.PointPositive
