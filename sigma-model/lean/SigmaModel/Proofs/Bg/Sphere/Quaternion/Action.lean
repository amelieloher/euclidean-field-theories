module

public import SigmaModel.Proofs.Bg.Sphere.Quaternion.Arc

/-!
# Quaternion spin action

`Quaternion.proof` formalizes the unit quaternion action in dimension at least
three (Paper 1, L198) and its order-four half-turn lift (L6147–6153).
-/

public section

namespace SigmaModel.Bg

private theorem conjugate_re_zero (a u : Quaternion ℝ) (hu : u.re = 0) :
    (a * u * star a).re = 0 := by
  apply Quaternion.star_eq_neg.mp
  simp only [star_mul, star_star, Quaternion.star_eq_neg.mpr hu, mul_neg, neg_mul, mul_assoc]

private theorem spinImaginary_of_spin {n : ℕ} (hn : 3 ≤ n) (a : Quaternion ℝ)
    (v : Amb n) :
    spinImaginary hn (quaternionSpin hn a v) = a * spinImaginary hn v * star a := by
  apply Quaternion.ext
  · exact (conjugate_re_zero a (spinImaginary hn v) rfl).symm
  · rfl
  · rfl
  · rfl

private theorem spin_apply {n : ℕ} (hn : 3 ≤ n) (a : Quaternion ℝ) (v : Amb n)
    (i : Fin n) :
    quaternionSpin hn a v i =
      if i.val = 0 then (a * spinImaginary hn v * star a).imI
      else if i.val = 1 then (a * spinImaginary hn v * star a).imJ
      else if i.val = 2 then (a * spinImaginary hn v * star a).imK else v i :=
  rfl

private theorem spin_mul {n : ℕ} (hn : 3 ≤ n) (a b : Quaternion ℝ) (v : Amb n) :
    quaternionSpin hn (a * b) v = quaternionSpin hn a (quaternionSpin hn b v) := by
  have hconj : (a * b) * spinImaginary hn v * star (a * b) =
      a * (b * spinImaginary hn v * star b) * star a := by
    simp only [star_mul, mul_assoc]
  apply PiLp.ext
  intro i
  rw [spin_apply hn (a * b) v, spin_apply hn a (quaternionSpin hn b v),
    spinImaginary_of_spin, hconj, spin_apply hn b v]
  split_ifs <;> rfl

private theorem ambient_norm_sq_split {m : ℕ} (hn : 3 ≤ 3 + m) (v : Amb (3 + m)) :
    ‖v‖ ^ 2 = Quaternion.normSq (spinImaginary hn v) +
      ∑ i : Fin m, v (Fin.natAdd 3 i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add (a := 3) (b := m),
    Fin.sum_univ_three, Quaternion.normSq_def']
  change _ = (0 : ℝ) ^ 2 + _ + _ + _ + _
  rw [zero_pow (by decide : 2 ≠ 0), zero_add]
  rfl

private theorem spin_norm {n : ℕ} (hn : 3 ≤ n) (a : Quaternion ℝ) (ha : ‖a‖ = 1)
    (v : Amb n) : ‖quaternionSpin hn a v‖ = ‖v‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ambient_norm_sq_split hn, ambient_norm_sq_split hn, spinImaginary_of_spin]
  congr 1
  · simp [Quaternion.normSq_eq_norm_mul_self, norm_mul, ha]
  · apply Finset.sum_congr rfl
    intro i _
    have hi : 3 ≤ (Fin.natAdd 3 i).val := by simp [Fin.val_natAdd]
    rw [spin_apply, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

private noncomputable def spinLinear {n : ℕ} (hn : 3 ≤ n) (a : Quaternion ℝ) :
    Amb n →ₗ[ℝ] Amb n where
  toFun := quaternionSpin hn a
  map_add' v w := by
    have h : spinImaginary hn (v + w) = spinImaginary hn v + spinImaginary hn w := by
      ext <;> simp [spinImaginary]
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, spin_apply, h, mul_add, add_mul, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add]
    split_ifs <;> rfl
  map_smul' r v := by
    have h : spinImaginary hn (r • v) = r • spinImaginary hn v := by
      ext <;> simp [spinImaginary]
    apply PiLp.ext
    intro i
    simp only [RingHom.id_apply, PiLp.smul_apply, spin_apply, h, mul_smul_comm, smul_mul_assoc,
      Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul]
    split_ifs <;> rfl

private noncomputable def spinEquiv {n : ℕ} (hn : 3 ≤ n) (a : Quaternion ℝ)
    (ha : ‖a‖ = 1) : Amb n ≃ₗᵢ[ℝ] Amb n := by
  let f : Amb n →ₗᵢ[ℝ] Amb n := ⟨spinLinear hn a, spin_norm hn a ha⟩
  exact LinearIsometryEquiv.ofSurjective f
    (LinearMap.injective_iff_surjective.mp f.injective)

private theorem spinMatrix_eq_toMatrix {n : ℕ} (A : Amb n →L[ℝ] Amb n) :
    spinMatrix A =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap := by
  ext i j
  simp [spinMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]

private theorem isometry_det_mul_self {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    LinearMap.det g.toLinearMap * LinearMap.det g.toLinearMap = 1 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h := (Matrix.det_of_mem_unitary (g.toMatrix_mem_unitaryGroup b b)).2
  simpa [LinearMap.det_toMatrix] using h

private theorem unit_quaternion_square_root (a : Quaternion ℝ) (ha : ‖a‖ = 1) :
    ∃ b : Quaternion ℝ, ‖b‖ = 1 ∧ b * b = a := by
  obtain ⟨u, -, -, hu, hnorm⟩ := QuaternionArc.proof a ha
  let z : Quaternion ℝ := (1 / 2 : ℝ) • u
  have hz : z + z = u := by
    dsimp only [z]
    rw [← add_smul]
    norm_num
  refine ⟨NormedSpace.exp z, hnorm _, ?_⟩
  let : NormedAlgebra ℚ (Quaternion ℝ) := .restrictScalars ℚ ℝ (Quaternion ℝ)
  rw [← NormedSpace.exp_add_of_commute (Commute.refl z), hz, hu]

private theorem spin_det {n : ℕ} (hn : 3 ≤ n) (a : Quaternion ℝ) (ha : ‖a‖ = 1) :
    (spinMatrix (spinEquiv hn a ha).toContinuousLinearEquiv.toContinuousLinearMap).det = 1 := by
  obtain ⟨b, hb, hba⟩ := unit_quaternion_square_root a ha
  let g := spinEquiv hn b hb
  have hcomp : (spinEquiv hn a ha).toLinearMap = g.toLinearMap ∘ₗ g.toLinearMap := by
    apply LinearMap.ext
    intro v
    change quaternionSpin hn a v = quaternionSpin hn b (quaternionSpin hn b v)
    rw [← spin_mul, hba]
  rw [spinMatrix_eq_toMatrix, LinearMap.det_toMatrix]
  change LinearMap.det (spinEquiv hn a ha).toLinearMap = 1
  rw [hcomp, LinearMap.det_comp]
  exact isometry_det_mul_self g

private theorem halfTurnLift_order : orderOf halfTurnLift = 4 := by
  have hsq : halfTurnLift ^ 2 = -1 := by
    simpa [Quaternion.normSq_eq_norm_mul_self, Quaternion.halfTurnLift_norm] using
      (Quaternion.sq_eq_neg_normSq (a := halfTurnLift)).mpr rfl
  refine (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨?_, ?_⟩
  · calc
      halfTurnLift ^ 4 = (halfTurnLift ^ 2) ^ 2 := by rw [← pow_mul]
      _ = 1 := by simp [hsq]
  · intro m hm hmpos hpow
    interval_cases m
    · have h := congrArg (fun q : Quaternion ℝ => q.re) hpow
      norm_num [halfTurnLift] at h
    · rw [hsq] at hpow
      have h := congrArg (fun q : Quaternion ℝ => q.re) hpow
      norm_num at h
    · rw [pow_succ, hsq, neg_one_mul] at hpow
      have h := congrArg (fun q : Quaternion ℝ => q.re) hpow
      norm_num [halfTurnLift] at h

private theorem halfTurn_conjugate (u : Quaternion ℝ) :
    halfTurnLift * u * star halfTurnLift = ⟨u.re, -u.imI, -u.imJ, u.imK⟩ := by
  ext <;> simp [halfTurnLift]

private theorem spin_halfTurn {n : ℕ} (hn : 3 ≤ n) (v : Amb n) (i : Fin n) :
    quaternionSpin hn halfTurnLift v i = if i.val < 2 then -v i else v i := by
  rw [spin_apply, halfTurn_conjugate]
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi]
    rfl
  by_cases h1 : i.val = 1
  · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
    rw [hi]
    rfl
  by_cases h2 : i.val = 2
  · have hi : i = ⟨2, by omega⟩ := Fin.ext h2
    rw [hi]
    rfl
  have hlt : ¬ i.val < 2 := by omega
  simp [h0, h1, h2, hlt]

theorem Quaternion.proof : Quaternion.Stmt := by
  refine ⟨Quaternion.halfTurnLift_norm, halfTurnLift_order, ?_⟩
  intro n hn
  refine ⟨?_, ?_, spin_halfTurn hn⟩
  · intro a ha
    exact ⟨spinEquiv hn a ha, fun _ => rfl, spin_det hn a ha⟩
  · intro a b _ _ v
    exact spin_mul hn a b v

end SigmaModel.Bg
