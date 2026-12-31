module

public import SigmaModel.Statements.Bg.Sphere.Moments
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-! # SphereMonomialSigns (L5527, L6190, L6512) -/

public section

open MeasureTheory Finset

namespace SigmaModel.Bg

private def coordinateSigns {n : ℕ} (i : Fin n) (j : Fin n) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private noncomputable def flipCoordinate {n : ℕ} (i : Fin n) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  LinearIsometryEquiv.piLpCongrRight 2 (coordinateSigns i)

private theorem flipCoordinate_apply {n : ℕ} (i j : Fin n) (x : Amb n) :
    flipCoordinate i x j = if j = i then -x j else x j := by
  change coordinateSigns i j (x j) = _
  by_cases h : j = i <;> simp [coordinateSigns, h]

private noncomputable def rotSpinHomeomorph {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) : Sph n ≃ₜ Sph n :=
  { toEquiv :=
      { toFun := rotSpin g
        invFun := rotSpin g.symm
        left_inv := fun q => Subtype.ext (g.symm_apply_apply q.1)
        right_inv := fun q => Subtype.ext (g.apply_symm_apply q.1) }
    continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- A function that changes sign under an orthogonal action has zero spherical integral. -/
theorem SphereMomentProof.integral_eq_zero_of_rotation {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Amb n ≃ₗᵢ[ℝ] Amb n) (f : Sph n → E)
    (hf : ∀ q, f (rotSpin g q) = -f q) : (∫ q, f q ∂sphUnif n) = 0 := by
  have h := (SphereUniform.proof n g).integral_comp (rotSpinHomeomorph g).measurableEmbedding f
  change (∫ q, f (rotSpin g q) ∂sphUnif n) = ∫ q, f q ∂sphUnif n at h
  simp_rw [hf, integral_neg] at h
  have ht : (2 : ℝ) • (∫ q, f q ∂sphUnif n) = 0 := by
    rw [two_smul]
    exact (congrArg ((∫ q, f q ∂sphUnif n) + ·) h.symm).trans (add_neg_cancel _)
  exact (smul_eq_zero.mp ht).resolve_left two_ne_zero

private theorem odd_coordinate_integral {n : ℕ} (a : Fin n → ℕ) (i : Fin n)
    (hi : Odd (a i)) :
    (∫ q : Sph n, ∏ j, (q : Amb n) j ^ a j ∂sphUnif n) = 0 := by
  let g := flipCoordinate i
  let f (q : Sph n) := ∏ j, (q : Amb n) j ^ a j
  have hf (q : Sph n) : f (rotSpin g q) = -f q := by
    unfold f
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
    change (g q.1 i) ^ a i * (∏ j ∈ univ.erase i, (g q.1 j) ^ a j) = _
    have hprod : (∏ j ∈ univ.erase i, (g q.1 j) ^ a j) =
        ∏ j ∈ univ.erase i, q.1 j ^ a j := by
      exact prod_congr rfl fun j hj => by
        rw [show g q.1 j = q.1 j by simp [g, flipCoordinate_apply, ne_of_mem_erase hj]]
    rw [hprod, show g q.1 i = -q.1 i by simp [g, flipCoordinate_apply], hi.neg_pow, neg_mul]
  exact SphereMomentProof.integral_eq_zero_of_rotation g f hf

theorem SphereMonomialSigns.proof : SphereMonomialSigns.Stmt := by
  intro n a f
  have hf : Continuous f := by
    change Continuous (fun q : Sph n => ∏ i, (q : Amb n) i ^ a i)
    fun_prop
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  refine ⟨hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f), ?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact odd_coordinate_integral a i hi
  · by_cases h : ∃ i, Odd (a i)
    · obtain ⟨i, hi⟩ := h
      exact (odd_coordinate_integral a i hi).ge
    · apply integral_nonneg
      intro q
      exact prod_nonneg fun i _ =>
        ((Nat.even_or_odd (a i)).resolve_right (fun hi => h ⟨i, hi⟩)).pow_nonneg _

end SigmaModel.Bg
