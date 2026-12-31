module

public import SigmaModel.Proofs.Mob.Telescope.Offsets
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Chain rule for the normalized adjoint blocks of MobDerivativeTelescope, L5335. -/

public section

namespace SigmaModel.MobTelescope

open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The linear restriction to a child of a product space. -/
@[expose] def childRead {s d r n : ℕ} [NeZero r] (a : MobOffset d) :
    (MobOffset r → Amb n) →L[ℝ] (MobOffset s → Amb n) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (mobChild a x)

theorem childRead_frame {s d r n : ℕ} [NeZero s] [NeZero d] [NeZero r]
    (hr : s * d = r) (q : Config (MobOffset r) n) (a b : MobOffset d)
    (x : MobOffset s) (i : Fin n) :
    childRead (n := n) (s := s) b (FormCalc.frame q (mobChild a x, i)) =
      if b = a then FormCalc.frame (fun y => q (mobChild b y)) (x, i) else 0 := by
  classical
  funext y
  have hinj := (childEquiv hr).injective
  have heq : mobChild (sParent := r) b y = mobChild a x ↔ b = a ∧ y = x := by
    constructor
    · intro h
      have hh : (b, y) = (a, x) := hinj (by simpa only [childEquiv_apply] using h)
      exact Prod.mk.inj hh
    · rintro ⟨rfl, rfl⟩
      rfl
  by_cases h : b = a
  · subst b
    by_cases hy : y = x
    · subst y
      simp [childRead, FormCalc.frame, FormCalc.ambFrame, ambient]
    · have hne : mobChild (sParent := r) a y ≠ mobChild a x := fun h' => hy ((heq.mp h').2)
      simp [childRead, FormCalc.frame, FormCalc.ambFrame, hy, hne]
  · have hne : mobChild (sParent := r) b y ≠ mobChild a x := fun h' => h ((heq.mp h').1)
    simp [childRead, FormCalc.frame, FormCalc.ambFrame, h, hne]

/-- A derivative of the child average sees only the child containing the perturbed site. -/
theorem childAverage_fderiv {s d r n : ℕ} [NeZero s] [NeZero d] [NeZero r]
    (hr : s * d = r) (f : (MobOffset s → Amb n) → Amb n)
    (hf : Differentiable ℝ f) (q : Config (MobOffset r) n)
    (a : MobOffset d) (x : MobOffset s) (i : Fin n) :
    fderiv ℝ (mobChildAverage (d := d) f) (ambient q)
        (FormCalc.frame q (mobChild a x, i)) =
      ((d : ℝ) ^ 2)⁻¹ •
        fderiv ℝ f (ambient (fun y => q (mobChild a y)))
          (FormCalc.frame (fun y => q (mobChild a y)) (x, i)) := by
  classical
  let D := fun b : MobOffset d =>
    (fderiv ℝ f (childRead (s := s) (r := r) b (ambient q))).comp
      (childRead (s := s) (r := r) b)
  have hd (b : MobOffset d) : HasFDerivAt (f ∘ childRead (r := r) b) (D b) (ambient q) :=
    (hf _).hasFDerivAt.comp _ (childRead b).hasFDerivAt
  have hav := (HasFDerivAt.sum (u := Finset.univ) fun b _ => hd b).const_smul
    (((d : ℝ) ^ 2)⁻¹)
  have hfun : mobChildAverage (d := d) f = ((d : ℝ) ^ 2)⁻¹ •
      ∑ b : MobOffset d, f ∘ childRead (r := r) b := by
    funext v
    simp [mobChildAverage, childRead, Finset.sum_apply]
  rw [hfun, hav.fderiv]
  simp only [smul_apply, sum_apply,
    D, ContinuousLinearMap.comp_apply, childRead_frame hr]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp [childRead, ambient]
    rfl
  · intro b _ hba
    simp [hba]
  · simp

/-- Matrix of the adjoint of a linear derivative in Euclidean coordinates. -/
@[expose] def adjointMatrix {n : ℕ} (D : Amb n →L[ℝ] Amb n) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm D).transpose

theorem adjointMatrix_apply {n : ℕ} (D : Amb n →L[ℝ] Amb n) (v : Amb n)
    (i : Fin n) :
    D v i = ∑ j, adjointMatrix D j i * v j := by
  have h := Matrix.ofLp_toEuclideanCLM ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm D) v
  rw [StarAlgEquiv.apply_symm_apply] at h
  have hi := congrFun h i
  simpa [adjointMatrix, Matrix.mulVec, dotProduct] using hi

/-- Normalized derivative blocks for one averaging and normalization step. -/
theorem block_comp {s d r n : ℕ} [NeZero s] [NeZero d] [NeZero r]
    (hr : s * d = r) (f : (MobOffset s → Amb n) → Amb n) (hf : Differentiable ℝ f)
    (g : Amb n → Amb n) (hg : Differentiable ℝ g)
    (q : Config (MobOffset r) n) (a : MobOffset d) (x : MobOffset s)
    (t u α : ℝ) (ht : Real.sqrt t = Real.sqrt u * Real.sqrt α) :
    mobJacobianBlock t (g ∘ mobChildAverage (d := d) f) q (mobChild a x) =
      mobJacobianBlock u f (fun y => q (mobChild a y)) x *
        (Real.sqrt α • adjointMatrix
          (fderiv ℝ g (mobChildAverage (d := d) f (ambient q)))) := by
  classical
  have hav : Differentiable ℝ (mobChildAverage (sParent := r) (d := d) f) := by
    have hfun : mobChildAverage (d := d) f = ((d : ℝ) ^ 2)⁻¹ •
        ∑ b : MobOffset d, f ∘ childRead (r := r) b := by
      funext v
      simp [mobChildAverage, childRead, Finset.sum_apply]
    rw [hfun]
    exact (Differentiable.sum fun b _ => hf.comp (childRead _).differentiable).const_smul _
  have hcard : (Fintype.card (MobOffset r) : ℝ) * ((d : ℝ) ^ 2)⁻¹ =
      Fintype.card (MobOffset s) := by
    rw [← hr, offset_card, offset_card]
    push_cast
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    field_simp
  ext i j
  simp only [mobJacobianBlock, Matrix.smul_apply, Matrix.of_apply, mobJacobian,
    Matrix.mul_apply, smul_eq_mul]
  rw [fderiv_comp _ (hg _) (hav _), ContinuousLinearMap.comp_apply,
    childAverage_fderiv hr f hf, map_smul]
  rw [PiLp.smul_apply, smul_eq_mul, adjointMatrix_apply, ht]
  have hcard' : (Fintype.card (MobOffset r) : ℝ) * ((d : ℝ) ^ 2)⁻¹ =
      (Fintype.card (MobOffset s) : ℝ) := hcard
  calc
    _ = (Real.sqrt u * Real.sqrt α * (Fintype.card (MobOffset s) : ℝ)) *
        ∑ k, adjointMatrix (fderiv ℝ g (mobChildAverage f (ambient q))) k j *
          fderiv ℝ f (ambient (fun y => q (mobChild a y)))
            (FormCalc.frame (fun y => q (mobChild a y)) (x, i)) k := by
      rw [← hcard']
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem norm_adjointMatrix {n : ℕ} (D : Amb n →L[ℝ] Amb n) :
    ‖adjointMatrix D‖ = ‖D‖ := by
  let M := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm D
  have h : M.transpose = star M := by ext i j; simp
  change ‖M.transpose‖ = ‖D‖
  rw [h, norm_star, ← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]

theorem adjointMatrix_sub {n : ℕ} (D F : Amb n →L[ℝ] Amb n) :
    adjointMatrix (D - F) = adjointMatrix D - adjointMatrix F := by
  simp [adjointMatrix, map_sub]

theorem adjointMatrix_smul {n : ℕ} (a : ℝ) (D : Amb n →L[ℝ] Amb n) :
    adjointMatrix (a • D) = a • adjointMatrix D := by
  simp [adjointMatrix, map_smul]

theorem adjointMatrix_projection {n : ℕ} (e : Amb n) :
    adjointMatrix (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (mobProjection e)) =
      mobProjection e := by
  simp [adjointMatrix, mobProjection, Matrix.transpose_vecMulVec]

theorem block_zero {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (q : Config (MobOffset (L ^ 0)) n) (x : MobOffset (L ^ 0)) :
    mobJacobianBlock 1 (mobDirection (L := L) ρ c B 0) q x =
      mobProjection (q x : Amb n) := by
  classical
  have hy : mobDirection (n := n) (L := L) ρ c B 0 = fun v => v x := by
    funext v
    rw [mobDirection, dite_eq_left rfl]
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp
  have hf : fderiv ℝ (fun v : MobOffset (L ^ 0) → Amb n => v x) (ambient q) =
      ContinuousLinearMap.proj x := by
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MobOffset (L ^ 0) => Amb n) x).fderiv
  rw [hy]
  ext i j
  simp only [mobJacobianBlock, Matrix.smul_apply, Matrix.of_apply, mobJacobian, hf,
    Real.sqrt_one, offset_card, pow_zero, one_pow, Nat.cast_one, one_mul, one_smul]
  simp only [ContinuousLinearMap.proj_apply, FormCalc.frame, FormCalc.ambFrame,
    Pi.single_eq_same]
  change tang (q x : Amb n) (basisVec i) j = mobProjection (q x : Amb n) i j
  simp [tang, basisVec, mobProjection, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm]

theorem next_lt (B : ℕ → ℝ) {j : ℕ} (hj : j ≠ 0) : costNextLevel B j < j := by
  unfold costNextLevel
  omega

theorem direction_eq {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    {j : ℕ} (hj : j ≠ 0) :
    mobDirection (n := n) (L := L) ρ c B j =
      mobNormalize ρ c (B j) ∘
        mobChildAverage (d := L ^ (j - costNextLevel B j))
          (mobDirection (L := L) ρ c B (costNextLevel B j)) := by
  funext q
  rw [mobDirection, dite_eq_right hj]
  rfl

theorem projection_step {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    {j : ℕ} (hj : j ≠ 0) (q : Config (MobOffset (L ^ j)) n)
    (a : MobOffset (L ^ (j - costNextLevel B j)))
    (x : MobOffset (L ^ costNextLevel B j)) :
    mobProjectionProduct (L := L) ρ c B j q (mobChild a x) =
      mobProjectionProduct (L := L) ρ c B (costNextLevel B j)
        (fun y => q (mobChild a y)) x *
        ((Real.sqrt (B j / B (costNextLevel B j)) /
          mobDenom ρ c (B j) ‖mobChildDirections (d := L ^ (j - costNextLevel B j))
            (s := L ^ costNextLevel B j) q‖) • mobProjection (meanDir q Finset.univ)) := by
  let k := costNextLevel B j
  have hr : L ^ k * L ^ (j - k) = L ^ j := level_factor (next_lt B hj).le
  have he := (childEquiv hr).symm_apply_apply (a, x)
  rw [childEquiv_apply, childEquiv_symm_apply] at he
  rw [mobProjectionProduct, dite_eq_right hj]
  dsimp only
  rw [show (Fin.ofNat (L ^ (j - k)) ((mobChild a x).1.val / L ^ k),
            Fin.ofNat (L ^ (j - k)) ((mobChild a x).2.val / L ^ k)) = a
      from congrArg Prod.fst he,
    show (Fin.ofNat (L ^ k) (mobChild a x).1.val,
          Fin.ofNat (L ^ k) (mobChild a x).2.val) = x from congrArg Prod.snd he]
  rw [Matrix.mul_smul]

theorem jacobian_step {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    {j : ℕ} (hj : j ≠ 0) (q : Config (MobOffset (L ^ j)) n) (β : ℝ)
    (hβ : 0 < β) (hBk : 0 < B (costNextLevel B j))
    (hf : Differentiable ℝ (mobDirection (n := n) (L := L) ρ c B (costNextLevel B j)))
    (hg : Differentiable ℝ (mobNormalize ρ c (B j) : Amb n → Amb n))
    (a : MobOffset (L ^ (j - costNextLevel B j)))
    (x : MobOffset (L ^ costNextLevel B j)) :
    mobJacobianBlock (B j / β) (mobDirection (L := L) ρ c B j) q (mobChild a x) =
      mobJacobianBlock (B (costNextLevel B j) / β)
        (mobDirection (L := L) ρ c B (costNextLevel B j)) (fun y => q (mobChild a y)) x *
        (Real.sqrt (B j / B (costNextLevel B j)) • adjointMatrix
          (fderiv ℝ (mobNormalize ρ c (B j))
            (mobDirectionInput (L := L) ρ c B j (ambient q)))) := by
  rw [direction_eq ρ c B hj]
  apply block_comp (level_factor (next_lt B hj).le) _ hf _ hg
  rw [← Real.sqrt_mul (div_nonneg hBk.le hβ.le)]
  congr 1
  field_simp

end

end SigmaModel.MobTelescope
