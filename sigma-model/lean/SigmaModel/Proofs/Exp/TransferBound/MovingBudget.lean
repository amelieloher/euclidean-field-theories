module

public import SigmaModel.Proofs.Exp.TransferBound.Budget
public import SigmaModel.Proofs.Exp.TransferBound.Frames
public import SigmaModel.Proofs.Exp.TransferBound.Transport
public import SigmaModel.Proofs.Exp.TransferBound.Projection

/-!
# Standardized displacement jets in the moving frames (L1509–L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates Bg ContinuousLinearMap
open scoped Matrix
local notation "PointJet" => LiftFlatScore.JetAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The evaluation bilinear map on moving rotations has norm at most one. -/
theorem end_apply_jet {r : ℕ} {A : E → End n} {u : E → Amb n} {x : E} {J M : ℝ}
    (hA : PointJet r A x J) (hu : PointJet r u x M) :
    PointJet r (fun z => A z (u z)) x (2 ^ r * J * M) := by
  let L : End n →L[ℝ] Amb n →L[ℝ] Amb n := ContinuousLinearMap.id ℝ (End n)
  change PointJet r (fun z => L (A z) (u z)) x _
  refine (hA.bilinear hu L).mono ?_
  have hL : ‖L‖ ≤ 1 := norm_id_le
  calc
    _ ≤ 2 ^ r * 1 * J * M := by gcongr <;> first | exact hA.nonneg | exact hu.nonneg
    _ = _ := by ring

private theorem tang_jet {r : ℕ} (T : Sph n) {f : E → Amb n} {x : E} {B : ℝ}
    (hf : PointJet r f x B) : PointJet r (fun z => tangL (T : Amb n) (f z)) x B := by
  have hL : ‖tangL (T : Amb n)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact tang_norm_le T v
  exact (hf.map (tangL (T : Amb n))).mono (mul_le_of_le_one_left hf.nonneg hL)

/-- A held coordinate changes by the tangent projection of the centered inverse rotation. -/
theorem held_centered_jet {r : ℕ} (T : Sph n) (R : E → Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : Amb n) {x : E} {B : ℝ}
    (hR : PointJet r (fun z => (R z).symm.toContinuousLinearEquiv.toContinuousLinearMap -
      (R x).symm.toContinuousLinearEquiv.toContinuousLinearMap) x B) :
    PointJet r (fun z => heldCoordinate T (R z) v - heldCoordinate T (R x) v) x
      (2 ^ r * B) := by
  let q := chartSpin T v
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  have h := end_apply_jet hR (LiftFlatScore.JetAt.const r (q : Amb n) x)
  rw [hq, mul_one] at h
  apply (tang_jet T h).congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [heldCoordinate, q, sub_apply, map_sub]
    abel

/-- The tangent part of the standardized coordinate after the held-spin change. -/
@[expose] noncomputable def standardizedCoordinate (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ)
    (v : ι → Amb n) (z : E) (i : ι) : Amb n :=
  g⁻¹ • tangL (T i : Amb n) (transportField T S (R z) v i -
    (R z i).symm (m z i))

omit [Fintype ι] in
/-- Centered standardized displacements cost the change of the held chart and the mean,
divided by the positive Gaussian scale. The value of the unheld coordinate does not enter. -/
theorem standardizedCoordinate_jet {r : ℕ} (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ) (hg : 0 < g)
    (v : ι → Amb n) (x : E) (i : ι) {J B M : ℝ} (hB : 0 ≤ B)
    (hR : PointJet r (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x J)
    (hR' : PointJet r (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap -
      (R x i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x B)
    (hm : PointJet r (fun z => m z i) x M) :
    PointJet r (fun z => standardizedCoordinate T S R m g v z i -
      standardizedCoordinate T S R m g v x i) x
      (g⁻¹ * (2 ^ r * B + 2 * (2 ^ r * J * M))) := by
  let f := fun z => (R z i).symm (m z i)
  have hf : PointJet r f x (2 ^ r * J * M) := end_apply_jet hR hm
  have hf' : PointJet r (fun z => f z - f x) x (2 * (2 ^ r * J * M)) := by
    have hval : ‖f x‖ ≤ 2 ^ r * J * M := by
      simpa only [norm_iteratedFDeriv_zero] using hf.norm_le 0 (Nat.zero_le r)
    exact (hf.sub (LiftFlatScore.JetAt.const r _ x)).mono (by linarith)
  let H := fun z => transportField T S (R z) v i
  have ht : PointJet r (fun z => H z - H x) x (2 ^ r * B) := by
    by_cases hi : i ∈ S
    · simpa only [H, transportField, hi, ite_true] using held_centered_jet (T i)
        (fun z => R z i) (v i) hR'
    · simp only [H, transportField, hi, ite_false, sub_self]
      exact (LiftFlatScore.JetAt.const r (0 : Amb n) x).mono (by simp; positivity)
  have h := (tang_jet (T i) (ht.sub hf')).smul g⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hg.le)] at h
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [standardizedCoordinate, map_sub, smul_sub, f, H]
  abel


private theorem single_norm (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : Amb n)‖ = 1 := by
  simp [PiLp.norm_single]

private theorem matrixEnd_entry (L : End n) (i j : Fin n) :
    (ObsJets.matrixEnd n).symm L i j = (L (EuclideanSpace.single j 1)).ofLp i := by
  have h := ObsJets.matrixEnd_apply ((ObsJets.matrixEnd n).symm L)
    (EuclideanSpace.single j 1)
  rw [AlgEquiv.apply_symm_apply] at h
  rw [h]
  change _ = (((ObsJets.matrixEnd n).symm L) *ᵥ
    (WithLp.ofLp (EuclideanSpace.single j 1))) i
  rw [show (EuclideanSpace.single j (1 : ℝ) : Amb n).ofLp = Pi.single j 1 by rfl,
    Matrix.mulVec_single]
  simp

omit [Fintype ι] in
/-- Each block rotation matrix entry inherits its site's endomorphism jet bound. -/
theorem siteMatrix_jet {r : ℕ} {R : E → ι → End n} {x : E} {J : ℝ} (hJ : 0 ≤ J)
    (hR : ∀ i, PointJet r (fun z => R z i) x J) (p q : AmbientIndex ι n) :
    PointJet r (fun z => siteMatrix (R z) p q) x (2 ^ r * J) := by
  by_cases hpq : p.1 = q.1
  · have h := end_apply_jet (hR p.1)
      (LiftFlatScore.JetAt.const r (EuclideanSpace.single q.2 (1 : ℝ) : Amb n) x)
    rw [single_norm, mul_one] at h
    have he := ambient_coordinate_jet h p.2
    simpa only [siteMatrix, hpq, ite_true, matrixEnd_entry] using he
  · simp only [siteMatrix, hpq, ite_false]
    exact (LiftFlatScore.JetAt.const r (0 : ℝ) x).mono (by simp; positivity)

private theorem projectionMatrix_entry (T : ι → Sph n) (p q : AmbientIndex ι n) :
    |projectionMatrix T p q| ≤ 1 := by
  let v := unflatten (Pi.single q (1 : ℝ))
  have hv (x : ι) : ‖v x‖ ≤ 1 := by
    by_cases h : x = q.1
    · subst x
      have he : v q.1 = EuclideanSpace.single q.2 1 := by
        apply WithLp.ofLp_injective
        funext j
        simp [v, unflatten, EuclideanSpace.single, Pi.single_apply, Prod.ext_iff]
      rw [he, single_norm]
    · have he : v x = 0 := by
        apply WithLp.ofLp_injective
        funext j
        simp [v, unflatten, Prod.ext_iff, h]
      simp [he]
  have he := congrFun (projectionMatrix_action T v) p
  change (projectionMatrix T *ᵥ Pi.single q 1) p = _ at he
  rw [Matrix.mulVec_single] at he
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply] at he
  rw [he]
  change |(tang (T p.1 : Amb n) (v p.1)).ofLp p.2| ≤ 1
  have he : (tang (T p.1 : Amb n) (v p.1)).ofLp p.2 =
      inner ℝ (EuclideanSpace.single p.2 1 : Amb n) (tang (T p.1 : Amb n) (v p.1)) := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [he, ← Real.norm_eq_abs]
  have hu : ‖tang (T p.1 : Amb n) (v p.1)‖ ≤ 1 := by
    exact (tang_norm_le (T p.1) (v p.1)).trans (hv _)
  exact (norm_inner_le_norm _ _).trans (by simpa only [single_norm, one_mul] using hu)

/-- Polynomial matrix-entry budget for the projected covariance with independent radial
coordinates. Its degree depends only on the differentiation order. -/
theorem augmentedCovariance_jet (r : ℕ) (T : ι → Sph n)
    (R : E → ι → End n) (C : Matrix ι ι ℝ) (x : E) (J K : ℝ)
    (hJ : 0 ≤ J) (hK : 1 ≤ K) (hC : ∀ i j, |C i j| ≤ K)
    (hR : ∀ i, PointJet r (fun z => R z i) x J) :
    let P := projectionMatrix T
    let G := fun z => P * (siteMatrix (R z) * componentwise n C *
      (siteMatrix (R z))ᵀ) * P + (1 - P)
    ∀ i j, PointJet r (fun z => G z i j) x
      ((2 ^ (6 * r) * J ^ 2 + 2) * K * (1 + Fintype.card (AmbientIndex ι n) : ℝ) ^ 4) := by
  intro P G i j
  let d : ℝ := Fintype.card (AmbientIndex ι n)
  let A := fun z => siteMatrix (R z)
  let B := fun _ : E => componentwise n C
  let B₁ := fun z => A z * B z
  let B₂ := fun z => B₁ z * (A z)ᵀ
  let B₃ := fun z => P * B₂ z
  let B₄ := fun z => B₃ z * P
  have hP (p q : AmbientIndex ι n) : PointJet r (fun _ : E => P p q) x 1 :=
    constant_matrix_pointJet P r x 1 (projectionMatrix_entry T) p q
  have hA (p q : AmbientIndex ι n) : PointJet r (fun z => A z p q) x (2 ^ r * J) :=
    siteMatrix_jet hJ hR p q
  have hAt (p q : AmbientIndex ι n) :
      PointJet r (fun z => (A z)ᵀ p q) x (2 ^ r * J) := hA q p
  have hB (p q : AmbientIndex ι n) : PointJet r (fun z => B z p q) x K := by
    apply constant_matrix_pointJet
    intro p q
    change |C p.1 q.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2| ≤ K
    rw [Matrix.one_apply]
    split
    · simpa using hC p.1 q.1
    · simpa using (zero_le_one.trans hK)
  have hB₁ := matrix_mul_pointJet A B x (2 ^ r * J) K hA hB
  have hB₂ := matrix_mul_pointJet B₁ (fun z => (A z)ᵀ) x _ _ hB₁ hAt
  have hB₃ := matrix_mul_pointJet (fun _ => P) B₂ x _ _ hP hB₂
  have hB₄ := matrix_mul_pointJet B₃ (fun _ => P) x _ _ hB₃ hP
  have hQ (p q : AmbientIndex ι n) : PointJet r (fun _ : E => (1 - P) p q) x 2 := by
    apply constant_matrix_pointJet
    intro p q
    refine (abs_sub _ _).trans ?_
    have h : |(1 : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ) p q| ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> norm_num
    linarith [projectionMatrix_entry T p q]
  have h := (hB₄ i j).add (hQ i j)
  refine h.mono ?_
  dsimp only [B₁, B₂, B₃, B₄, P, G] at h ⊢
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have he : d ^ 4 ≤ (1 + d) ^ 4 := pow_le_pow_left₀ hd (by linarith) _
  have h₁ : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
  have h₂ : 2 ≤ 2 * K * (1 + d) ^ 4 := by nlinarith
  calc
    _ = (2 : ℝ) ^ (6 * r) * J ^ 2 * K * d ^ 4 + 2 := by
      rw [show 6 * r = r * 6 by omega, pow_mul]
      dsimp [d]
      ring
    _ ≤ (2 : ℝ) ^ (6 * r) * J ^ 2 * K * (1 + d) ^ 4 + 2 * K * (1 + d) ^ 4 :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) h₂
    _ = _ := by ring


/-- The log of the product chart Jacobian contributes one bounded jet at each held site. -/
theorem heldLogJacobian_jet (n r : ℕ) (J : ℝ) (_hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ι : Type} [Fintype ι] (T : ι → Sph n) (S : Finset ι)
      (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (x : E) (v : ι → Amb n),
      (∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n)) →
      (∀ i ∈ S, ‖tangL (T i : Amb n) (v i)‖ ≤ 1 / 2) →
      (∀ i, PointJet r (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x J) →
      PointJet r (fun z => ∑ i ∈ S, holdLogJacobian
        ((R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap,
          (T i : Amb n), tangL (T i : Amb n) (v i))) x (S.card * C) := by
  obtain ⟨A, hA, h⟩ := holdLogJacobian_budget n r
  let C : ℝ := r.factorial * A * (max 1 J) ^ r
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro E _ _ ι _ T S R x v hR hv hjet
  have hh (i : ι) (hi : i ∈ S) : PointJet r (fun z => holdLogJacobian
      ((R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap,
        (T i : Amb n), tangL (T i : Amb n) (v i))) x C := by
    let f := fun z => ((R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap,
      (T i : Amb n), tangL (T i : Amb n) (v i))
    have he : f x = (1, (T i : Amb n), tangL (T i : Amb n) (v i)) := by
      simp [f, hR, ContinuousLinearMap.one_def]
    have hconst : PointJet r (fun _ : E => ((T i : Amb n), tangL (T i : Amb n) (v i))) x 1 := by
      apply (LiftFlatScore.JetAt.const _ _ _).mono
      change max ‖(T i : Amb n)‖ ‖tangL (T i : Amb n) (v i)‖ ≤ 1
      exact max_le (by simp) ((hv i hi).trans (by norm_num))
    have hf := (hjet i).pair hconst
    have hf' : PointJet r f x (max 1 J) := by simpa only [f, max_comm] using hf
    have hg : PointJet r holdLogJacobian (f x) A := by rw [he]; exact h _ _ (by simp) (hv i hi)
    have H := hf'.comp hg
    simpa only [max_eq_right (le_max_left (1 : ℝ) J), C, Function.comp_def, f] using H
  simpa only [Finset.sum_const, nsmul_eq_mul] using LiftFlatScore.JetAt.sum S hh

end SigmaModel.DensityTransferBound
