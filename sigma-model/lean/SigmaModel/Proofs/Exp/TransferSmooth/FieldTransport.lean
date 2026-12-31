module

public import SigmaModel.Proofs.Exp.TransferSmooth.Transport

/-! The product change of coordinates for `DensityTransferSmooth` (L1507–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open Set GaussianCoordinates

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

@[expose] def heldDomain (T : ι → Sph n) (S : Finset ι) (c : ℝ) : Set (ι → Amb n) :=
  {v | ∀ i ∈ S, ‖tang (T i : Amb n) (v i)‖ < c}

omit [Fintype ι] in
theorem heldDomain_open (T : ι → Sph n) (S : Finset ι) (c : ℝ) :
    IsOpen (heldDomain T S c) := by
  have he : heldDomain T S c =
      ⋂ i ∈ S, {v : ι → Amb n | ‖tang (T i : Amb n) (v i)‖ < c} := by
    ext v
    simp [heldDomain]
  rw [he]
  apply isOpen_biInter_finset
  intro i _
  exact isOpen_lt ((tangL (T i : Amb n)).continuous.comp (continuous_apply i)).norm
    continuous_const

open Classical in
@[expose] def transferField (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) : ι → Amb n :=
  fun i => if i ∈ S then holdCoord (T i) (R i) (v i) else v i

omit [Fintype ι] in
theorem transferField_injOn (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    {c : ℝ} (hc : c ≤ 1)
    (hR : ∀ i ∈ S, ∀ v : Amb n, ‖tang (T i : Amb n) v‖ < c →
      0 < inner ℝ (T i : Amb n) ((R i).symm (chartSpin (T i) v : Amb n))) :
    InjOn (transferField T S R) (heldDomain T S c) := by
  classical
  intro v hv w hw h
  funext i
  have hi := congrFun h i
  by_cases his : i ∈ S
  · simp only [transferField, his, ite_true] at hi
    exact holdCoord_injOn (T i) (R i) {v | ‖tang (T i : Amb n) v‖ < c}
      (fun v hv => ⟨hv.le.trans hc, hR i his v hv⟩) (hv i his) (hw i his) hi
  · simpa only [transferField, his, ite_false] using hi

theorem transferField_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) {v : E → ι → Amb n} {x : E}
    {r : WithTop ℕ∞}
    (hR : ∀ i, ContDiffAt ℝ r (fun y =>
      (R y i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x)
    (hv : ContDiffAt ℝ r v x) (h : v x ∈ heldDomain T S 1) :
    ContDiffAt ℝ r (fun y => transferField T S (R y) (v y)) x := by
  classical
  rw [contDiffAt_pi] at hv ⊢
  intro i
  by_cases hi : i ∈ S
  · simp only [transferField, hi, ite_true]
    exact holdCoord_smooth _ (hR i) (hv i) (h i hi)
  · simpa only [transferField, hi, ite_false] using hv i

omit [Fintype ι] in
theorem transferField_coverage (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (c : ℝ) (w : ι → Amb n)
    (h : ∀ i ∈ S, ‖tang (T i : Amb n) (w i)‖ ≤ 1 ∧
      0 < inner ℝ (T i : Amb n) (R i (chartSpin (T i) (w i) : Amb n)) ∧
      ‖tang (T i : Amb n) (R i (chartSpin (T i) (w i) : Amb n))‖ < c) :
    w ∈ transferField T S R '' heldDomain T S c := by
  classical
  have hex (i : S) := holdCoord_preimage (T i) (R i) (w i)
    (h i i.property).1 (h i i.property).2.1
  choose q hq₁ hq₂ using hex
  let v : ι → Amb n := fun i => if hi : i ∈ S then q ⟨i, hi⟩ else w i
  refine ⟨v, ?_, ?_⟩
  · intro i hi
    dsimp only [v]
    rw [dite_eq_left hi, hq₂ ⟨i, hi⟩]
    exact (h i hi).2.2
  · funext i
    by_cases hi : i ∈ S
    · simp only [transferField, hi, ite_true, v, dite_true]
      exact hq₁ ⟨i, hi⟩
    · simp [transferField, hi, v]

open Classical in
/-- Projection onto the coordinates which must be held in physical space. -/
@[expose] def heldProjection (T : ι → Sph n) (S : Finset ι) : (ι → Amb n) →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.pi fun i => if i ∈ S then
    (tangL (T i : Amb n)).comp (ContinuousLinearMap.proj i) else 0

open Classical in
omit [Fintype ι] in
theorem heldProjection_apply (T : ι → Sph n) (S : Finset ι) (v : ι → Amb n) (i : ι) :
    heldProjection T S v i = if i ∈ S then tang (T i : Amb n) (v i) else 0 := by
  classical
  by_cases hi : i ∈ S <;> simp [heldProjection, hi, tang_apply]

theorem heldProjection_norm_le (T : ι → Sph n) (S : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (v : ι → Amb n) (hv : v ∈ heldDomain T S c) : ‖heldProjection T S v‖ ≤ c := by
  classical
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [heldProjection_apply]
  by_cases hi : i ∈ S
  · simpa only [hi, ite_true] using (hv i hi).le
  · simp [hi, hc]

omit [Fintype ι] in
/-- The nonlinear part of the transfer depends only on the held tangent coordinates. -/
theorem transferField_eq (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) :
    transferField T S R v = v + (transferField T S R (heldProjection T S v) -
      heldProjection T S v) := by
  classical
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, transferField, heldProjection_apply]
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, holdCoord]
    have he : chartSpin (T i) (tang (T i : Amb n) (v i)) = chartSpin (T i) (v i) :=
      chartSpin_congr_tang _ (tang_eq_self _ ⟨_, tang_mem _ _⟩)
    rw [he, radial_tang, add_zero]
    have hv := tang_add_radial (T i) (v i)
    exact (by abel : tang (T i : Amb n) ((R i).symm (chartSpin (T i) (v i) : Amb n)) +
      radial (T i) (v i) = (tang (T i : Amb n) (v i) + radial (T i) (v i)) +
      (tang (T i : Amb n) ((R i).symm (chartSpin (T i) (v i) : Amb n)) -
        tang (T i : Amb n) (v i))).trans (congrArg (fun p => p + _) hv)
  · simp [hi]

end

end SigmaModel.TransferSmooth




