module

public import SigmaModel.Proofs.Exp.TransferBound.MovingLaw
public import SigmaModel.Proofs.Exp.TransferBound.MovingBudget

/-!
# Relative jets of the mixed-coordinate integration density (L1507–L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates Matrix Bg Filter
open scoped Matrix Topology
local notation "PointJet" => LiftFlatScore.JetAt

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The reference standardization before the independent radial part is removed. -/
@[expose] def standardizedField (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ)
    (v : ι → Amb n) (z : E) : AmbientIndex ι n → ℝ :=
  flatten (fun i => g⁻¹ • (transportField T S (R z) v i - frameMean (R z) (m z) i))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem standardizedField_tangent (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ)
    (v : ι → Amb n) (z : E) :
    projectionMatrix T *ᵥ standardizedField T S R m g v z =
      flatten (standardizedCoordinate T S R m g v z) := by
  rw [standardizedField, projectionMatrix_action]
  congr 1
  funext i
  simp [standardizedCoordinate, frameMean, ← tang_apply, map_smul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem standardizedField_radial (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ)
    (v : ι → Amb n) (z : E)
    (hm : ∀ i, inner ℝ (R z i (T i : Amb n)) (m z i) = 0) :
    (1 - projectionMatrix T) *ᵥ standardizedField T S R m g v z =
      flatten (fun i => g⁻¹ • radialMap (T i : Amb n) (v i)) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, standardizedField, projectionMatrix_action]
  funext p
  have hrad (i : ι) :
      radialMap (T i : Amb n) ((R z i).symm (m z i)) = 0 := by
    change inner ℝ (T i : Amb n) ((R z i).symm (m z i)) • (T i : Amb n) = 0
    rw [← (R z i).inner_map_map, (R z i).apply_symm_apply, hm i, zero_smul]
  let u := fun i => g⁻¹ • (transportField T S (R z) v i - frameMean (R z) (m z) i)
  have he (i : ι) : u i - tangL (T i : Amb n) (u i) =
      g⁻¹ • radialMap (T i : Amb n) (v i) := by
    have h := tangL_add_radial (T i) (u i)
    calc
      _ = radialMap (T i : Amb n) (u i) := by
        exact sub_eq_of_eq_add (h.symm.trans (add_comm _ _))
      _ = _ := by
        simp only [u, map_smul, map_sub, frameMean, hrad, transportField_radial, sub_zero]
  change (u p.1).ofLp p.2 - (tangL (T p.1 : Amb n) (u p.1)).ofLp p.2 = _
  have h := congrArg (fun y : Amb n => y.ofLp p.2) (he p.1)
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, flatten] using h

/-- Logarithmic Jacobian from the sitewise graph charts. -/
@[expose] def chartLogWeight (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) (z : E) : ℝ :=
  ∑ i ∈ S, holdLogJacobian ((R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap,
    (T i : Amb n), tangL (T i : Amb n) (v i))

/-- The scalar density after the mixed-coordinate change, before the constant normalization. -/
@[expose] def movingWeight (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ)
    (C : Matrix ι ι ℝ) (v : ι → Amb n) (z : E) : ℝ :=
  Real.exp (movingExponent T S (R z) (m z) g C v) *
    |(fderiv ℝ (transportField T S (R z)) v).det|

omit [NormedSpace ℝ E] in
theorem movingWeight_log (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ)
    (C : Matrix ι ι ℝ) (v : ι → Amb n) (x : E) (hv : v ∈ transportDomain T S)
    (hR₀ : ∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hR : ∀ i, ContinuousAt
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x) :
    movingWeight T S R m g C v =ᶠ[nhds x] fun z =>
      Real.exp (movingExponent T S (R z) (m z) g C v + chartLogWeight T S R v z) := by
  have hd (i : ι) (hi : i ∈ S) :
      ∀ᶠ z in nhds x, (holdDifferential (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (T i : Amb n) (tangL (T i : Amb n) (v i))).det ≠ 0 := by
    let f := fun z : E => ((R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap,
      (T i : Amb n), tangL (T i : Amb n) (v i))
    have hf : ContinuousAt f x := (hR i).prodMk continuousAt_const
    have hfd := (holdDifferential_smooth (r := 0) (f x)
      ((hv i hi).trans (by norm_num))).continuousAt.comp hf
    have hdet := ContinuousLinearMap.continuous_det.continuousAt.comp hfd
    have hdet₀ : (holdDifferential (R x i).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (T i : Amb n) (tangL (T i : Amb n) (v i))).det ≠ 0 := by
      rw [hR₀]
      change (holdDifferential 1 (T i : Amb n) (tangL (T i : Amb n) (v i))).det ≠ 0
      rw [holdDifferential_one _ _ (by simp)]
      change (LinearMap.id : Amb n →ₗ[ℝ] Amb n).det ≠ 0
      simp
    exact hdet.eventually_ne hdet₀
  filter_upwards [(eventually_all_finset S).mpr hd] with z hz
  rw [movingWeight, Real.exp_add, transportField_abs_det T S (R z) v hv, chartLogWeight,
    Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun i hi => (Real.exp_log (abs_pos.mpr (hz i hi))).symm


/-- The relative density bound at the original output. -/
theorem movingWeight_relative (n r : ℕ) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ C : ℝ, ∃ p : ℕ, ∃ D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → Sph n) (S : Finset ι)
        (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ) (_hg : 0 < g)
        (Q : Matrix ι ι ℝ) (v : ι → Amb n) (x : E) (K B M γ : ℝ)
        (_hK : 1 ≤ K) (_hB : 0 ≤ B) (_hM : 0 ≤ M) (_hγ : 0 < γ) (_hγ₁ : γ ≤ 1)
        (_hQ : (Q - γ • (1 : Matrix ι ι ℝ)).PosSemidef) (_hQb : ∀ i j, |Q i j| ≤ K)
        (_hv : v ∈ transportDomain T S)
        (_hR₀ : ∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n))
        (_hR : ∀ i, PointJet r
          (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x J)
        (_hR' : ∀ i, PointJet r
          (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap -
          (R x i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x B)
        (_hm : ∀ i, PointJet r (fun z => m z i) x M)
        (_hmTan : ∀ z i, inner ℝ (R z i (T i : Amb n)) (m z i) = 0),
        let d : ℝ := Fintype.card (AmbientIndex ι n)
        let A := (r + 1 : ℝ) * ((2 ^ (6 * r) * J ^ 2 + 2) * K * (1 + d) ^ 4 +
          g⁻¹ * (2 ^ r * B + 2 * (2 ^ r * J * M)) + S.card * D)
        let y := standardizedCoordinate T S R m g v x
        ContDiffAt ℝ r (movingWeight T S R m g Q v) x ∧
          jetNorm r (movingWeight T S R m g Q v) x ≤
            C * movingWeight T S R m g Q v x * (1 + d + A + γ⁻¹) ^ p *
              (1 + ∑ i : AmbientIndex ι n, (flatten y i) ^ 2) ^ (2 * r) := by
  obtain ⟨C, p, hC, hrel⟩ := relative_augmented_jet r
  obtain ⟨D, hD, hJb⟩ := heldLogJacobian_jet n r J hJ
  refine ⟨C, p, D, hC, hD, ?_⟩
  intro E _ _ ι _ _ T S R m g hg Q v x K B M γ hK hB hM hγ hγ₁ hQ hQb hv hR₀ hR hR' hm hmTan d A y
  let P := projectionMatrix T
  let S' := fun z => inverseRotationCov (R z) Q
  let w := standardizedField T S R m g v
  let a := chartLogWeight T S R v
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hS' : ∀ᶠ z in nhds x,
      (S' z - γ • (1 : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ)).PosSemidef :=
    Filter.Eventually.of_forall fun z => inverseRotationCov_lower (R z) Q γ hQ
  have hrad : ∀ᶠ z in nhds x, (1 - P) *ᵥ w z = (1 - P) *ᵥ w x :=
    Filter.Eventually.of_forall fun z =>
      (standardizedField_radial T S R m g v z (hmTan z)).trans
        (standardizedField_radial T S R m g v x (hmTan x)).symm
  have hG (i j : AmbientIndex ι n) :
      PointJet r (fun z => (extendedCov T (R z) Q) i j) x
        ((2 ^ (6 * r) * J ^ 2 + 2) * K * (1 + d) ^ 4) :=
    augmentedCovariance_jet r T
      (fun z i => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      Q x J K hJ hK hQb hR i j
  have hG' (i j : AmbientIndex ι n) :
      ContDiffAt ℝ r (fun z => (P * S' z * P + (1 - P)) i j) x ∧
        jetNorm r (fun z => (P * S' z * P + (1 - P)) i j) x ≤ A := by
    refine ⟨(hG i j).smooth, (factorial_jet_le (hG i j)).trans ?_⟩
    dsimp only [A]
    gcongr
    exact le_add_of_nonneg_right (by positivity) |>.trans
      (le_add_of_nonneg_right (by positivity))
  have hy (i : AmbientIndex ι n) :
      ContDiffAt ℝ r (fun z => (P *ᵥ w z) i) x ∧
        jetNorm r (fun z => (P *ᵥ w z) i - (P *ᵥ w x) i) x ≤ A := by
    have h := ambient_coordinate_jet (standardizedCoordinate_jet T S R m g hg v x i.1 hB
      (hR i.1) (hR' i.1) (hm i.1)) i.2
    have he (z : E) : (P *ᵥ w z) i = (standardizedCoordinate T S R m g v z i.1).ofLp i.2 := by
      rw [standardizedField_tangent]
      rfl
    simp only [he]
    have h' : ContDiffAt ℝ r (fun z => (standardizedCoordinate T S R m g v z i.1).ofLp i.2) x := by
      have hEq : (fun z => (standardizedCoordinate T S R m g v z i.1).ofLp i.2) =
          fun z => ((standardizedCoordinate T S R m g v z i.1 -
            standardizedCoordinate T S R m g v x i.1).ofLp i.2) +
              (standardizedCoordinate T S R m g v x i.1).ofLp i.2 := by
        funext z
        simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_add_cancel]
      rw [hEq]
      exact h.smooth.add contDiffAt_const
    refine ⟨h', ?_⟩
    have h0 := factorial_jet_le h
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at h0
    refine h0.trans ?_
    dsimp only [A]
    gcongr
    nlinarith only [show 0 ≤ (2 ^ (6 * r) * J ^ 2 + 2) * K * (1 + d) ^ 4 by positivity,
      show 0 ≤ (S.card : ℝ) * D by positivity]
  have ha : ContDiffAt ℝ r a x ∧ jetNorm r a x ≤ A := by
    have h := hJb T S R x v hR₀ (fun i hi => (hv i hi).le) hR
    refine ⟨h.smooth, (factorial_jet_le h).trans ?_⟩
    dsimp only [A]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨hs, hbound⟩ := hrel P (projectionMatrix_hermitian T) (projectionMatrix_idem T)
    S' w a x γ A hγ hγ₁ hA hS' hrad hG' hy ha
  have he := movingWeight_log T S R m g Q v x hv hR₀ (fun i => (hR i).smooth.continuousAt)
  have he' : (fun z => Real.exp (-(1 / 2 : ℝ) *
      (Real.log (extendedCov T (R z) Q).det + w z ⬝ᵥ ((extendedCov T (R z) Q)⁻¹ *ᵥ w z)) + a z)) =
      fun z => Real.exp (movingExponent T S (R z) (m z) g Q v + chartLogWeight T S R v z) := by
    funext z
    rfl
  refine ⟨?_, ?_⟩
  · apply (hs.exp.congr_of_eventuallyEq ?_)
    exact he
  · have hjet : jetNorm r (movingWeight T S R m g Q v) x =
        jetNorm r (fun z => Real.exp (movingExponent T S (R z) (m z) g Q v +
          chartLogWeight T S R v z)) x := by
      unfold jetNorm jetNormOver
      exact Finset.sum_congr rfl fun k _ => by rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    rw [hjet]
    rw [he.eq_of_nhds]
    change jetNorm r (fun z => Real.exp (movingExponent T S (R z) (m z) g Q v +
        chartLogWeight T S R v z)) x ≤ C * Real.exp (movingExponent T S (R x) (m x) g Q v +
        chartLogWeight T S R v x) * (1 + d + A + γ⁻¹) ^ p *
          (1 + ∑ i : AmbientIndex ι n, (P *ᵥ w x) i ^ 2) ^ (2 * r) at hbound
    simpa only [P, w, standardizedField_tangent, y] using hbound


omit [NormedSpace ℝ E] in
/-- The chart Jacobians are nonzero throughout a common parameter neighborhood
on the closed tangent cap. -/
theorem movingWeight_log_uniform (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ)
    (C : Matrix ι ι ℝ) (x : E)
    (hR₀ : ∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hR : ∀ i, ContinuousAt
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x) :
    ∀ᶠ z in nhds x, ∀ v ∈ transportDomain T S,
      movingWeight T S R m g C v z =
        Real.exp (movingExponent T S (R z) (m z) g C v + chartLogWeight T S R v z) := by
  let K := Metric.closedBall (0 : Amb n) (1 / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have h (i : ι) (hi : i ∈ S) :
      ∀ᶠ z in nhds x, ∀ w ∈ K,
        (holdDifferential (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap
          (T i : Amb n) w).det ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    let f := fun p : E × Amb n =>
      ((R p.1 i).symm.toContinuousLinearEquiv.toContinuousLinearMap, (T i : Amb n), p.2)
    have hf₁ : ContinuousAt (fun p : E × Amb n =>
        (R p.1 i).symm.toContinuousLinearEquiv.toContinuousLinearMap) (x,w) :=
      by
        change ContinuousAt ((fun t : E =>
          (R t i).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘ Prod.fst) (x,w)
        exact (hR i).comp (continuousAt_fst (p := (x,w)))
    have hf₂ : ContinuousAt (fun p : E × Amb n => ((T i : Amb n), p.2)) (x,w) :=
      continuousAt_const.prodMk continuousAt_snd
    have hf : ContinuousAt f (x,w) := hf₁.prodMk hf₂
    have hwn : ‖w‖ ≤ 1 / 2 := by simpa [K] using hw
    have hD := (holdDifferential_smooth (r := 0) (f (x,w))
      (hwn.trans_lt (by norm_num))).continuousAt.comp hf
    have hd := ContinuousLinearMap.continuous_det.continuousAt.comp hD
    have h₀ : (holdDifferential (R x i).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (T i : Amb n) w).det ≠ 0 := by
      rw [hR₀]
      change (holdDifferential 1 (T i : Amb n) w).det ≠ 0
      rw [holdDifferential_one _ _ (by simp)]
      change (LinearMap.id : Amb n →ₗ[ℝ] Amb n).det ≠ 0
      simp
    exact hd.eventually_ne h₀
  filter_upwards [(eventually_all_finset S).mpr h] with z hz v hv
  rw [movingWeight, Real.exp_add, transportField_abs_det T S (R z) v hv,
    chartLogWeight, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i hi => (Real.exp_log (abs_pos.mpr (hz i hi _ ?_))).symm
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using (hv i hi).le)

end

end SigmaModel.DensityTransferBound



