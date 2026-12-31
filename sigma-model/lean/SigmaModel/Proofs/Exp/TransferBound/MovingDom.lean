module

public import SigmaModel.Proofs.Exp.TransferBound.RelativeMoving
public import SigmaModel.Proofs.Exp.TransferBound.UniformJets

/-!
# Gaussian domination on the common held-spin cylinder (DensityTransferBound, L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates Matrix Bg Filter Set
open scoped Topology Matrix

local notation "PointJet" => LiftFlatScore.JetAt

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [ProperSpace E] in
private theorem transport_joint_smooth (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n)
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0)
    (hv : ∀ i, ‖tangL (T i : Amb n) (v i)‖ ≤ 1 / 2) :
    ContDiffAt ℝ r (fun p : E × (ι → Amb n) => transportField T S (R p.1) p.2) (0,v) := by
  rw [contDiffAt_pi]
  intro i
  have hi : ContDiffAt ℝ r (fun p : E × (ι → Amb n) => p.2 i) (0,v) :=
    (ContinuousLinearMap.proj i : (ι → Amb n) →L[ℝ] Amb n).contDiff.contDiffAt.comp
      _ contDiffAt_snd
  by_cases hs : i ∈ S
  · simp only [transportField, hs, ite_true, heldCoordinate]
    have hr : ContDiffAt ℝ r
        (fun p : E × (ι → Amb n) => (R p.1 i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (0,v) := (hR i).comp ((0 : E),v) contDiffAt_fst
    have hq := chartSpin_smooth_along (T i) hi ((hv i).trans_lt (by norm_num))
    exact ((tangL (T i : Amb n)).contDiff.contDiffAt.comp (0,v) (hr.clm_apply hq)).add
      ((radialMap (T i : Amb n)).contDiff.contDiffAt.comp (0,v) hi)
  · simpa only [transportField, hs, ite_false] using hi

omit [ProperSpace E] [DecidableEq ι] in
private theorem mean_joint_smooth (r : ℕ) (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : E → ι → Amb n) (v : ι → Amb n)
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0)
    (hm : ContDiffAt ℝ r m 0) :
    ContDiffAt ℝ r (fun p : E × (ι → Amb n) => frameMean (R p.1) (m p.1)) (0,v) := by
  rw [contDiffAt_pi]
  intro i
  exact ((hR i).comp (0,v) contDiffAt_fst).clm_apply
    (((contDiffAt_pi.mp hm) i).comp (0,v) contDiffAt_fst)

/-- Only the bounded held tangent coordinates enter the nonlinear part of the log density. -/
theorem movingCorrection_jets (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n)
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0)
    (hm : ContDiffAt ℝ r m 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ z in nhds (0 : E), ∀ v ∈ transportDomain T S,
      PointJet r (fun t => transportField T S (R t) v - v - frameMean (R t) (m t)) z B ∧
      PointJet r (chartLogWeight T S R v) z B := by
  let V := ι → Amb n
  let K := Metric.closedBall (0 : V) (1 / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  let b := fun p : E × V => transportField T S (R p.1) p.2 - p.2 - frameMean (R p.1) (m p.1)
  let a := fun p : E × V => chartLogWeight T S R p.2 p.1
  have hw (v : V) (hv : v ∈ K) : ∀ i, ‖tangL (T i : Amb n) (v i)‖ ≤ 1 / 2 := by
    intro i
    exact (tang_norm_le (T i) (v i)).trans
      ((norm_le_pi_norm _ _).trans (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hv))
  have hb (v : V) (hv : v ∈ K) : ContDiffAt ℝ r b (0,v) := by
    exact ((transport_joint_smooth r T S R v hR (hw v hv)).sub contDiffAt_snd).sub
      (mean_joint_smooth r R m v hR hm)
  obtain ⟨A, hA, hb'⟩ := compact_partial_jet r K hK b hb
  obtain ⟨J, hJ, hJb⟩ := holdLogJacobian_budget n r
  have ha (v : V) (hv : v ∈ K) : ContDiffAt ℝ r a (0,v) := by
    unfold a chartLogWeight
    apply ContDiffAt.sum
    intro i hi
    let F := fun p : E × V => ((R p.1 i).symm.toContinuousLinearEquiv.toContinuousLinearMap,
      (T i : Amb n), tangL (T i : Amb n) (p.2 i))
    have hF : ContDiffAt ℝ r F (0,v) := by
      have h₁ : ContDiffAt ℝ r (fun p : E × V =>
          (R p.1 i).symm.toContinuousLinearEquiv.toContinuousLinearMap) (0,v) :=
        (hR i).comp ((0 : E),v) contDiffAt_fst
      have h₂ : ContDiffAt ℝ r (fun p : E × V => tangL (T i : Amb n) (p.2 i)) (0,v) :=
        (((tangL (T i : Amb n)).comp
          (ContinuousLinearMap.proj i : V →L[ℝ] Amb n)).contDiff.contDiffAt.comp
          ((0 : E),v) contDiffAt_snd)
      exact h₁.prodMk ((contDiffAt_const (c := (T i : Amb n))).prodMk h₂)
    have h0 : F (0,v) = (1, (T i : Amb n), tangL (T i : Amb n) (v i)) := by
      simp [F, hR₀, ContinuousLinearMap.one_def]
    exact ((h0.symm ▸ hJb _ _ (by simp) (hw v hv i)).smooth).comp _ hF
  obtain ⟨B, hB, ha'⟩ := compact_partial_jet r K hK a ha
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  filter_upwards [hb', ha'] with z hz hz' v hv
  let w := heldProj T S v
  have hmem : w ∈ K := Metric.mem_closedBall.mpr (by
    simpa only [dist_zero_right] using heldProj_bound T S v hv)
  refine ⟨((hz w hmem).mono (le_max_left _ _)).congr ?_,
    ((hz' w hmem).mono (le_max_right _ _)).congr ?_⟩
  · exact Filter.Eventually.of_forall fun t => by
      simp only [b, transport_correction T S (R t) v, w]
  · exact Filter.Eventually.of_forall fun t => by
      simp only [a, chartLogWeight, w]
      exact Finset.sum_congr rfl fun i hi => by simp [heldProj, hi, tangL_idem]

omit [ProperSpace E] in
private theorem covariance_local_jets (r : ℕ) (T : ι → Sph n)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (Q : Matrix ι ι ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hQ : (Q - γ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0) :
    let G := fun t => extendedCov T (R t) Q
    ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
      (∀ᶠ z in nhds (0 : E), ∀ i j, PointJet r (fun t => G t i j) z A) ∧
      (∀ᶠ z in nhds (0 : E), PointJet r (fun t => Real.log (G t).det) z B ∧
        ∀ i j, PointJet r (fun t => (G t)⁻¹ i j) z B) := by
  intro G
  have hG (i j : AmbientIndex ι n) : ContDiffAt ℝ r (fun t => G t i j) 0 := by
    obtain ⟨J, hJ, hJ'⟩ := eventually_family_pointJet
      (fun i t => (R t i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0 hR
    let K := 1 + ∑ i : ι, ∑ j : ι, |Q i j|
    have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hB (i j : ι) : |Q i j| ≤ K := by
      have h₁ := Finset.single_le_sum (f := fun j => |Q i j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h₂ := Finset.single_le_sum (f := fun i => ∑ j, |Q i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      exact h₁.trans (h₂.trans (le_add_of_nonneg_left zero_le_one))
    exact (augmentedCovariance_jet r T
      (fun t i => (R t i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      Q 0 J K (zero_le_one.trans hJ) hK hB hJ'.self_of_nhds i j).smooth
  have hGlo (t : E) := extendedCov_lower T (R t) Q γ hγ₁ hQ
  obtain ⟨A, hA, hA'⟩ := eventually_family_pointJet
    (fun p : AmbientIndex ι n × AmbientIndex ι n => fun t => G t p.1 p.2) 0
    (fun p => hG p.1 p.2)
  obtain ⟨D,p,hD,hD'⟩ := JetNormMatrixLogDet.proof r
  let B := r.factorial * (D * (1 + Fintype.card (AmbientIndex ι n) +
    (r + 1 : ℝ) * A + γ⁻¹) ^ p)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A,B,hA,hB,hA'.mono (fun z hz i j => hz (i,j)),?_⟩
  have hjets : ∀ᶠ z in nhds (0 : E),
      PointJet r (fun t => Real.log (G t).det) z B ∧
        ∀ i j, PointJet r (fun t => (G t)⁻¹ i j) z B := by
    filter_upwards [hA'] with z hz
    obtain ⟨hi, hl⟩ := hD' G z γ ((r + 1 : ℝ) * A) hγ (by positivity)
      (hGlo z) (fun i j => ⟨(hz (i,j)).smooth, factorial_jet_le (hz (i,j))⟩)
    refine ⟨⟨hl.1, fun j hj => ?_⟩, fun i j => ⟨(hi i j).1, fun k hk => ?_⟩⟩
    · exact (ChartEstimates.derivativeLeJet hj _ _).trans
        (mul_le_mul_of_nonneg_left hl.2 (by positivity))
    · exact (ChartEstimates.derivativeLeJet hk _ _).trans
        (mul_le_mul_of_nonneg_left (hi i j).2 (by positivity))
  exact hjets

omit [ProperSpace E] [DecidableEq ι] in
private theorem standardized_full_jet (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n)
    (g : ℝ) (hg : 0 < g) (v : ι → Amb n) (z : E) (L : ℝ) (hL : 1 ≤ L)
    (hb : PointJet r (fun t => transportField T S (R t) v - v - frameMean (R t) (m t)) z L) :
    ∀ i, PointJet r (fun t => standardizedField T S R m g v t i) z
      (g⁻¹ * (1 + L) * (1 + ‖v‖)) := by
  let w := standardizedField T S R m g v
  let b := fun t => transportField T S (R t) v - v - frameMean (R t) (m t)
  have hw' (t : E) : w t = flatten (g⁻¹ • (v + b t)) := by
    unfold w standardizedField b
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    congr 1
    abel
  intro i
  have he := ((LiftFlatScore.JetAt.const r v z).add hb).smul g⁻¹
  have hh := ambient_coordinate_jet (he.map (ContinuousLinearMap.proj i.1)) i.2
  simp only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hg.le)] at hh
  have hEq : (fun t => (g⁻¹ • (v + b t) i.1 : Amb n).ofLp i.2) = fun t => w t i := by
    funext t
    rw [hw']
    rfl
  have hh' := hEq ▸ hh
  refine hh'.mono ?_
  have hproj : ‖(ContinuousLinearMap.proj i.1 : (ι → Amb n) →L[ℝ] Amb n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm x i.1
  calc
    _ ≤ g⁻¹ * (‖v‖ + L) := mul_le_of_le_one_left (by positivity) hproj
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hg.le)
      nlinarith [norm_nonneg v, mul_nonneg (by linarith : 0 ≤ L) (norm_nonneg v)]

omit [ProperSpace E] in
private theorem full_log_jet (r : ℕ) (G : E → Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ)
    (w : E → AmbientIndex ι n → ℝ) (q : E → ℝ) (z : E) (B U L t : ℝ)
    (hB : 0 ≤ B) (_hU : 0 ≤ U) (hL : 0 ≤ L) (_ht : 0 ≤ t)
    (hlog : PointJet r (fun z => Real.log (G z).det) z B)
    (hi : ∀ i j, PointJet r (fun z => (G z)⁻¹ i j) z B)
    (hw : ∀ i, PointJet r (fun z => w z i) z (U * (1 + t)))
    (hq : PointJet r q z L) :
    let f := fun z => -(1 / 2 : ℝ) * (Real.log (G z).det + w z ⬝ᵥ ((G z)⁻¹ *ᵥ w z)) + q z
    let C₀ := (B + (Fintype.card (AmbientIndex ι n) : ℝ) ^ 2 *
      (2 ^ r * (2 ^ r * U * B) * U) * 2) / 2 + L
    ContDiffAt ℝ r f z ∧ jetNorm r (fun y => f y - f z) z ≤ 2 * (r + 1 : ℝ) * C₀ * (1 + t ^ 2) := by
  intro f C₀
  have hjet := gaussian_log_pointJet G w q z B B (U * (1 + t)) L hlog hi hw hq
  have hEq : (fun t => -(1 / 2 : ℝ) *
      (Real.log (G t).det + ∑ i, ∑ j, w t i * (G t)⁻¹ i j * w t j) + q t) = f := by
    funext t
    simp only [f, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hEq] at hjet
  have hjet' : PointJet r f z (C₀ * (1 + t ^ 2)) := hjet.mono (by
    dsimp [C₀]
    have hs : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤
      (Fintype.card (AmbientIndex ι n) : ℝ) ^ 2 * 2 ^ r * 2 ^ r * U ^ 2 * B by positivity),
      mul_nonneg hB (sq_nonneg t), mul_nonneg hL (sq_nonneg t)])
  have hval : ‖f z‖ ≤ C₀ * (1 + t ^ 2) := by
    simpa only [norm_iteratedFDeriv_zero] using hjet'.norm_le 0 (Nat.zero_le r)
  have hcenter := (hjet'.sub (LiftFlatScore.JetAt.const r (f z) z)).mono
    (show C₀ * (1 + t ^ 2) + ‖f z‖ ≤ 2 * (C₀ * (1 + t ^ 2)) by linarith)
  refine ⟨hjet'.smooth,(factorial_jet_le hcenter).trans_eq ?_⟩
  ring

omit [DecidableEq ι] in
private theorem ambient_norm_sq_le (v : ι → Amb n) :
    ‖v‖ ^ 2 ≤ ∑ i : AmbientIndex ι n, flatten v i ^ 2 := by
  have hS : 0 ≤ ∑ p : AmbientIndex ι n, flatten v p ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm' : ‖v‖ ≤ Real.sqrt (∑ p : AmbientIndex ι n, flatten v p ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hS, Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => ∑ k : Fin n, flatten v (j,k) ^ 2)
      (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm' 2).trans_eq (Real.sq_sqrt hS)

private theorem tail_scalar (d g x y L B q log quad s : ℝ)
    (hd : 0 ≤ d) (_hg : 0 ≤ g) (hx : 0 ≤ x) (_hy : 0 ≤ y) (_hL : 0 ≤ L)
    (ht : x ≤ y + L) (hsum : g ^ 2 * y ^ 2 ≤ s) (hquad : d * s ≤ quad)
    (hl : |log| ≤ B) (hq : |q| ≤ L) :
    -(1 / 2 : ℝ) * (log + quad) + q ≤
      B / 2 + L + (d * g ^ 2 / 2) * L ^ 2 - (d * g ^ 2 / 4) * x ^ 2 := by
  have hs : x ^ 2 ≤ 2 * (y ^ 2 + L ^ 2) := by
    have hh := pow_le_pow_left₀ hx ht 2
    nlinarith [sq_nonneg (y - L)]
  have he : d * g ^ 2 / 4 * x ^ 2 ≤ quad / 2 + (d * g ^ 2 / 2) * L ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ d * g ^ 2 / 4 by positivity),
      mul_le_mul_of_nonneg_left hsum hd, hquad]
  linarith only [neg_abs_le log, hl, le_abs_self q, hq, he]

private theorem full_log_tail (G : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ)
    (hG : G.PosDef) (v b : ι → Amb n) (g : ℝ) (hg : 0 < g) (A B L q : ℝ)
    (hA : 1 ≤ A) (hL : 0 ≤ L) (hEntry : ∀ i j, |G i j| ≤ A)
    (hb : ‖b‖ ≤ L) (hlog : |Real.log G.det| ≤ B) (hq : |q| ≤ L) :
    let w := flatten (g⁻¹ • (v + b))
    let d := A * (1 + Fintype.card (AmbientIndex ι n) : ℝ)
    (- (1 / 2 : ℝ)) * (Real.log G.det + w ⬝ᵥ (G⁻¹ *ᵥ w)) + q ≤
      B / 2 + L + (d⁻¹ * g⁻¹ ^ 2 / 2) * L ^ 2 - (d⁻¹ * g⁻¹ ^ 2 / 4) * ‖v‖ ^ 2 := by
  intro w d
  have hd : 0 < d := by dsimp [d]; positivity
  have hquad := inverse_quadratic_lower G hG A (zero_lt_one.trans_le hA) hEntry w
  have hsum := ambient_norm_sq_le (g⁻¹ • (v + b))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hg.le), mul_pow] at hsum
  have ht : ‖v‖ ≤ ‖v + b‖ + L := by
    calc
      _ = ‖v + b - b‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le (v + b) b).trans (add_le_add le_rfl hb)
  exact tail_scalar d⁻¹ g⁻¹ ‖v‖ ‖v+b‖ L B q (Real.log G.det)
    (w ⬝ᵥ (G⁻¹ *ᵥ w)) (∑ i, w i ^ 2) (inv_nonneg.mpr hd.le)
    (inv_nonneg.mpr hg.le) (norm_nonneg _) (norm_nonneg _) hL ht hsum hquad hlog hq

/-- Uniform Gaussian decay and logarithmic jets on the common chart. -/
theorem moving_log_dom (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n)
    (g : ℝ) (hg : 0 < g) (Q : Matrix ι ι ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hQ : (Q - γ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0)
    (hm : ContDiffAt ℝ r m 0) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧
      ∀ᶠ z in nhds (0 : E), ∀ v ∈ transportDomain T S,
        let f := fun t => movingExponent T S (R t) (m t) g Q v + chartLogWeight T S R v t
        ContDiffAt ℝ r f z ∧ jetNorm r (fun t => f t - f z) z ≤ C * (1 + ‖v‖ ^ 2) ∧
          f z ≤ C - a * ‖v‖ ^ 2 := by
  classical
  let G := fun t => extendedCov T (R t) Q
  obtain ⟨A,B,hA,hB,hA',hj⟩ := covariance_local_jets r T R Q γ hγ hγ₁ hQ hR
  obtain ⟨L,hL,hL'⟩ := movingCorrection_jets r T S R m hR₀ hR hm
  let d := A * (1 + Fintype.card (AmbientIndex ι n) : ℝ)
  let a := d⁻¹ * g⁻¹ ^ 2 / 4
  let U := g⁻¹ * (1 + L)
  let C₀ := (B + (Fintype.card (AmbientIndex ι n) : ℝ) ^ 2 *
    (2 ^ r * (2 ^ r * U * B) * U) * 2) / 2 + L
  let C₁ := B / 2 + L + (d⁻¹ * g⁻¹ ^ 2 / 2) * L ^ 2
  let C := max (2 * (r + 1 : ℝ) * C₀) C₁
  have ha : 0 < a := by dsimp [a,d]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀,U]; positivity
  refine ⟨C,a,(le_trans (by dsimp [C₁,d]; positivity : 0 ≤ C₁) (le_max_right _ _)),ha,?_⟩
  filter_upwards [hA',hj,hL'] with z hz hj' hv' v hv
  obtain ⟨hb,hlog⟩ := hv' v hv
  let w := standardizedField T S R m g v
  let b := fun t => transportField T S (R t) v - v - frameMean (R t) (m t)
  have hw := standardized_full_jet r T S R m g hg v z L hL hb
  have h := full_log_jet r G w (chartLogWeight T S R v) z B U L ‖v‖ hB
    (by dsimp [U]; positivity) (zero_le_one.trans hL) (norm_nonneg _) hj'.1 hj'.2 hw hlog
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  have hentry (i j : AmbientIndex ι n) : |G z i j| ≤ A := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hz i j).norm_le 0 (Nat.zero_le r)
  have hval : ‖b z‖ ≤ L := by
    simpa only [norm_iteratedFDeriv_zero] using hb.norm_le 0 (Nat.zero_le r)
  have hl : |Real.log (G z).det| ≤ B := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hj'.1.norm_le 0 (Nat.zero_le r)
  have hq : |chartLogWeight T S R v z| ≤ L := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hlog.norm_le 0 (Nat.zero_le r)
  have hwEq : w z = flatten (g⁻¹ • (v + b z)) := by
    unfold w standardizedField b
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    congr 1
    abel
  have ht := full_log_tail (G z) (extendedCov_posDef T (R z) Q γ hγ hγ₁ hQ) v (b z)
    g hg A B L (chartLogWeight T S R v z) hA (zero_le_one.trans hL) hentry hval hl hq
  rw [← hwEq] at ht
  exact ht.trans (sub_le_sub_right (le_max_right _ _) _)

end

end SigmaModel.DensityTransferBound

