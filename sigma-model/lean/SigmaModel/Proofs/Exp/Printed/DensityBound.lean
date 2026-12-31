module

public import SigmaModel.Statements.Exp.Printed
public import SigmaModel.Proofs.Exp.TransferBound.Proof
public import SigmaModel.Proofs.Exp.Printed.CoordIntegral
import all SigmaModel.Proofs.Exp.TransferBound.Proof
import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep

/-! `DensityBoundPrinted.Stmt` (p.exp.product, L1487-L1491, L1507-L1514). The density is
`movingWeight`, which factors into its value on tangent coordinates and the Gaussian of the normal
part; it is bounded by `uniform_weight_budget`, and the identity of the laws is
`mixed_gaussian_integral_coords`, with tests which also read the coordinates of the field. -/

public section

namespace SigmaModel

open MeasureTheory GaussianCoordinates Matrix Bg Classical DensityTransferBound ObsJets
open scoped Matrix Topology

/-- The moving weight is the weight of the tangent part times the Gaussian of the normal part. -/
private theorem movingWeight_tangent {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : ι → Sph n) (S : Finset ι) {j : ℕ} (R : (Fin j → ℝ) → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : (Fin j → ℝ) → ι → Amb n) (g : ℝ) (Q : Matrix ι ι ℝ) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hQ : (Q - γ • (1 : Matrix ι ι ℝ)).PosSemidef) (z : Fin j → ℝ)
    (hm : ∀ i, inner ℝ (R z i (T i : Amb n)) (m z i) = 0) (v : ι → Amb n)
    (hv : v ∈ transportDomain T S) :
    movingWeight T S R m g Q v z =
      movingWeight T S R m g Q (fun i => tang (T i : Amb n) (v i)) z *
        Real.exp (-(1 / 2 : ℝ) * ∑ i, (g⁻¹ * inner ℝ (T i : Amb n) (v i)) ^ 2) := by
  set w : ι → Amb n := fun i => tang (T i : Amb n) (v i) with hw
  have hwP (i : ι) : w i = tangL (T i : Amb n) (v i) := rfl
  have hww (i : ι) : tangL (T i : Amb n) (w i) = tangL (T i : Amb n) (v i) := by
    rw [hwP, tangL_idem]
  have hwv : w ∈ transportDomain T S := fun i hi => by rw [hww]; exact hv i hi
  have hrw (i : ι) : radialMap (T i : Amb n) (w i) = 0 := by
    have h := tangL_add_radial (T i) (w i)
    rw [hww, ← hwP] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hdiff (i : ι) : transportField T S (R z) v i =
      transportField T S (R z) w i + radialMap (T i : Amb n) (v i) := by
    unfold transportField
    split
    · rw [heldCoordinate, heldCoordinate, chartSpin_congr_proj (T i) (hww i), hrw, add_zero]
    · rw [hwP, tangL_add_radial]
  let r := flatten (fun i => g⁻¹ • radialMap (T i : Amb n) (v i))
  let y := standardizedField T S R m g w z
  have hy : standardizedField T S R m g v z = y + r := by
    funext p
    have h : g⁻¹ • (transportField T S (R z) v p.1 - frameMean (R z) (m z) p.1) =
        g⁻¹ • (transportField T S (R z) w p.1 - frameMean (R z) (m z) p.1) +
          g⁻¹ • radialMap (T p.1 : Amb n) (v p.1) := by
      rw [hdiff, ← smul_add]
      congr 1
      abel
    exact congrArg (fun a : Amb n => a.ofLp p.2) h
  have hPy : projectionMatrix T *ᵥ y = y := by
    have h := standardizedField_radial T S R m g w z hm
    have h0 : flatten (fun i => g⁻¹ • radialMap (T i : Amb n) (w i)) = 0 := by
      funext p
      simp [flatten, hrw]
    rw [h0, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h.symm
  have hPr : projectionMatrix T *ᵥ r = 0 := by
    unfold r
    rw [projectionMatrix_action]
    funext p
    have h : tangL (T p.1 : Amb n) (g⁻¹ • radialMap (T p.1 : Amb n) (v p.1)) = 0 := by
      rw [map_smul, tangL_radial, smul_zero]
    exact congrArg (fun a : Amb n => a.ofLp p.2) h
  set G := extendedCov T (R z) Q with hGdef
  have hG : G.PosDef := extendedCov_posDef T (R z) Q γ hγ hγ₁ hQ
  have hGr : G *ᵥ r = r := by
    unfold G extendedCov
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hPr,
      Matrix.mulVec_zero, zero_add, sub_zero]
  have hinv : G⁻¹ *ᵥ r = r := by
    conv_lhs => rw [← hGr]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hyr : y ⬝ᵥ r = 0 := by
    rw [← hPy, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, (projectionMatrix_hermitian T).eq, hPr,
      zero_dotProduct]
  have hry : r ⬝ᵥ (G⁻¹ *ᵥ y) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hG.inv.isHermitian.eq, hinv,
      dotProduct_comm, hyr]
  have hrr : r ⬝ᵥ r = ∑ i, (g⁻¹ * inner ℝ (T i : Amb n) (v i)) ^ 2 := by
    unfold dotProduct r flatten
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ‖g⁻¹ • radialMap (T i : Amb n) (v i)‖ ^ 2 =
        (g⁻¹ * inner ℝ (T i : Amb n) (v i)) ^ 2 := by
      change ‖g⁻¹ • (inner ℝ (T i : Amb n) (v i) • (T i : Amb n))‖ ^ 2 = _
      rw [smul_smul, norm_smul, norm_eq_of_mem_sphere (T i), mul_one, Real.norm_eq_abs, sq_abs]
    rw [← h, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  have hE : movingExponent T S (R z) (m z) g Q v =
      movingExponent T S (R z) (m z) g Q w +
        -(1 / 2 : ℝ) * ∑ i, (g⁻¹ * inner ℝ (T i : Amb n) (v i)) ^ 2 := by
    change -(1 / 2 : ℝ) * (Real.log G.det + standardizedField T S R m g v z ⬝ᵥ
        (G⁻¹ *ᵥ standardizedField T S R m g v z)) =
      -(1 / 2 : ℝ) * (Real.log G.det + y ⬝ᵥ (G⁻¹ *ᵥ y)) + _
    rw [hy, Matrix.mulVec_add, hinv, add_dotProduct, dotProduct_add, dotProduct_add, hyr, hry, hrr]
    ring
  have hJ : |(fderiv ℝ (transportField T S (R z)) v).det| =
      |(fderiv ℝ (transportField T S (R z)) w).det| := by
    rw [transportField_abs_det T S (R z) v hv, transportField_abs_det T S (R z) w hwv]
    simp only [hww]
  rw [movingWeight, movingWeight, hE, Real.exp_add, hJ]
  ring

/-- The inverse moving frame written with the matrix exponential. -/
private theorem frameRotation_symm_matrix {n : ℕ} {ι : Type} {j : ℕ}
    (A : Fin j → ι → Skew n) (z : Fin j → ℝ) (x : ι) (w : Amb n) :
    (frameRotation A z x).symm w = Matrix.toEuclideanLin (NormedSpace.exp
      (-∑ i, z i • (A i x : Matrix (Fin n) (Fin n) ℝ))) w := by
  have h := congrArg (fun L : SpinEnd n => L w) (inverseFrame_eq_exp A x z)
  change (frameRotation A z x).symm w = _ at h
  rw [h, frameGenerator_apply]
  have hm : -(∑ i, z i • matrixEnd n (A i x)) =
      matrixEnd n (-∑ i, z i • (A i x : Matrix (Fin n) (Fin n) ℝ)) := by
    simp only [map_neg, map_sum, map_smul]
  rw [hm, ← matrixEnd_exp]
  exact matrixEnd_apply _ _

/-- The coordinate of the field, turned back, is the turned back tangent sample. -/
private theorem field_coordinate {n : ℕ} (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (m z : Amb n)
    (g : ℝ) (hm : inner ℝ (R (T : Amb n)) m = 0) :
    tang (T : Amb n) (R.symm (m + g • z)) =
      R.symm (m + g • tang (rotatedSphere R T : Amb n) z) := by
  have h (w : Amb n) : tang (T : Amb n) (R.symm w) = R.symm (tang (R (T : Amb n)) w) := by
    have hi : inner ℝ (T : Amb n) (R.symm w) = inner ℝ (R (T : Amb n)) w := by
      rw [← R.inner_map_map, R.apply_symm_apply]
    simp only [tang, map_sub, map_smul, R.symm_apply_apply, hi]
  rw [h]
  congr 1
  change tang (R (T : Amb n)) (m + g • z) = m + g • tang (R (T : Amb n)) z
  simp only [tang, inner_add_right, inner_smul_right, hm, zero_add]
  module

/-- The moving weight is measurable in the field. -/
private theorem movingWeight_measurable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : ι → Sph n) (S : Finset ι) {j : ℕ} (R : (Fin j → ℝ) → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : (Fin j → ℝ) → ι → Amb n) (g : ℝ) (Q : Matrix ι ι ℝ) (z : Fin j → ℝ) :
    Measurable (fun v => movingWeight T S R m g Q v z) := by
  have ht : Measurable (transportField T S (R z)) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ S
    · simp only [transportField, hi, ite_true, heldCoordinate]
      have hs : Measurable (fun v : ι → Amb n => (chartSpin (T i) (v i) : Amb n)) :=
        measurable_subtype_coe.comp ((chartSpin_measurable (T i)).comp (measurable_pi_apply i))
      exact ((tangL (T i : Amb n)).continuous.measurable.comp
        ((R z i).symm.continuous.measurable.comp hs)).add
        ((radialMap (T i : Amb n)).continuous.measurable.comp (measurable_pi_apply i))
    · simp only [transportField, hi, ite_false]
      exact measurable_pi_apply i
  have hJ : Measurable (fun v => |(fderiv ℝ (transportField T S (R z)) v).det|) :=
    continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _))
  have hE : Measurable (fun v => movingExponent T S (R z) (m z) g Q v) := by
    unfold movingExponent
    have h' (i : ι) : Measurable (fun v => transportField T S (R z) v i) :=
      (measurable_pi_apply i).comp ht
    have hf : Measurable (fun v => flatten (fun i =>
        g⁻¹ • (transportField T S (R z) v i - frameMean (R z) (m z) i))) := by
      have hc : Continuous (fun x : ι → Amb n =>
          flatten (fun i => g⁻¹ • (x i - frameMean (R z) (m z) i))) := by
        refine continuous_pi fun p => (continuous_apply p.2).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp ?_)
        fun_prop
      exact hc.measurable.comp ht
    have hq : Measurable (fun y : AmbientIndex ι n → ℝ =>
        y ⬝ᵥ ((extendedCov T (R z) Q)⁻¹ *ᵥ y)) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    exact (measurable_const.add (hq.comp hf)).const_mul _
  exact (Real.measurable_exp.comp hE).mul hJ

theorem DensityBoundPrinted.proof : DensityBoundPrinted.Stmt := by
  intro n Cl hn hCl
  obtain ⟨a, F, hF, hweight⟩ := uniform_weight_budget n
  apply diskSteps_enlarge (combined_inputs LargeStep.proof n Cl hn hCl)
    (fun m => max 16 (a * (m + 4))) (fun _ K => max K ((Nat.factorial 8 : ℝ) * F K))
    (fun m K _ => le_max_left _ _)
  intro 𝕜 _ G G' _ _ X m K r δ κ hK hReg hInputs
  obtain ⟨⟨hN, hg, hu, huu', hu'u, hp, hscale, hsmall, hcap₀, hcap, hcov⟩, hCentre⟩ := hInputs
  intro B μ η I₀ I V hI₀ hI hGood j hj A hA q₀ D π N ξ
  have hu' : 0 < X.u' := hu.trans_le huu'
  have hbig : 1 ≤ X.big := hN.big
  obtain ⟨hC, hCl'⟩ := principal_covariance X B μ I hI K hK (hcov B μ).2
  let b := stepMean X B μ η I V A
  let Q := marginalCov X B μ I hI
  let T := stepPoles X I V
  let S := heldSites I₀ I
  let R := stepFrames X I A
  have hKinv : 0 < K⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hK)
  have hKinv' : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hM (i : I) : LiftFlatScore.JetAt 8 (fun z => b z i) 0
      (9 ^ (8 : ℕ) * K * X.big ^ m * X.u) := by
    have h := hGood i i.property
    let s : StepState n G G' := ⟨B, μ, V, X.withFixed B μ V η⟩
    have hμ := (hCentre s (X.T.blockOf X.g X.T' i) h.1 h.2).1 i (hI i.property) rfl
    have hM := withFixed_mean_pointJet X B μ V η i j hj A
      (C := K * X.big ^ m * X.u) (by positivity) hu'.le hA hμ
    simpa only [b, stepMean, mul_assoc] using hM
  have hmSmooth : ContDiffAt ℝ (8 : ℕ) b 0 := by
    rw [contDiffAt_pi]
    exact fun i => (hM i).smooth
  have hR (i : I) : ContDiffAt ℝ (8 : ℕ)
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0 := by
    simp_rw [R, stepFrames, inverseFrame_eq_exp]
    have hExp : ContDiff ℝ (8 : ℕ) (NormedSpace.exp : ObsJets.SpinEnd n → ObsJets.SpinEnd n) :=
      contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
    exact (hExp.comp ((frameGenerator A (X.T.blockOf X.g X.T' i)).contDiff.neg)).contDiffAt
  have hR₀ (i : I) : R 0 i = LinearIsometryEquiv.refl ℝ (Amb n) := stepFrames_zero X I A i
  have hQ' : Q.PosDef := by
    have h : (K⁻¹ • (1 : Matrix I I ℝ)).PosDef := Matrix.PosDef.one.smul hKinv
    convert h.add_posSemidef hCl' using 1
    abel
  have hNear : ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ i ∈ S,
      ‖R z i (T i : Amb n) - T i‖ < 1 / 8 := by
    apply (Filter.eventually_all_finset S).mpr
    intro i _
    have hc : Continuous (fun z => R z i (T i : Amb n) - T i) :=
      (frameRotation_smooth A _ _ (r := 0)).continuous.sub continuous_const
    have h0 : ‖R 0 i (T i : Amb n) - T i‖ < 1 / 8 := by
      rw [hR₀]
      norm_num
    exact hc.continuousAt.norm.eventually_lt continuousAt_const h0
  let c := gaussianScale (Fintype.card (AmbientIndex I n)) X.eps
  have hc : 0 < c := gaussianScale_pos _ hg
  let ρ := fun (z : Fin j → ℝ) (v : I → Amb n) => c * movingWeight T S R b X.eps Q v z
  have hρ₀ (z : Fin j → ℝ) (v : I → Amb n) : 0 ≤ ρ z v :=
    mul_nonneg hc.le (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hD : D = transportDomain T S := by
    ext v
    exact ⟨fun h i hi => h i (Finset.mem_filter.mp hi).2,
      fun h i hi => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
  have hInt : ∀ᶠ z in nhds (0 : Fin j → ℝ), IntegrableOn (ρ z) (transportDomain T S) := by
    obtain ⟨M, β, hMc, hβ, hLog⟩ := moving_log_dom 8 T S R b X.eps hg Q K⁻¹ hKinv hKinv' hCl'
      hR₀ hR hmSmooth
    have hEq := movingWeight_log_uniform T S R b X.eps Q 0 hR₀ (fun i => (hR i).continuousAt)
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.mp (hLog.and hEq)
    have hDo : IsOpen (transportDomain T S) := transportDomain_open T S
    let ν : Measure (transportDomain T S) := volume.comap Subtype.val
    let e := MeasurableEmbedding.subtype_coe hDo.measurableSet
    have hI' : Integrable (fun v : transportDomain T S =>
        Real.exp (-(β / 2) * ‖(v : I → Amb n)‖ ^ 2)) ν := by
      change Integrable ((fun v : I → Amb n => Real.exp (-(β / 2) * ‖v‖ ^ 2)) ∘ Subtype.val) ν
      apply (e.integrable_map_iff).mp
      rw [map_comap_subtype_coe hDo.measurableSet]
      exact (integrable_ambient_gauss (ι := I) (n := n) (β / 2) (by positivity)).restrict
    obtain ⟨L, hL, hDom⟩ := gaussian_jet_majorant ν 8 (Metric.ball (0 : Fin j → ℝ) d)
      (fun _ _ => (1 : ℝ)) (fun z v => movingExponent T S (R z) (b z) X.eps Q v +
        chartLogWeight T S R v z)
      (fun v => ‖(v : I → Amb n)‖ ^ 2) β M 1 hβ hMc zero_le_one hI' (fun _ => sq_nonneg _)
      (fun z _ v => ⟨contDiffAt_const, fun k _ => by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hk)]
          simp⟩)
      (fun z hz v => (hd' (Metric.mem_ball.mp hz)).1 v v.property)
    filter_upwards [Metric.ball_mem_nhds (0 : Fin j → ℝ) hd] with z hz
    have hv (v : transportDomain T S) : movingWeight T S R b X.eps Q v z =
        Real.exp (movingExponent T S (R z) (b z) X.eps Q v + chartLogWeight T S R v z) :=
      (hd' (Metric.mem_ball.mp hz)).2 v v.property
    have hn0 := fun v => (hDom z hz v).2 0 (Nat.zero_le _)
    have hp : Measurable (fun v : transportDomain T S => movingWeight T S R b X.eps Q v z) := by
      have hs : ContDiffOn ℝ 2 (transportField T S (R z)) (transportDomain T S) :=
        fun v hv => (transportField_smooth_along T S (fun _ : I → Amb n => R z)
          (fun _ => contDiffAt_const) contDiffAt_id hv).contDiffWithinAt
      have hc' := hs.continuousOn.domRestrict
      have hj' := (hs.continuousOn_fderiv_of_isOpen hDo (by norm_num)).domRestrict
      have hJ : Continuous (fun v : transportDomain T S =>
          |(fderiv ℝ (transportField T S (R z)) v).det|) :=
        (ContinuousLinearMap.continuous_det.comp hj').abs
      have hE : Continuous (fun v : transportDomain T S =>
          movingExponent T S (R z) (b z) X.eps Q v) := by
        unfold movingExponent
        have hc'' (i : I) : Continuous (fun v : transportDomain T S =>
            transportField T S (R z) v i) := (continuous_apply i).comp hc'
        unfold flatten dotProduct Matrix.mulVec
        fun_prop
      exact ((Real.continuous_exp.comp hE).mul hJ).measurable
    have hb : Integrable (fun v : transportDomain T S => movingWeight T S R b X.eps Q v z) ν := by
      refine hL.mono' hp.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
      have h := hn0 v
      rw [norm_iteratedFDeriv_zero, smul_eq_mul, mul_one, ← hv] at h
      exact h
    change Integrable (fun v => c * movingWeight T S R b X.eps Q v z)
      (volume.restrict (transportDomain T S))
    refine Integrable.const_mul ?_ c
    rw [← map_comap_subtype_coe hDo.measurableSet]
    exact (e.integrable_map_iff).mpr hb
  have hfac (z : Fin j → ℝ) (v : I → Amb n) (hv : v ∈ D) : ρ z v = ρ z (π v) * N v := by
    change c * movingWeight T S R b X.eps Q v z = c * movingWeight T S R b X.eps Q (π v) z * N v
    rw [movingWeight_tangent T S R b X.eps Q K⁻¹ hKinv hKinv' hCl' z
      (stepMean_tangent X B μ η I V A z) v (hD ▸ hv), mul_assoc]
    rfl
  have hDm : MeasurableSet D := hD ▸ (transportDomain_open T S).measurableSet
  have hρm (z : Fin j → ℝ) : Measurable (ρ z) :=
    (movingWeight_measurable T S R b X.eps Q z).const_mul c
  suffices h : (∀ᶠ z in nhds (0 : Fin j → ℝ), IntegrableOn (ρ z) D ∧
        ∀ Ψ : Config G n → ({x : I // (x : G) ∉ I₀} → Amb n) → 𝕜,
          Measurable (Function.uncurry Ψ) → (∃ C, ∀ q y, ‖Ψ q y‖ ≤ C) →
          (∀ y, DependsOn (fun q => Ψ q y) ((I ∪ X.fixed B μ : Finset G) : Set G)) →
          (∀ q y, Ψ q y ≠ 0 → ∀ x ∈ I₀,
            X.turnSq (rotateSpins A z V) q x ≤ (3 * X.Kc * X.u) ^ 2) →
          ∫ Z, Ψ (X.sample B μ (rotateSpins A z V) η Z) (ξ z Z) ∂X.noise n B μ =
            ∫ v in D, ρ z v •
              Ψ (X.moveInput (I₀ ∪ X.fixed B μ) A z (q₀ v)) (fun x => π v x.1)) ∧
      ∀ v ∈ D, ContDiffAt ℝ 8 (fun z => ρ z v) 0 ∧
        ‖iteratedFDeriv ℝ j (fun z => ρ z v) 0 (fun i => Pi.single i 1)‖ ≤
          max K ((Nat.factorial 8 : ℝ) * F K) * (X.big + I.card) ^ max 16 (a * (m + 4)) *
            (1 + ∑ x : I, ‖X.eps⁻¹ • (tang (X.parent V x : Amb n) (v x) -
              X.mu ⟨B, μ, V, X.withFixed B μ V η⟩ x)‖ ^ 2) ^ max 16 (a * (m + 4)) * ρ 0 v by
    refine ⟨ρ, hρ₀, hρm, ?_, fun v hv => ?_⟩
    · filter_upwards [h.1] with z hz
      refine ⟨hz.1.congr_fun (hfac z) hDm, fun Ψ hΨ hb hdep hcap => ?_⟩
      rw [hz.2 Ψ hΨ hb hdep hcap]
      exact setIntegral_congr_fun hDm fun v hv => by rw [hfac z v hv]
    · have hπ (x : I) : tang (X.parent V x : Amb n) (π v x) = π v x :=
        tangL_idem (X.parent V x) (v x)
      have hπv : π v ∈ D := fun x hx => by rw [hπ]; exact hv x hx
      have h2 := h.2 (π v) hπv
      simp only [hπ] at h2
      exact h2
  refine ⟨?_, fun v hv => ?_⟩
  · filter_upwards [hNear, hInt] with z hz hzI
    refine ⟨hD ▸ hzI, fun Ψ hΨ _ hdep hΨcap => ?_⟩
    let Φ : Config I n → (I → Amb n) → 𝕜 := fun q w =>
      Ψ (restrictedInput X B μ I (rotateSpins A z V) η q)
        (fun x => tang (T x.1 : Amb n) (w x.1))
    have hr : Measurable (fun q : Config I n =>
        restrictedInput X B μ I (rotateSpins A z V) η q) := by
      apply Measurable.of_eval
      intro x
      by_cases hx : x ∈ I
      · simp only [restrictedInput, dite_eq_left hx]
        exact measurable_pi_apply (⟨x, hx⟩ : I)
      · simp [restrictedInput, hx]
    have hΦ : Measurable (Function.uncurry Φ) := by
      refine hΨ.comp ((hr.comp measurable_fst).prodMk ?_)
      apply Measurable.of_eval
      intro x
      exact (tangL (T x.1 : Amb n)).continuous.measurable.comp
        ((measurable_pi_apply x.1).comp measurable_snd)
    have hcapΦ (q : Config I n) (w : I → Amb n) (hq : Φ q w ≠ 0) :=
      stepTest_cap X B μ η I₀ I V A (fun V' q' => if V' = rotateSpins A z V then
          Ψ q' (fun x => tang (T x.1 : Amb n) (w x.1)) else 0) hI₀ (fun V' q' h x hx => by
        by_cases hV : V' = rotateSpins A z V
        · subst hV
          exact hΨcap q' _ (by simpa using h) x hx
        · simp [hV] at h) hcap₀ hcap z q (by simpa [stepTest, Φ] using hq)
    have hinv (q : Config I n) (w w' : I → Amb n)
        (h : ∀ i ∉ S, tangL (T i : Amb n) (w i) = tangL (T i : Amb n) (w' i)) :
        Φ q w = Φ q w' := by
      refine congrArg (Ψ _) (funext fun x => h x.1 fun hx => x.2 ?_)
      exact (Finset.mem_filter.mp hx).2
    have hleft : (∫ Z, Ψ (X.sample B μ (rotateSpins A z V) η Z) (ξ z Z) ∂X.noise n B μ) =
        ∫ Z, Φ (movedSample T (R z) (b z) X.eps Z)
          (fun i => (R z i).symm (b z i + X.eps • unflatten Z i))
          ∂gaussianCoords 0 (componentwise n Q) := by
      have hm : Measurable (fun Z : AmbientIndex I n → ℝ =>
          Φ (movedSample T (R z) (b z) X.eps Z)
            (fun i => (R z i).symm (b z i + X.eps • unflatten Z i))) := by
        have h1 : Measurable (fun Z : AmbientIndex I n → ℝ =>
            movedSample T (R z) (b z) X.eps Z) := by
          apply Measurable.of_eval
          intro i
          apply (chartSpin_measurable _).comp
          unfold unflatten
          fun_prop
        have h2 : Measurable (fun (Z : AmbientIndex I n → ℝ) (i : I) =>
            (R z i).symm (b z i + X.eps • unflatten Z i)) := by
          apply Measurable.of_eval
          intro i
          refine (R z i).symm.continuous.measurable.comp ?_
          unfold unflatten
          fun_prop
        exact Measurable.comp hΦ (Measurable.prodMk h1 h2)
      rw [← marginalCoords_law X B μ I hI hC,
        integral_map (marginalCoords_measurable X B μ I hI).aemeasurable hm.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
      dsimp only [Φ]
      rw [movedSample_restrict X B μ η I V A hI z Z]
      have h1 : (fun x : {x : I // (x : G) ∉ I₀} => tang (T x.1 : Amb n)
          ((R z x.1).symm (b z x.1 + X.eps • unflatten (marginalCoords X B μ I hI Z) x.1))) =
          ξ z Z := by
        funext x
        rw [field_coordinate _ _ _ _ _ (stepMean_tangent X B μ η I V A z x.1),
          stepPoles_rotated]
        exact frameRotation_symm_matrix A z _ _
      have h2 := restrictedInput_depends X B μ I (rotateSpins A z V) η
        (fun q => Ψ q (ξ z Z)) (hdep _) Z
      rw [h1]
      exact h2
    rw [hleft, mixed_gaussian_integral_coords T S (R z) (b z) X.eps hg Q hQ' K⁻¹ hKinv hKinv'
      hCl' hz Φ hΦ hinv hcapΦ, ← integral_smul, hD]
    refine setIntegral_congr_fun (transportDomain_open T S).measurableSet fun v _ => ?_
    have hh := stepTest_held X B μ η I₀ I V A (fun _ q => Ψ q (fun x => π v x.1)) hI
      (fun _ => hdep _) z v
    change c • ((Real.exp _ * _) • Φ (heldRead T S (R z) v) v) =
        (c * movingWeight T S R b X.eps Q v z) • _
    change stepTest X B μ η I V A (fun _ q => Ψ q (fun x => π v x.1)) z
      (heldRead T S (R z) v) = _ at hh
    change c • ((Real.exp _ * _) • stepTest X B μ η I V A (fun _ q => Ψ q (fun x => π v x.1)) z
      (heldRead T S (R z) v)) = _
    rw [hh]
    simp only [movingWeight, mul_smul]
    rfl
  · have hv' : v ∈ transportDomain T S := hD ▸ hv
    obtain ⟨J, hJ, hJb⟩ := inverse_frame_budget n
    obtain ⟨Cw, pw, Dw, _, _, hrel⟩ := movingWeight_relative n 8 J (zero_le_one.trans hJ)
    have hRj (i : I) := hJb A (X.T.blockOf X.g X.T' i) X.u' hu'.le hsmall hj
      (fun k => hA k (X.T.blockOf X.g X.T' i))
    have hsm : ContDiffAt ℝ (8 : ℕ) (movingWeight T S R b X.eps Q v) 0 :=
      (hrel T S R b X.eps hg Q v 0 K (8 * J * X.u') (9 ^ (8 : ℕ) * K * X.big ^ m * X.u) K⁻¹ hK
        (by positivity) (by positivity) hKinv hKinv' hCl' (fun i j => (hcov B μ).1 i j) hv' hR₀
        (fun i => (hRj i).1) (fun i => (hRj i).2) hM (stepMean_tangent X B μ η I V A)).1
    refine ⟨contDiffAt_const.mul hsm, ?_⟩
    have hw : jetNorm 8 (movingWeight T S R b X.eps Q v) 0 ≤
        F K * (X.big + I.card) ^ (a * (m + 4)) * movingWeight T S R b X.eps Q v 0 *
          (1 + ∑ i, (flatten (standardizedCoordinate T S R b X.eps v 0) i) ^ 2) ^ 16 :=
      hweight X I S T (X.T.blockOf X.g X.T') j hj A b Q m K hK hbig
      (zero_le_one.trans hp) hg hu.le hu'.le hsmall hscale hu'u hA hCl'
      (fun i j => (hcov B μ).1 i j) hM (stepMean_tangent X B μ η I V A) v hv'
    have hY : (1 + ∑ i, (flatten (standardizedCoordinate T S R b X.eps v 0) i) ^ 2) =
        1 + ∑ x : I, ‖X.eps⁻¹ • (tang (X.parent V x : Amb n) (v x) -
          X.mu ⟨B, μ, V, X.withFixed B μ V η⟩ x)‖ ^ 2 := by
      rw [base_coordinate_moment X B μ η I₀ I V A X.eps hg v hv']
      have h0 : rotateSpins A 0 V = V := by
        funext y
        apply Subtype.ext
        exact (frameRotation_spin A 0 V y).symm.trans (frameRotation_zero A y _)
      rw [Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [projectionMatrix_action]
      simp only [Real.norm_eq_abs, sq_abs]
      simp only [flatten, stepMean, h0, Pi.smul_apply, Pi.sub_apply, WithLp.ofLp_smul,
        WithLp.ofLp_sub, stepPoles]
    rw [hY] at hw
    have hjet : ‖iteratedFDeriv ℝ j (movingWeight T S R b X.eps Q v) 0
        (fun i => Pi.single i 1)‖ ≤
          (Nat.factorial 8 : ℝ) * jetNorm 8 (movingWeight T S R b X.eps Q v) 0 := by
      have h1 : ∏ i : Fin j, ‖(Pi.single i 1 : Fin j → ℝ)‖ = 1 := by simp [Pi.norm_single]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [h1, mul_one]
      exact ChartEstimates.derivativeLeJet hj _ _
    change ‖iteratedFDeriv ℝ j (fun z => c • movingWeight T S R b X.eps Q v z) 0
      (fun i => Pi.single i 1)‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hsm.of_le (by exact_mod_cast hj)),
      _root_.smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
    have hW : 1 ≤ X.big + I.card := by linarith [Nat.cast_nonneg (α := ℝ) I.card]
    let Y := 1 + ∑ x : I, ‖X.eps⁻¹ • (tang (X.parent V x : Amb n) (v x) -
      X.mu ⟨B, μ, V, X.withFixed B μ V η⟩ x)‖ ^ 2
    have hY1 : 1 ≤ Y := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hp₀ : 0 ≤ movingWeight T S R b X.eps Q v 0 :=
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have hFK : 0 ≤ F K := hF K hK
    calc
      _ ≤ c * ((Nat.factorial 8 : ℝ) * (F K * (X.big + I.card) ^ (a * (m + 4)) *
            movingWeight T S R b X.eps Q v 0 * Y ^ 16)) :=
        mul_le_mul_of_nonneg_left (hjet.trans (mul_le_mul_of_nonneg_left hw (by positivity))) hc.le
      _ = ((Nat.factorial 8 : ℝ) * F K) * (X.big + I.card) ^ (a * (m + 4)) * Y ^ 16 *
            (c * movingWeight T S R b X.eps Q v 0) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc.le hp₀)
        exact mul_le_mul (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hW (le_max_right _ _))
          (pow_nonneg (zero_le_one.trans hW) _)
          ((zero_le_one.trans hK).trans (le_max_left _ _)))
          (pow_le_pow_right₀ hY1 (le_max_left _ _))
          (pow_nonneg (zero_le_one.trans hY1) _)
          (mul_nonneg ((zero_le_one.trans hK).trans (le_max_left _ _))
            (pow_nonneg (zero_le_one.trans hW) _))

end SigmaModel
