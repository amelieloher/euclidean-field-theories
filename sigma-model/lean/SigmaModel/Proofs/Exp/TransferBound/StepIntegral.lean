module

public import SigmaModel.Proofs.Exp.TransferBound.StepMajorant
public import SigmaModel.Proofs.Exp.TransferBound.MovingIntegral
public import SigmaModel.Proofs.Exp.TransferBound.TestOrbit

/-!
# Local integrated relative bound (DensityTransferBound, L1487–L1491, L1507–L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates MeasureTheory Matrix Bg Filter Classical ObsJets
open scoped Matrix Topology

local notation "PointJet" => LiftFlatScore.JetAt

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (B : Finset G') (μ : Finset (Mark G G'))
  (η : Config (X.fixed B μ) n) (I₀ I : Finset G) (V : Config G' n)
  {j : ℕ} (A : Fin j → G' → Skew n)

open Classical in
@[expose] def baseTest (Ψ : Config G' n → Config G n → 𝕜)
    (z : Fin j → ℝ) (w : AmbientIndex I n → ℝ) : 𝕜 :=
  stepTest X B μ η I V A Ψ z
    (heldRead (stepPoles X I V) (heldSites I₀ I) (stepFrames X I A z) (unflatten w))

theorem baseTest_measurable (Ψ : Config G' n → Config G n → 𝕜)
    (hΨ : Measurable (fun p : Config G' n × Config G n => Ψ p.1 p.2)) (z : Fin j → ℝ) :
    Measurable (baseTest X B μ η I₀ I V A Ψ z) := by
  exact (stepTest_measurable X B μ η I V A Ψ hΨ z).comp
    ((heldRead_measurable _ _ _).comp unflatten_preserves_volume.measurable)

omit [AddCommGroup G] in
theorem heldRead_projection (T : I → Sph n) (S : Finset I)
    (R : I → Amb n ≃ₗᵢ[ℝ] Amb n) (w : AmbientIndex I n → ℝ) :
    heldRead T S R (unflatten (projectionMatrix T *ᵥ w)) =
      heldRead T S R (unflatten w) := by
  classical
  funext i
  by_cases hi : i ∈ S
  · simp only [heldRead, hi, ite_true]
    rw [← flatten_unflatten w, projectionMatrix_action, unflatten_flatten, unflatten_flatten]
    exact chartSpin_congr_proj _ (tangL_idem _ _)
  · simpa only [heldRead, hi, ite_false] using congrFun (rotateRead_projection T R w) i

theorem baseTest_projection (Ψ : Config G' n → Config G n → 𝕜)
    (z : Fin j → ℝ) (w : AmbientIndex I n → ℝ) :
    baseTest X B μ η I₀ I V A Ψ z (projectionMatrix (stepPoles X I V) *ᵥ w) =
      baseTest X B μ η I₀ I V A Ψ z w := by
  unfold baseTest
  rw [heldRead_projection]

/-- Test jets at a projected reference sample retain the pointwise original majorant. -/
theorem baseTest_jet (r : ℕ) (hr : r ≤ 8) (hj : j ≤ r)
    (hI : I ⊆ X.free B μ) (Ψ : Config G' n → Config G n → 𝕜)
    (hdep : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G))
    (Z : X.free B μ × Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C) (hu : 0 ≤ X.u')
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (hs : ∀ q k (D : Fin k → G' → Skew n), ContDiffAt ℝ r
      (fun z => Ψ (rotateSpins D z V) (X.moveInput (I₀ ∪ X.fixed B μ) D z q)) 0)
    (hb : ∀ k ≤ r, ∀ D : Fin k → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => Ψ (rotateSpins D z V)
        (X.moveInput (I₀ ∪ X.fixed B μ) D z (X.sample B μ V η Z))) 0
          (fun i => Pi.single i 1)‖ ≤ C) :
    jetNorm r (fun z => baseTest X B μ η I₀ I V A Ψ z
      (stepProjected X B μ η I V A hI Z)) 0 ≤ 9 ^ (9 : ℕ) * C := by
  let q := X.sample B μ V η Z
  have he (z : Fin j → ℝ) :
      baseTest X B μ η I₀ I V A Ψ z (stepProjected X B μ η I V A hI Z) =
        Ψ (rotateSpins A z V) (X.moveInput (I₀ ∪ X.fixed B μ) A z q) := by
    rw [baseTest, stepTest_held X B μ η I₀ I V A Ψ hI hdep,
      stepProjected_read X B μ η I V A hI Z]
    apply hdep
    intro x hx
    change x ∈ I ∪ X.fixed B μ at hx
    have he' : restrictedInput X B μ I V η (fun i : I => q i) x = q x := by
      by_cases hi : x ∈ I
      · simp [restrictedInput, hi]
      · have hf := (Finset.mem_union.mp hx).resolve_left hi
        have hfree : x ∉ X.free B μ :=
          fun h => Finset.disjoint_left.mp (fixed_free_disjoint X B μ) hf h
        simp [restrictedInput, hi, q, StepOn.sample, hfree]
    unfold StepOn.moveInput
    split
    · exact he'
    · apply Subtype.ext
      rw [rotateSpins_ambient, rotateSpins_ambient]
      congr 1
      exact congrArg Subtype.val he'
  simp_rw [he]
  let f : (G' → Skew n) → 𝕜 := fun W =>
    Ψ (fun y => skewRot (W y) (V y)) (fun x =>
      if x ∈ I₀ ∪ X.fixed B μ then q x else
        skewRot (W (X.T.blockOf X.g X.T' x)) (q x))
  have hf (k : ℕ) (D : Fin k → G' → Skew n) :
      fieldPullback f D = fun z => Ψ (rotateSpins D z V)
        (X.moveInput (I₀ ∪ X.fixed B μ) D z q) := by
    funext z
    rfl
  rw [← hf]
  have hjet : PointJet r (fieldPullback f A) 0 (9 ^ (8 : ℕ) * C) := by
    refine ⟨by rw [hf]; exact hs q j A, fun k hk => ?_⟩
    have hsm : ContDiffAt ℝ k (fieldPullback f A) 0 := by
      rw [hf]
      exact (hs q j A).of_le (by exact_mod_cast hk)
    refine (fieldPullback_norm f A hu hC hA hsm
      (fun D hD => by rw [hf]; exact hb k hk D hD)).trans ?_
    have hj' : (1 + j : ℝ) ≤ 9 := by exact_mod_cast Nat.add_le_add_left (hj.trans hr) 1
    calc
      _ ≤ C * 9 ^ k := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hj' _) hC
      _ ≤ C * 9 ^ (8 : ℕ) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (hk.trans hr)) hC
      _ = _ := mul_comm _ _
  refine (factorial_jet_le hjet).trans ?_
  have hr' : (r + 1 : ℝ) ≤ 9 := by exact_mod_cast Nat.add_le_add_right hr 1
  rw [show (9 : ℝ) ^ (9 : ℕ) = 9 * 9 ^ (8 : ℕ) by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_right hr' (by positivity)

/-- The moment at a base transported coordinate is the moment on its projected field. -/
theorem base_coordinate_moment (g : ℝ) (_hg : 0 < g)
    (v : I → Amb n) (hv : v ∈ transportDomain (stepPoles X I V) (heldSites I₀ I)) :
    flatten (standardizedCoordinate (stepPoles X I V) (heldSites I₀ I)
      (stepFrames X I A) (stepMean X B μ η I V A) g v 0) =
      g⁻¹ • (projectionMatrix (stepPoles X I V) *ᵥ flatten v -
        flatten (stepMean X B μ η I V A 0)) := by
  classical
  have hR : stepFrames X I A 0 = fun _ => LinearIsometryEquiv.refl ℝ (Amb n) :=
    funext (stepFrames_zero X I A)
  rw [projectionMatrix_action, ← stepMean_base_projected X B μ η I V A, projectionMatrix_action]
  unfold standardizedCoordinate
  rw [hR, transportField_refl _ _ _ hv]
  funext i
  change (g⁻¹ • tangL (stepPoles X I V i.1 : Amb n) (v i.1 - _)).ofLp i.2 = _
  rw [map_sub]
  rfl

/-- Local integration estimate with an already established relative density constant. -/
theorem step_relative_integral (r m : ℕ) (hr : r ≤ 8) (hj : j ≤ r) (hm : 16 ≤ m)
    (hI₀ : I₀ ⊆ I) (hI : I ⊆ X.free B μ) (hg : 0 < X.eps) (hu : 0 < X.u')
    (hsmall₀ : 0 ≤ 3 * X.Kc * X.u) (hsmall : 3 * X.Kc * X.u ≤ 1 / 8)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hC : (X.matC B μ).PosSemidef)
    (hCl : (marginalCov X B μ I hI - γ • (1 : Matrix I I ℝ)).PosSemidef)
    (hmSmooth : ContDiffAt ℝ r (stepMean X B μ η I V A) 0)
    (hR : ∀ i : I, ContDiffAt ℝ r
      (fun z => (stepFrames X I A z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (Ψ : Config G' n → Config G n → 𝕜) (Φ : (X.free B μ × Fin n → ℝ) → ℝ)
    (Good : Config G' n → Prop) (hGood₀ : Good V)
    (hGood : ∀ᶠ z in nhds (0 : Fin j → ℝ), Good (rotateSpins A z V))
    (hdepV : ∀ q, DependsOn (fun V' => Ψ V' q) (B : Set G'))
    (hdepq : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G))
    (hMeas : Measurable (fun p : Config G' n × Config G n => Ψ p.1 p.2))
    (hCap : ∀ V' q, Ψ V' q ≠ 0 → ∀ x ∈ I₀, X.turnSq V' q x ≤ (3 * X.Kc * X.u) ^ 2)
    (hs : ∀ V', Good V' → ∀ q k (D : Fin k → G' → Skew n),
      ContDiffAt ℝ r (fun z => Ψ (rotateSpins D z V')
        (X.moveInput (I₀ ∪ X.fixed B μ) D z q)) 0)
    (hb : ∃ C, ∀ V', Good V' → ∀ q, ∀ k ≤ r, ∀ D : Fin k → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => Ψ (rotateSpins D z V')
        (X.moveInput (I₀ ∪ X.fixed B μ) D z q)) 0 (fun i => Pi.single i 1)‖ ≤ C)
    (hΦ : ∀ Z, ∀ k ≤ r, ∀ D : Fin k → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => Ψ (rotateSpins D z V)
        (X.moveInput (I₀ ∪ X.fixed B μ) D z (X.sample B μ V η Z))) 0
        (fun i => Pi.single i 1)‖ ≤ Φ Z)
    (hIΦ : Integrable (fun Z => Φ Z * (1 + ∑ x : X.free B μ, if x.1 ∈ I then
      ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖ ^ 2 else 0) ^ m)
        (X.noise n B μ))
    (L : ℝ) (hL : 0 ≤ L)
    (hWeight : ∀ v ∈ transportDomain (stepPoles X I V) (heldSites I₀ I),
      let T := stepPoles X I V
      let S := heldSites I₀ I
      let R := stepFrames X I A
      let b := stepMean X B μ η I V A
      let p := movingWeight T S R b X.eps (marginalCov X B μ I hI) v
      jetNorm r p 0 ≤ L * p 0 *
        (1 + ∑ i, (flatten (standardizedCoordinate T S R b X.eps v 0) i) ^ 2) ^ 16) :
    ‖iteratedFDeriv ℝ j (fun z =>
      ∫ Z, Ψ (rotateSpins A z V) (X.sample B μ (rotateSpins A z V) η Z)
        ∂X.noise n B μ) 0 (fun i => Pi.single i 1)‖ ≤
      (Nat.factorial 8 : ℝ) * 9 ^ (9 : ℕ) * L *
        ∫ Z, Φ Z * (1 + ∑ x : X.free B μ, if x.1 ∈ I then
          ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖ ^ 2 else 0) ^ m
          ∂X.noise n B μ := by
  let T := stepPoles X I V
  let S := heldSites I₀ I
  let R := stepFrames X I A
  let b := stepMean X B μ η I V A
  let C := marginalCov X B μ I hI
  let p := movingWeight T S R b X.eps C
  let f := baseTest X B μ η I₀ I V A Ψ
  let P := projectionMatrix T
  let Q := stepProjected X B μ η I V A hI
  let Y := fun Z : X.free B μ × Fin n → ℝ => ∑ x : X.free B μ, if x.1 ∈ I then
    ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖ ^ 2 else 0
  let H := fun w : AmbientIndex I n → ℝ => jetNorm r (f · w) 0 *
    (1 + ∑ i, (X.eps⁻¹ • (w - flatten (b 0))) i ^ 2) ^ m
  have hΦ₀ (Z : X.free B μ × Fin n → ℝ) : 0 ≤ Φ Z :=
    (norm_nonneg _).trans (hΦ Z 0 (Nat.zero_le r) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i))
  obtain ⟨K,hK⟩ := hb
  have hK₀ : 0 ≤ K :=
    (norm_nonneg _).trans (hK V hGood₀ (X.withFixed B μ V η) 0 (Nat.zero_le r)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))
  obtain ⟨M,hM,hF⟩ := local_test_jets X B μ I₀ I Ψ V Good r j A hu hGood
    hdepV hdepq hs K hK₀ hK
  let F := fun z (v : I → Amb n) => stepTest X B μ η I V A Ψ z (heldRead T S (R z) v)
  have hF' : ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ v, PointJet r (F · v) z M := by
    filter_upwards [hF] with z hz v
    have he (t : Fin j → ℝ) := stepTest_held X B μ η I₀ I V A Ψ hI hdepq t v
    exact (hz _).congr (Filter.Eventually.of_forall fun t => he t)
  have hf' : ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ w, PointJet r (f · w) z M :=
    hF'.mono fun z hz w => hz (unflatten w)
  have hH : AEStronglyMeasurable H ((X.noise n B μ).map Q) := by
    obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hf'
    let U := Metric.ball (0 : Fin j → ℝ) δ
    have hU : IsOpen U := Metric.isOpen_ball
    have h0 : 0 ∈ U := Metric.mem_ball_self hδ
    have hj := jetNorm_aestronglyMeasurable ((X.noise n B μ).map Q) r f hU h0
      (fun t _ => (baseTest_measurable X B μ η I₀ I V A Ψ hMeas t).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w t ht =>
        (hδ' (Metric.mem_ball.mp ht) w).smooth.contDiffWithinAt)
    exact hj.mul (show Measurable (fun w : AmbientIndex I n → ℝ =>
      (1 + ∑ i, (X.eps⁻¹ • (w - flatten (b 0))) i ^ 2) ^ m) from by fun_prop).aestronglyMeasurable
  have hH₀ (w : AmbientIndex I n → ℝ) : 0 ≤ H w :=
    mul_nonneg (JetNormNonneg.proof r (f · w) 0) (by positivity)
  have hMaj (Z : X.free B μ × Fin n → ℝ) :
      H (Q Z) ≤ 9 ^ (9 : ℕ) * (Φ Z * (1 + Y Z) ^ m) := by
    dsimp only [H, Q]
    rw [stepProjected_moment X B μ η I V A hI hg]
    calc
      _ ≤ (9 ^ (9 : ℕ) * Φ Z) * (1 + Y Z) ^ m :=
        mul_le_mul_of_nonneg_right
          (baseTest_jet X B μ η I₀ I V A r hr hj hI Ψ hdepq Z (Φ Z) (hΦ₀ Z) hu.le hA
            (hs V hGood₀) (hΦ Z)) (by positivity)
      _ = _ := by ring
  obtain ⟨hInt,hIntBound⟩ := base_majorant (X.noise n B μ) T S R b X.eps hg C γ hγ hγ₁
    hCl (stepFrames_zero X I A) Q (stepProjected_measurable X B μ η I V A hI)
    (stepProjected_law X B μ η I V A hI hC) H hH hH₀ _
    (hIΦ.const_mul (9 ^ (9 : ℕ))) (Filter.Eventually.of_forall hMaj)
  let E := fun v : I → Amb n => L * (p v 0 * H (P *ᵥ flatten v))
  have hE : Integrable E (volume.restrict (transportDomain T S)) := hInt.const_mul L
  have hBase (v : I → Amb n) (hv : v ∈ transportDomain T S) :
      jetNorm r (p v) 0 * jetNorm r (F · v) 0 ≤ E v := by
    have hwt := hWeight v hv
    have hMoment := base_coordinate_moment X B μ η I₀ I V A X.eps hg v hv
    dsimp only at hwt
    rw [hMoment] at hwt
    have he : (F · v) = fun t => f t (P *ᵥ flatten v) := by
      funext t
      dsimp only [f, P, T]
      rw [baseTest_projection]
      simp only [F, baseTest, unflatten_flatten, T, S, R]
    rw [he]
    dsimp only [E, H]
    have hN := JetNormNonneg.proof r (f · (P *ᵥ flatten v)) 0
    have hpow : 1 ≤ 1 + ∑ i : AmbientIndex I n,
        (X.eps⁻¹ • (P *ᵥ flatten v - flatten (b 0))) i ^ 2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hp₀ : 0 ≤ p v 0 := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    calc
      _ ≤ (L * p v 0 *
          (1 + ∑ i : AmbientIndex I n,
            (X.eps⁻¹ • (P *ᵥ flatten v - flatten (b 0))) i ^ 2) ^ 16) *
          jetNorm r (f · (P *ᵥ flatten v)) 0 :=
        mul_le_mul_of_nonneg_right hwt hN
      _ ≤ L * p v 0 *
          (1 + ∑ i : AmbientIndex I n,
            (X.eps⁻¹ • (P *ᵥ flatten v - flatten (b 0))) i ^ 2) ^ m *
          jetNorm r (f · (P *ᵥ flatten v)) 0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hpow hm) (mul_nonneg hL hp₀)) hN
      _ = _ := by ring
  have hC' : C.PosDef := by
    have h : (γ • (1 : Matrix I I ℝ)).PosDef := Matrix.PosDef.one.smul hγ
    convert h.add_posSemidef hCl using 1
    abel
  have hNear : ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ i ∈ S,
      ‖R z i (T i : Amb n) - T i‖ < 1 / 8 := by
    apply (eventually_all_finset S).mpr
    intro i _
    have hc : Continuous (fun z => R z i (T i : Amb n) - T i) :=
      (frameRotation_smooth A _ _ (r := 0)).continuous.sub continuous_const
    have h0 : ‖R 0 i (T i : Amb n) - T i‖ < 1 / 8 := by
      dsimp [R]
      rw [stepFrames_zero]
      norm_num
    exact hc.continuousAt.norm.eventually_lt continuousAt_const h0
  have h := moving_integral_derivative r T S R b X.eps hg C γ hγ hγ₁ hC' hCl
    (stepFrames_zero X I A) hR hmSmooth hNear
    (stepTest X B μ η I V A Ψ) (stepTest_measurable X B μ η I V A Ψ hMeas)
    (stepTest_cap X B μ η I₀ I V A Ψ hI₀ hCap hsmall₀ hsmall)
    ⟨M,hM,hF'⟩ E hE hBase j hj
  simp_rw [T, R, b, C, ← step_marginal_integral X B μ η I V A hI hC Ψ hMeas hdepq] at h
  let H' := fun z => ∫ Z, Ψ (rotateSpins A z V) (X.sample B μ (rotateSpins A z V) η Z)
    ∂X.noise n B μ
  let v : Fin j → Fin j → ℝ := fun i => Pi.single i 1
  have hv : ∏ i, ‖v i‖ = 1 := by simp [v, Pi.norm_single]
  have hc := gaussianScale_pos (Fintype.card (AmbientIndex I n)) hg
  have hBound : 0 ≤ ∫ Z, Φ Z * (1 + Y Z) ^ m ∂X.noise n B μ :=
    integral_nonneg fun Z => mul_nonneg (hΦ₀ Z) (by positivity)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j H' 0‖ := by
      simpa only [hv, mul_one] using (iteratedFDeriv ℝ j H' 0).le_opNorm v
    _ ≤ r.factorial * gaussianScale (Fintype.card (AmbientIndex I n)) X.eps *
        ∫ v in transportDomain T S, E v := h
    _ = r.factorial * L * (gaussianScale (Fintype.card (AmbientIndex I n)) X.eps *
        ∫ v in transportDomain T S, p v 0 * H (P *ᵥ flatten v)) := by
      rw [show E = fun v => L * (p v 0 * H (P *ᵥ flatten v)) from rfl, integral_const_mul]
      ring
    _ ≤ r.factorial * L * (9 ^ (9 : ℕ) *
        ∫ Z, Φ Z * (1 + Y Z) ^ m ∂X.noise n B μ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [integral_const_mul] using hIntBound
    _ ≤ _ := by
      have hf : (r.factorial : ℝ) ≤ (Nat.factorial 8 : ℝ) := by
        exact_mod_cast Nat.factorial_le hr
      calc
        _ ≤ (Nat.factorial 8 : ℝ) * L * (9 ^ (9 : ℕ) *
          ∫ Z, Φ Z * (1 + Y Z) ^ m ∂X.noise n B μ) := by gcongr
        _ = _ := by ring

end

end SigmaModel.DensityTransferBound


