module

public import SigmaModel.Proofs.Lift.InverseError.Spectral
public import SigmaModel.Proofs.Tools.AngleGrowth.Factor
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Matrix.Order

/-!
# Moderate jets of the sampled polynomial covariance and its precision
L3952–L3967. Bounds use the Euclidean operator norm, with the coordinate
count allowed when passing to or from entrywise norms.
-/

public section

namespace SigmaModel.LiftInverseError

open Bg LiftFlatScore Matrix MeasureTheory ProbabilityTheory
open LiftGaussianCompareAnalysis (boundedScalarSeriesJets GaussianOperator matrixOperator
  matrixOperator_apply matrixOperator_norm_le matrixOperator_spectrum)
open scoped Matrix.Norms.Elementwise NNReal MatrixOrder

noncomputable section

private theorem truncated_series_jet (ρ : ℝ≥0) (hρ : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {A : Type*}
      [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A]
      (N : ℕ) (x : A), ‖x‖₊ ≤ ρ →
      JetAt 2 (fun y => ∑ k ∈ Finset.range (N + 1), invSqrtCoeff k • y ^ k) x K := by
  obtain ⟨K, hK, h⟩ := boundedScalarSeriesJets ρ hρ 2
  refine ⟨K, hK, ?_⟩
  intro A _ _ _ _ N x hx
  let b := fun k => if k < N + 1 then invSqrtCoeff k else 0
  have hb (k : ℕ) : ‖b k‖ ≤ 1 := by
    dsimp [b]
    split
    · rw [abs_of_nonneg (InverseSqrtPolynomial.proof.1 k).1.le]
      exact (InverseSqrtPolynomial.proof.1 k).2
    · simp
  have he : (FormalMultilinearSeries.ofScalars A b).sum =
      fun y => ∑ k ∈ Finset.range (N + 1), invSqrtCoeff k • y ^ k := by
    funext y
    unfold FormalMultilinearSeries.sum
    simp only [FormalMultilinearSeries.ofScalars_apply_eq]
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · exact Finset.sum_congr rfl fun k hk => by simp only [b, ite_eq_left (Finset.mem_range.mp hk)]
    · intro k hk
      simp only [b, ite_eq_right (Finset.mem_range.not.mp hk), zero_smul]
  obtain ⟨hs, hj⟩ := h b hb x hx
  rw [he] at hs hj
  exact ⟨hs.of_le (by simp), hj⟩

/-- A uniform two-jet bound for inversion in a Banach algebra with bounded inverse. -/
theorem inverse_jet_of_unit {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormOneClass A] [Nontrivial A] [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → A} {x : E} {T L : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hf : JetAt 2 f x T) (hunit : IsUnit (f x)) (hinv : ‖Ring.inverse (f x)‖ ≤ L) :
    ∃ K : ℝ, K = 4 * L ^ 3 * T ^ 2 ∧
      JetAt 2 (fun y => Ring.inverse (f y)) x K := by
  let a := Ring.inverse (f x)
  let A₁ := ContinuousLinearMap.mul ℝ A a
  let A₂ := (ContinuousLinearMap.mul ℝ A).flip a
  let g := A₁ ∘ f
  have hA₁ : ‖A₁‖ ≤ L := (ContinuousLinearMap.opNorm_mul_apply_le ℝ A a).trans hinv
  have hA₂ : ‖A₂‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro z
    exact (norm_mul_le z a).trans
      (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left hinv (norm_nonneg _))
  have hg := (hf.map A₁).mono (mul_le_mul_of_nonneg_right hA₁ hf.nonneg)
  have hg1 : g x = 1 := Ring.inverse_mul_cancel _ hunit
  have hjet : JetAt 2 (Ring.inverse : A → A) (1 : A) 2 := by
    have hs := (hasFPowerSeriesOnBall_inverse_one_add ℝ A).comp_sub (1 : A)
    have hs' : HasFPowerSeriesOnBall (Ring.inverse : A → A)
        (alternatingGeometricSeries ℝ A) 1 1 := by
      convert hs using 1
      · funext y
        congr 1
        abel
      · simp
    refine ⟨hs'.analyticAt.contDiffAt, fun r hr => ?_⟩
    apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
    intro v
    rw [hs'.iteratedFDeriv_eq_sum_of_completeSpace]
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin r), ∏ j, ‖v j‖ := by
        refine norm_sum_le_of_le _ fun σ _ => ?_
        refine ((alternatingGeometricSeries ℝ A r).le_opNorm _).trans ?_
        rw [Equiv.prod_comp σ (fun j => ‖v j‖)]
        simpa using mul_le_mul_of_nonneg_right (alternatingGeometricSeries_apply_norm_le ℝ A r)
          (Finset.prod_nonneg fun j _ => norm_nonneg (v j))
      _ = (r.factorial : ℝ) * ∏ j, ‖v j‖ := by simp [Fintype.card_perm]
      _ ≤ _ := by gcongr; exact_mod_cast Nat.factorial_le hr
  have hcomp := hg.comp (hg1.symm ▸ hjet)
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hL hT)] at hcomp
  have hmap := hcomp.map A₂
  refine ⟨_, rfl, (hmap.mono ?_).congr ?_⟩
  · calc
      _ ≤ L * (2 * 2 * (L * T) ^ 2) := by
        norm_num
        gcongr
      _ = _ := by ring
  · have hu : ∀ᶠ y in nhds x, IsUnit (f y) :=
      hf.smooth.continuousAt (Units.isOpen.mem_nhds hunit)
    filter_upwards [hu] with y hy
    change Ring.inverse (f y) = Ring.inverse (a * f y) * a
    rw [Ring.inverse_mul (Or.inr hy), Ring.inverse_mul_cancel_right _ _ hunit.ringInverse]

variable {I : Type} [Fintype I] [DecidableEq I]

private def rootOperator (s C : ℝ) (H : Matrix I I ℝ) : GaussianOperator I :=
  matrixOperator (invSqrtMatrix C ⌈s ^ 2⌉₊ H)

/-- The sampled factor of the polynomial covariance is the unsquared polynomial root. -/
def polynomialSample (s C : ℝ) (H : Matrix I I ℝ) :
    EuclideanSpace ℝ I →L[ℝ] (I → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).toContinuousLinearMap.comp
    (rootOperator s C H)

/-- The sample obtained from the polynomial root has exactly the prescribed covariance. -/
theorem polynomialSample_law {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (s : ℝ) (H : Matrix I I ℝ) (hH : MatrixInSpectralInterval c C H) :
    (stdGaussian (EuclideanSpace ℝ I)).map (polynomialSample s C H) =
      gaussianCoords 0 (liftGaussianCov s C H) := by
  obtain ⟨_, _, _, _, _, h⟩ := InverseSqrtMatrixError.proof c C hc hcC
  have hR := (h I H hH ⌈s ^ 2⌉₊).1
  unfold gaussianCoords multivariateGaussian polynomialSample rootOperator liftGaussianCov
  rw [CFC.sqrt_mul_self _ hR.posSemidef.nonneg, matrixOperator_apply,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]
  rfl

private theorem rootOperator_jet {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (s : ℝ) (H : E → Matrix I I ℝ) (x : E) (T : ℝ), 1 ≤ T →
      MatrixInSpectralInterval c C (H x) → JetAt 2 (matrixOperator ∘ H) x T →
      JetAt 2 (fun y => rootOperator s C (H y)) x (K * T ^ 2) := by
  have hC := hc.trans_le hcC
  let ρ : ℝ≥0 := ⟨1 - c / C, sub_nonneg.mpr ((div_le_one hC).2 hcC)⟩
  have hρ : ρ < 1 := by
    change 1 - c / C < 1
    linarith [div_pos hc hC]
  obtain ⟨K, hK, h⟩ := truncated_series_jet ρ hρ
  refine ⟨(Real.sqrt C)⁻¹ * 2 * K * (1 + C⁻¹) ^ 2, by positivity, ?_⟩
  intro I _ _ _ E _ _ s H x T hT hspec hj
  let X := fun y : E => 1 - C⁻¹ • matrixOperator (H y)
  have hX : JetAt 2 X x ((1 + C⁻¹) * T) := by
    have h := (JetAt.const 2 (1 : GaussianOperator I) x).sub (hj.smul C⁻¹)
    refine h.mono ?_
    rw [norm_one, Real.norm_of_nonneg (by positivity : 0 ≤ C⁻¹)]
    nlinarith
  have hx : ‖X x‖₊ ≤ ρ := by
    exact_mod_cast (matrixOperator_spectrum hc hcC hspec).2
  have h' := h ⌈s ^ 2⌉₊ (X x) hx
  have hh := (hX.comp h').smul (Real.sqrt C)⁻¹
  have he : (fun y => (Real.sqrt C)⁻¹ •
      (∑ k ∈ Finset.range (⌈s ^ 2⌉₊ + 1), invSqrtCoeff k • (X y) ^ k)) =
      (fun y => rootOperator s C (H y)) := by
    funext y
    rw [rootOperator, matrixOperator_apply, invSqrtMatrix, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_pow, map_sub, map_one, map_smul, smul_smul]
    rfl
  rw [← he]
  refine hh.mono ?_
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le (by linarith [inv_pos.mpr hC]) hT),
    Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt C)⁻¹)]
  norm_num
  ring_nf
  exact le_rfl

private def coords : EuclideanSpace ℝ I →L[ℝ] (I → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).toContinuousLinearMap

private def euclidean : (I → ℝ) →L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap

omit [DecidableEq I] in
private theorem coords_norm : ‖coords (I := I)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (PiLp.norm_apply_le x)

omit [DecidableEq I] in
private theorem euclidean_norm : ‖euclidean (I := I)‖ ≤ (Fintype.card I : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := euclidean x
  let b := EuclideanSpace.basisFun I ℝ
  have h := norm_sum_le Finset.univ (fun i => inner ℝ (b i) y • b i)
  rw [b.sum_repr' y] at h
  have h' : ‖y‖ ≤ ∑ i, ‖x i‖ := by
    calc
      _ ≤ ∑ i, ‖y.ofLp i‖ := by
        simpa only [norm_smul, b, EuclideanSpace.basisFun_inner,
          (EuclideanSpace.basisFun I ℝ).orthonormal.norm_eq_one, mul_one] using h
      _ = _ := rfl
  refine h'.trans ?_
  calc
    _ ≤ ∑ _i : I, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
    _ = _ := by simp

omit [DecidableEq I] in
private theorem eval_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} {P : V → GaussianOperator I} {z : V → I → ℝ} {A B : ℝ}
    (hP : JetAt 2 P x A) (hz : JetAt 2 z x B) :
    JetAt 2 (fun y => coords (P y (euclidean (z y)))) x
      (4 * A * (Fintype.card I : ℝ) * B) := by
  let L := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ I) (E := EuclideanSpace ℝ I)).flip
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    exact A.le_opNorm v
  have hz' := (hz.map (euclidean (I := I))).mono
    (mul_le_mul_of_nonneg_right euclidean_norm hz.nonneg)
  refine ((hP.bilinear hz' L).map (coords (I := I))).mono ?_
  calc
    _ ≤ 1 * (2 ^ (2 : ℕ) * 1 * A * ((Fintype.card I : ℝ) * B)) := by
      have ha := hP.nonneg
      have hb := hz.nonneg
      have hcoord : ‖coords (I := I)‖ ≤ 1 := coords_norm
      gcongr
    _ = _ := by ring

omit [DecidableEq I] in
private theorem sample_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} {P : V → GaussianOperator I} {A : ℝ} (hP : JetAt 2 P x A) :
    JetAt 2 (fun y => (coords (I := I)).comp (P y)) x A := by
  let L := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ I) (EuclideanSpace ℝ I) (I → ℝ)
    (coords (I := I))
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    calc
      ‖L A v‖ ≤ ‖coords (I := I)‖ * ‖A v‖ := (coords (I := I)).le_opNorm _
      _ ≤ ‖A‖ * ‖v‖ := ((mul_le_of_le_one_left (norm_nonneg _) coords_norm)).trans
        (A.le_opNorm _)
  exact (hP.map L).mono (mul_le_of_le_one_left hP.nonneg hL)

private theorem square_operator_jet {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} {A : ℝ} {R : V → GaussianOperator I} (hR : JetAt 2 R x A) :
    JetAt 2 (fun y => R y * R y) x (4 * A ^ 2) := by
  let L := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ I) (EuclideanSpace ℝ I)
    (EuclideanSpace ℝ I)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro B
    exact ContinuousLinearMap.opNorm_comp_le A B
  refine (hR.bilinear hR L).mono ?_
  calc
    _ ≤ 2 ^ (2 : ℕ) * 1 * A * A := by
      have hA := hR.nonneg
      gcongr
    _ = _ := by ring

private theorem matrixOperator_inverse {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) : Ring.inverse (matrixOperator A) = matrixOperator (A⁻¹ : Matrix I I ℝ) := by
  simp only [matrixOperator_apply, Matrix.nonsing_inv_eq_ringInverse]
  let φ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := I)).toAlgEquiv
  change Ring.inverse (φ A) = φ (Ring.inverse A)
  by_cases h : IsUnit A
  · obtain ⟨u, rfl⟩ := h
    change Ring.inverse (↑(Units.map φ.toMonoidHom u)) = φ (Ring.inverse ↑u)
    rw [Ring.inverse_unit, Ring.inverse_unit, Units.coe_map_inv]
    rfl
  · rw [Ring.inverse_non_unit _ h, map_zero]
    exact Ring.inverse_non_unit _ (fun hu => h ((isUnit_map_iff φ A).mp hu))

open scoped Matrix.Norms.L2Operator in
private theorem inverse_operator_bound {I : Type} [Fintype I] [DecidableEq I]
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (s : ℝ) (H : Matrix I I ℝ)
    (hH : MatrixInSpectralInterval c C H) :
    ‖Ring.inverse (matrixOperator (liftGaussianCov s C H))‖ ≤ C := by
  rw [matrixOperator_inverse, matrixOperator_apply, Matrix.l2_opNorm_toEuclideanCLM]
  exact covariance_inverse_norm hc hcC H s hH

private theorem moderate_operator_data (c C B : ℝ) (D d : ℕ)
    (hc : 0 < c) (hcC : c ≤ C) (hB : 0 < B) :
    ∃ L : ℝ, ∃ e : ℕ, 1 ≤ L ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
        {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (s : ℝ) (H : E → Matrix I I ℝ) (w : E),
        1 ≤ s → (Fintype.card I : ℝ) ≤ B * s ^ D →
        MatrixInSpectralInterval c C (H w) → JetAt 2 H w (B * s ^ d) →
        let P := fun y => liftGaussianCov s C (H y)
        JetAt 2 (fun y => rootOperator s C (H y)) w (L * s ^ e) ∧
        JetAt 2 (matrixOperator ∘ P) w (L * s ^ e) ∧
        JetAt 2 (fun y => matrixOperator (H y - (P y)⁻¹ : Matrix I I ℝ)) w (L * s ^ e) := by
  obtain ⟨K, hK, hroot⟩ := rootOperator_jet hc hcC
  have hC := hc.trans_le hcC
  obtain ⟨B₀, hB₀eq⟩ : ∃ x : ℝ, x = 1 + B + C := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀eq⟩ : ∃ x : ℝ, x = B₀ ^ 3 := ⟨_, rfl⟩
  let n := d + 2 * D
  obtain ⟨L₀, hL₀eq⟩ : ∃ x : ℝ, x = 1 + K * T₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁eq⟩ : ∃ x : ℝ, x = 4 * L₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂eq⟩ : ∃ x : ℝ, x = 4 * T₀ ^ 3 * L₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨L₃, hL₃eq⟩ : ∃ x : ℝ, x = T₀ + L₂ := ⟨_, rfl⟩
  obtain ⟨L, hLeq⟩ : ∃ x : ℝ, x = L₀ + L₁ + L₃ := ⟨_, rfl⟩
  let e := 11 * n
  have hB₀ : 1 ≤ B₀ := by rw [hB₀eq]; linarith only [hB, hC]
  have hT₀ : 1 ≤ T₀ := by rw [hT₀eq]; exact one_le_pow₀ hB₀
  have hL₀ : 1 ≤ L₀ := by rw [hL₀eq]; exact le_add_of_nonneg_right (mul_nonneg hK.le (sq_nonneg T₀))
  have hL₁ : 1 ≤ L₁ := by rw [hL₁eq]; nlinarith only [one_le_pow₀ (n := 2) hL₀]
  have hL₂ : 0 < L₂ := by rw [hL₂eq]; positivity
  have hL₃ : 0 < L₃ := by
    rw [hL₃eq]
    exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hT₀) hL₂.le
  have hL : 1 ≤ L := by
    rw [hLeq]
    exact hL₀.trans ((le_add_of_nonneg_right (zero_le_one.trans hL₁)).trans
      (le_add_of_nonneg_right hL₃.le))
  refine ⟨L, e, hL, ?_⟩
  intro I _ _ _ E _ _ s H w hs hcard hH hHj P
  have hT : 1 ≤ T₀ * s ^ n := one_le_mul_of_one_le_of_one_le hT₀ (one_le_pow₀ hs)
  have hHop := (hHj.map (matrixOperator (I := I))).mono
    (mul_le_mul_of_nonneg_right matrixOperator_norm_le hHj.nonneg)
  have hh : JetAt 2 (matrixOperator ∘ H) w (T₀ * s ^ n) := by
    refine hHop.mono ?_
    calc
      _ ≤ (B * s ^ D) ^ 2 * (B * s ^ d) := by gcongr
      _ = B ^ 3 * s ^ n := by dsimp [n]; rw [pow_add, pow_mul]; ring
      _ ≤ _ := by
        have hB' : B ≤ B₀ := by rw [hB₀eq]; linarith only [hC]
        rw [hT₀eq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le hB' _) (by positivity)
  have hroot' := hroot s H w _ hT hH hh
  have hRJ : JetAt 2 (fun y => rootOperator s C (H y)) w (L₀ * s ^ (2 * n)) := by
    refine hroot'.mono ?_
    calc
      _ = (K * T₀ ^ 2) * s ^ (2 * n) := by
        rw [mul_pow, show 2 * n = n * 2 by omega, pow_mul, mul_assoc]
      _ ≤ _ := by
        rw [hL₀eq]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hPj : JetAt 2 (matrixOperator ∘ P) w (L₁ * s ^ (4 * n)) := by
    have h := square_operator_jet hRJ
    have he : (fun y => rootOperator s C (H y) * rootOperator s C (H y)) = matrixOperator ∘ P := by
      funext y
      change matrixOperator (invSqrtMatrix C ⌈s ^ 2⌉₊ (H y)) *
        matrixOperator (invSqrtMatrix C ⌈s ^ 2⌉₊ (H y)) = matrixOperator (P y)
      simp only [matrixOperator_apply, P, liftGaussianCov, map_mul]
    rw [← he]
    refine h.mono ?_
    rw [hL₁eq, mul_pow, ← pow_mul s (2 * n) 2, show (2 * n) * 2 = 4 * n by omega, mul_assoc]
  have hP := (LiftGaussian.proof c C hc hcC (H w) s hH).1
  have hU : IsUnit (matrixOperator (P w)) := by
    rw [matrixOperator_apply]
    exact hP.isUnit.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := I)).toAlgEquiv.toMonoidHom
  have hInv : ‖Ring.inverse (matrixOperator (P w))‖ ≤ T₀ * s ^ n := by
    have hC' : C ≤ B₀ := by rw [hB₀eq]; linarith only [hB]
    refine (inverse_operator_bound hc hcC s (H w) hH).trans ?_
    rw [hT₀eq]
    exact hC'.trans ((le_self_pow₀ hB₀ (by decide : (3 : ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs)))
  obtain ⟨Kinv, hKinv, hinv⟩
     := inverse_jet_of_unit
    (one_le_mul_of_one_le_of_one_le hL₁ (one_le_pow₀ hs)) hT hPj hU hInv
  have hInvj : JetAt 2 (fun y => matrixOperator ((P y)⁻¹ : Matrix I I ℝ)) w
      (L₂ * s ^ (11 * n)) := by
    refine (hinv.mono ?_).congr
      (Filter.Eventually.of_forall fun y => (matrixOperator_inverse (P y)).symm)
    rw [hKinv, hL₂eq]
    rw [mul_pow, mul_pow, ← pow_mul s n 3, ← pow_mul s (4 * n) 2,
      show 11 * n = n * 3 + 4 * n * 2 by omega, pow_add]
    exact le_of_eq (by ring)
  have hQj : JetAt 2 (fun y => matrixOperator (H y - (P y)⁻¹ : Matrix I I ℝ)) w
      (L₃ * s ^ (11 * n)) := by
    have h := hh.sub hInvj
    have he : (fun y => matrixOperator (H y - (P y)⁻¹ : Matrix I I ℝ)) =
        fun y => (matrixOperator ∘ H) y - matrixOperator ((P y)⁻¹ : Matrix I I ℝ) := by
      funext y
      change matrixOperator (H y - (P y)⁻¹ : Matrix I I ℝ) =
        matrixOperator (H y) - matrixOperator ((P y)⁻¹ : Matrix I I ℝ)
      exact map_sub (matrixOperator (I := I)) (H y) ((P y)⁻¹ : Matrix I I ℝ)
    rw [he]
    refine h.mono ?_
    rw [hL₃eq, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega))
      (zero_le_one.trans hT₀)) le_rfl
  refine ⟨hRJ.mono ?_, hPj.mono ?_, hQj.mono ?_⟩
  · have hL' : L₀ ≤ L := by
      rw [hLeq]
      exact (le_add_of_nonneg_right (zero_le_one.trans hL₁)).trans (le_add_of_nonneg_right hL₃.le)
    have he : 2 * n ≤ e := by dsimp [e]; omega
    gcongr
  · have hL' : L₁ ≤ L := by
      rw [hLeq]
      exact (le_add_of_nonneg_left (zero_le_one.trans hL₀)).trans (le_add_of_nonneg_right hL₃.le)
    have he : 4 * n ≤ e := by dsimp [e]; omega
    gcongr
  · have hL' : L₃ ≤ L := by
      rw [hLeq]
      exact le_add_of_nonneg_left (add_nonneg (zero_le_one.trans hL₀) (zero_le_one.trans hL₁))
    exact mul_le_mul_of_nonneg_right hL' (by positivity)

/-- Polynomial bounds on the mean, sample factor and precision offset, uniform in
the parameter dimension and the degree of the inverse-root polynomial. -/
theorem moderate_param_data (c C B : ℝ) (D d : ℕ)
    (hc : 0 < c) (hcC : c ≤ C) (hB : 0 < B) :
    ∃ L : ℝ, ∃ e : ℕ, 1 ≤ L ∧ B ≤ L ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
        {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (s : ℝ) (H : E → Matrix I I ℝ) (linear : E → I → ℝ) (w : E),
        1 ≤ s → (Fintype.card I : ℝ) ≤ B * s ^ D →
        MatrixInSpectralInterval c C (H w) →
        JetAt 2 H w (B * s ^ d) → JetAt 2 linear w (B * s ^ d) →
        let P := fun y => liftGaussianCov s C (H y)
        let m := fun y => liftGaussianMean (P y) (linear y)
        let R := fun y => polynomialSample s C (H y)
        JetAt 2 m w (L * s ^ e) ∧ JetAt 2 R w (L * s ^ e) ∧
        ∀ (z : I → ℝ) (i : I),
          JetAt 2 (fun p : E × (I → ℝ) => ((H p.1 - (P p.1)⁻¹) *ᵥ p.2) i)
            (w, z) (L * s ^ e * (1 + ‖z‖)) := by
  obtain ⟨K, n, hK, hOp⟩ := moderate_operator_data c C B D d hc hcC hB
  let L := 1 + B + K + 4 * K * B ^ 2 + 4 * K * B
  let e := n + D + d
  have hK₀ : 0 ≤ K := by linarith
  have h₁ : 0 ≤ 4 * K * B ^ 2 := by positivity
  have h₂ : 0 ≤ 4 * K * B := by positivity
  have hL : B ≤ L := by dsimp only [L]; linarith only [hK, h₁, h₂]
  have hL' : 1 ≤ L := by dsimp only [L]; linarith only [hK, hB, h₁, h₂]
  refine ⟨L, e, hL', hL, ?_⟩
  intro I _ _ _ E _ _ s H linear w hs hcard hH hHj hlin P m RF
  obtain ⟨hRJ, hPj, hQj⟩ := hOp s H w hs hcard hH hHj
  have hm' := eval_jet hPj hlin
  have hmj : JetAt 2 m w (4 * K * B ^ 2 * s ^ (n + D + d)) := by
    have hmEq : m = fun y => -(coords (matrixOperator (P y) (euclidean (linear y)))) := by
      funext y
      rfl
    rw [hmEq]
    have hh := hm'.smul (-1)
    simp only [neg_one_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul] at hh
    refine hh.mono ?_
    calc
      _ ≤ 4 * (K * s ^ n) * (B * s ^ D) * (B * s ^ d) := by gcongr
      _ = _ := by simp only [pow_add]; ring
  refine ⟨hmj.mono ?_, (sample_jet hRJ).mono ?_, ?_⟩
  · apply mul_le_mul _ _ (by positivity) (by positivity)
    · dsimp only [L]; linarith only [hK, hB, h₁, h₂]
    · exact pow_le_pow_right₀ hs (by dsimp [e]; omega)
  · apply mul_le_mul _ _ (by positivity) (by positivity)
    · dsimp [L]; linarith
    · exact pow_le_pow_right₀ hs (by dsimp [e]; omega)
  · intro z i
    let Fst := ContinuousLinearMap.fst ℝ E (I → ℝ)
    let Snd := ContinuousLinearMap.snd ℝ E (I → ℝ)
    have hQ := JetAt.affine Fst 0 (by simpa [Fst] using hQj :
      JetAt 2 (fun y => matrixOperator (H y - (P y)⁻¹ : Matrix I I ℝ)) (0 + Fst (w,z)) _)
    rw [max_eq_left (ContinuousLinearMap.norm_fst_le ..), one_pow, mul_one] at hQ
    have hZ : JetAt 2 Snd (w,z) (1 + ‖z‖) := by
      -- The value of the projection is z; its derivatives have norm at most one.
      refine ⟨Snd.contDiff.contDiffAt, fun j hj => ?_⟩
      cases j with
      | zero => simp [Snd]
      | succ j =>
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (⇑Snd) = fun _ => Snd from
          funext fun y => Snd.fderiv]
        cases j with
        | zero =>
          rw [norm_iteratedFDeriv_zero]
          exact (ContinuousLinearMap.norm_snd_le ..).trans (by linarith [norm_nonneg z])
        | succ j => simp [iteratedFDeriv_succ_const]; positivity
    have h := eval_jet (show JetAt 2 (fun y : E × (I → ℝ) =>
      matrixOperator (H y.1 - (P y.1)⁻¹ : Matrix I I ℝ)) (w,z) _ from by simpa [Fst] using hQ) hZ
    let L' : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hL' : ‖L'‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by simpa [L'] using norm_le_pi_norm x i)
    refine (h.map L').mono ?_
    calc
      _ ≤ 1 * (4 * (K * s ^ n) * (B * s ^ D) * (1 + ‖z‖)) := by gcongr
      _ = 4 * K * B * s ^ (n + D) * (1 + ‖z‖) := by rw [pow_add]; ring
      _ ≤ _ := by
        have hL : 4 * K * B ≤ L := by dsimp only [L]; linarith only [hK, hB, h₁]
        have he : n + D ≤ e := by dsimp [e]; omega
        gcongr

end

end SigmaModel.LiftInverseError




