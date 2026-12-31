module

public import SigmaModel.Proofs.Lift.GaussianCompare.PointwiseJets
public import SigmaModel.Proofs.Lift.GaussianCompare.Root
public import SigmaModel.Statements.Lift.GaussianBounds
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Jets of the angle integrands for the two Gaussian comparisons

For LiftGaussianCompare and LiftGaussianVectorCompare, L3958–L3967 and L4478. The sample is
held fixed during differentiation, and all sample dependence is bounded by a fixed moment.
-/

public section

open MeasureTheory Set
open scoped Matrix.Norms.Elementwise NNReal RealInnerProductSpace

namespace SigmaModel.LiftGaussianCompareAnalysis

noncomputable section

open ContinuousLinearMap (fst snd)

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

abbrev GaussianSpace (I : Type) := EuclideanSpace ℝ I
abbrev GaussianOperator (I : Type) := GaussianSpace I →L[ℝ] GaussianSpace I
abbrev ChartParams (I Y : Type) := (Y → ℝ) × (I → ℝ)
abbrev AngleParams (I Y : Type) := (GaussianOperator I × (I → ℝ)) × ChartParams I Y

/-- Coordinate matrices as operators on the counting Euclidean space. -/
@[expose] def matrixOperator : (I → I → ℝ) →L[ℝ] GaussianOperator I :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := I)).toAlgEquiv.toLinearEquiv.toLinearMap
    |>.toContinuousLinearMap

theorem matrixOperator_apply (P : Matrix I I ℝ) :
    matrixOperator P = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := I) P := by
  unfold matrixOperator
  rfl

omit [DecidableEq I] in
private theorem norm_euclidean_le_sum (x : GaussianSpace I) : ‖x‖ ≤ ∑ i, ‖x.ofLp i‖ := by
  let b := EuclideanSpace.basisFun I ℝ
  have h := norm_sum_le Finset.univ (fun i => inner ℝ (b i) x • b i)
  rw [b.sum_repr' x] at h
  simpa only [norm_smul, b, EuclideanSpace.basisFun_inner,
    (EuclideanSpace.basisFun I ℝ).orthonormal.norm_eq_one, mul_one] using h

theorem matrixOperator_norm_le :
    ‖matrixOperator (I := I)‖ ≤ ((Fintype.card I : ℝ) ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro P
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine (norm_euclidean_le_sum (matrixOperator P x)).trans ?_
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, ‖P‖ * ‖x‖ := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun j _ =>
        (norm_mul_le _ _).trans
          (mul_le_mul (show ‖P i j‖ ≤ ‖P‖ from
            (norm_le_pi_norm (P i) j).trans (norm_le_pi_norm P i)) (PiLp.norm_apply_le x j)
            (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [pow_two, mul_assoc]

open scoped Matrix.Norms.L2Operator in
theorem matrixOperator_spectrum {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) {P : Matrix I I ℝ}
    (hP : Bg.MatrixInSpectralInterval c C P) :
    ‖matrixOperator P‖ ≤ C ∧ ‖1 - C⁻¹ • matrixOperator P‖ ≤ 1 - c / C := by
  have hC := hc.trans_le hcC
  have h := Bg.InverseSqrtEstimates.norm_shifted_le hc hcC hP
  have he := Bg.InverseSqrtEstimates.eigenvalue_bounds hP
  simp only [matrixOperator_apply]
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := I)
  change ‖L P‖ ≤ C ∧ ‖1 - C⁻¹ • L P‖ ≤ 1 - c / C
  refine ⟨?_, ?_⟩
  · rw [Matrix.l2_opNorm_toEuclideanCLM, hP.1.spectral_theorem]
    exact Bg.InverseSqrtEstimates.norm_conj_diagonal_le _ _ hC.le fun i => by
      change |hP.1.eigenvalues i| ≤ C
      rw [abs_of_nonneg (hc.le.trans (he i).1)]
      exact (he i).2
  · rw [← map_one L, ← map_smul L, ← map_sub L, Matrix.l2_opNorm_toEuclideanCLM]
    exact h

theorem factorJets {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type} [Fintype I] [Nonempty I] (A : GaussianOperator I),
      ‖A‖ ≤ C → ‖1 - C⁻¹ • A‖ ≤ 1 - c / C → JetAt r (covarianceFactor C) A K := by
  let ρ : ℝ≥0 := ⟨1 - c / C, sub_nonneg.mpr ((div_le_one (hc.trans_le hcC)).2 hcC)⟩
  have hρ : ρ < 1 := sub_lt_self _ (div_pos hc (hc.trans_le hcC))
  obtain ⟨K, hK, h⟩ := boundedScalarSeriesJets ρ hρ r
  let D : ℝ := 2 + C + ‖C⁻¹‖ * (1 + C)
  have hC := hc.trans_le hcC
  have hD : 1 ≤ D := by
    change 1 ≤ 2 + C + ‖C⁻¹‖ * (1 + C)
    exact (by linarith : (1 : ℝ) ≤ 2 + C).trans
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (by linarith)))
  let R : ℝ := r.factorial * K * D ^ r
  refine ⟨1 + ‖(√C)⁻¹‖ * (r.factorial * ((r + 1) * max 1 C * ((r + 1) * R))),
    by dsimp [R]; positivity, ?_⟩
  intro I _ _ A hA hshift
  let B := fun T : GaussianOperator I => 1 - C⁻¹ • T
  let p := FormalMultilinearSeries.ofScalars (GaussianOperator I) Bg.invSqrtCoeff
  have hcoef (k : ℕ) : ‖Bg.invSqrtCoeff k‖ ≤ 1 := by
    obtain ⟨hpos, hle⟩ := Bg.InverseSqrtPolynomial.proof.1 k
    rwa [Real.norm_of_nonneg hpos.le]
  obtain ⟨hp, hpK⟩ := h Bg.invSqrtCoeff hcoef (B A) hshift
  have hr' : (r : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hjet : JetAt r p.sum (B A) K := by
    unfold JetAt
    exact ⟨hp.of_le hr', hpK⟩
  have hid : JetAt r (fun T : GaussianOperator I => T) A (max 1 C) := by
    apply JetAt.linear (ContinuousLinearMap.id ℝ (GaussianOperator I))
    · exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
    · exact hA.trans (le_max_right _ _)
  have hB : JetAt r B A D := by
    refine ((JetAt.const (x := A) (1 : GaussianOperator I)).sub
      (hid.smul C⁻¹)).mono ?_
    rw [norm_one]
    have hm : max 1 C ≤ 1 + C := max_le (by linarith [hc.trans_le hcC]) (by linarith)
    calc
      _ ≤ 1 + ‖C⁻¹‖ * (1 + C) := add_le_add_right
        (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) 1
      _ ≤ D := by unfold D; gcongr; linarith
  have hsum : JetAt r (p.sum ∘ B) A R := by
    simpa [R, max_eq_right hD] using hB.comp hjet
  let L := ContinuousLinearMap.compL ℝ (GaussianSpace I) (GaussianSpace I) (GaussianSpace I)
  change JetAt r (fun x => (√C)⁻¹ • L x (p.sum (B x))) A _
  refine ((hid.bilinear L hsum).smul (√C)⁻¹).mono ?_
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)
  have hmul : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_compL_le ..
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmul (by positivity))
    (mul_nonneg (by positivity) (by dsimp [R]; positivity))

/-- The Gaussian sample obtained by applying the covariance factor to a standard sample. -/
@[expose] def angleNoise (C : ℝ) (ξ : GaussianSpace I) (A : GaussianOperator I) : I → ℝ :=
  (covarianceFactor C A ξ).ofLp

private def sampleMap (ξ : GaussianSpace I) : GaussianOperator I →L[ℝ] (I → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap.toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℝ (GaussianSpace I) ξ)

omit [DecidableEq I] in
theorem sampleMap_contDiffAt {r : ℕ} {ξ : GaussianSpace I} {A : GaussianOperator I} :
    ContDiffAt ℝ r (fun B : GaussianOperator I => (B ξ).ofLp) A :=
  (sampleMap ξ).contDiff.contDiffAt

omit [DecidableEq I] in
private theorem sampleMap_norm (ξ : GaussianSpace I) : ‖sampleMap ξ‖ ≤ ‖ξ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro A
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖ξ‖ * ‖A‖)).2
  intro i
  exact (PiLp.norm_apply_le (A ξ) i).trans (by
    rw [mul_comm]; exact A.le_opNorm ξ)

/-- Scalar angle integrand before an optional angle weight is inserted. -/
@[expose] def angleTest (C : ℝ) (f : ChartParams I Y → ℝ) (i : I) (θ : ℝ) (ξ : GaussianSpace I)
    (a : AngleParams I Y) : ℝ :=
  let x := angleNoise C ξ a.1.1
  x i * f (a.2.1, Bg.gaussianAngle a.1.2 a.2.2 x θ)


omit [DecidableEq I] in
private theorem coordinateNorm (i : I) :
    ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using norm_le_pi_norm x i

theorem angleTestJets {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (r d : ℕ) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty I],
    ∀ (f : ChartParams I Y → ℝ) (i : I) (θ : ℝ) (ξ : GaussianSpace I)
      (a : AngleParams I Y) (T : ℝ), 1 ≤ T →
      ‖a.1.1‖ ≤ C → ‖1 - C⁻¹ • a.1.1‖ ≤ 1 - c / C →
      ‖a.1.2‖ ≤ T → ‖a.2‖ ≤ T →
      (∀ z : I → ℝ, JetAt r f (a.2.1, z) (T * (1 + ‖z‖) ^ d)) →
      JetAt r (angleTest C f i θ ξ) a (K * T ^ e * (1 + ‖ξ‖) ^ e) := by
  obtain ⟨K, hK, hfact⟩ := factorJets hc hcC r
  let A₀ := 4 + K
  let e := d + r + 2
  let K₀ : ℝ := (r.factorial : ℝ) ^ 2 * (r + 1) ^ 2 * 2 ^ d * A₀ ^ e
  refine ⟨K₀, e, by dsimp [K₀, A₀]; positivity, ?_⟩
  intro I Y _ _ _ _ f i θ ξ a T hT hA hshift hm hp hf
  let R := A₀ * T * (1 + ‖ξ‖)
  have hR : 1 ≤ R := by
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le _ hT
      dsimp [A₀]
      linarith
    · exact le_add_of_nonneg_right (norm_nonneg _) 
  have hT0 := zero_le_one.trans hT
  have hA₀ : 1 ≤ A₀ := by dsimp [A₀]; linarith
  have hRT : T ≤ R := by
    calc
      T ≤ A₀ * T := by simpa using mul_le_mul_of_nonneg_right hA₀ hT0
      _ ≤ R := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hA₀) hT0)
        (le_add_of_nonneg_right (norm_nonneg _))
  let Aproj : AngleParams I Y →L[ℝ] GaussianOperator I := (fst ℝ _ _).comp (fst ℝ _ _)
  let mproj : AngleParams I Y →L[ℝ] (I → ℝ) := (snd ℝ _ _).comp (fst ℝ _ _)
  let wproj : AngleParams I Y →L[ℝ] (Y → ℝ) := (fst ℝ _ _).comp (snd ℝ _ _)
  let zproj : AngleParams I Y →L[ℝ] (I → ℝ) := (snd ℝ _ _).comp (snd ℝ _ _)
  have ha : ‖Aproj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖x.1.1‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact (norm_fst_le x.1).trans (norm_fst_le x)
  have hmp : JetAt r mproj a T := by
    refine JetAt.linear mproj (?_ : ‖mproj‖ ≤ T) hm
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_) hT
    intro x
    change ‖x.1.2‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact (norm_snd_le x.1).trans (norm_fst_le x)
  have hwp : JetAt r wproj a T := by
    refine JetAt.linear wproj (?_ : ‖wproj‖ ≤ T) ((norm_fst_le a.2).trans hp)
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_) hT
    intro x
    change ‖x.2.1‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact (norm_fst_le x.2).trans (norm_snd_le x)
  have hzp : JetAt r zproj a T := by
    refine JetAt.linear zproj (?_ : ‖zproj‖ ≤ T) ((norm_snd_le a.2).trans hp)
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_) hT
    intro x
    change ‖x.2.2‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact (norm_snd_le x.2).trans (norm_snd_le x)
  let noise : AngleParams I Y → I → ℝ := fun b => angleNoise C ξ b.1.1
  have hnoise : JetAt r noise a (‖ξ‖ * K) := by
    have h := ((hfact a.1.1 hA hshift).linearRight Aproj ha).linearLeft (sampleMap ξ)
    exact h.mono (mul_le_mul_of_nonneg_right (sampleMap_norm ξ) hK.le)
  have hnoiseR : ‖ξ‖ * K ≤ R := by
    have hK' : K ≤ A₀ * T := by
      calc
        K ≤ A₀ := by dsimp [A₀]; linarith
        _ ≤ A₀ * T := le_mul_of_one_le_right (zero_le_one.trans hA₀) hT
    calc
      _ ≤ ‖ξ‖ * (A₀ * T) := mul_le_mul_of_nonneg_left hK' (norm_nonneg _)
      _ ≤ A₀ * T + ‖ξ‖ * (A₀ * T) := le_add_of_nonneg_left
        (mul_nonneg (zero_le_one.trans hA₀) hT0)
      _ = R := by dsimp [R]; ring
  have hcoord : JetAt r (fun b => noise b i) a R := by
    refine (hnoise.linearLeft (ContinuousLinearMap.proj i)).mono ?_
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hK.le)
      (coordinateNorm i)).trans hnoiseR
  let arg := fun b : AngleParams I Y => (b.2.1,
    Bg.gaussianAngle b.1.2 b.2.2 (noise b) θ)
  have harg : JetAt r arg a R := by
    have hcos : ‖Real.cos θ‖ ≤ 1 := by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one θ
    have hsin : ‖Real.sin θ‖ ≤ 1 := by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one θ
    have hangle := (hmp.add (((hzp.sub hmp).smul (Real.cos θ)).mono
      (mul_le_of_le_one_left  (add_nonneg hT0 hT0) hcos))).add ((hnoise.smul (Real.sin θ)).mono
      (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hK.le) hsin))
    refine (hwp.prodMk hangle).mono (max_le hRT ?_)
    calc
      _ = 3 * T + ‖ξ‖ * K := by ring
      _ ≤ A₀ * T + ‖ξ‖ * (A₀ * T) := by
        have hc₀ : 3 ≤ A₀ := by dsimp [A₀]; linarith
        have hc₁ : K ≤ A₀ := by dsimp [A₀]; linarith
        exact add_le_add (mul_le_mul_of_nonneg_right hc₀ hT0)
          (mul_le_mul_of_nonneg_left (hc₁.trans
            (le_mul_of_one_le_right (zero_le_one.trans hA₀) hT)) (norm_nonneg _))
      _ = R := by dsimp [R]; ring
  have hval : ‖(arg a).2‖ ≤ R := (norm_snd_le (arg a)).trans (by simpa using harg.2 0 r.zero_le)
  have hft : JetAt r f (arg a) (R * (2 * R) ^ d) := by
    refine (hf (arg a).2).mono ?_
    have hb : 1 + ‖(arg a).2‖ ≤ 2 * R := by linarith
    exact mul_le_mul hRT (pow_le_pow_left₀ (by positivity) hb d)
      (by positivity) (zero_le_one.trans hR)
  have htest := hcoord.bilinear (ContinuousLinearMap.mul ℝ ℝ) (harg.comp hft)
  refine htest.mono ?_
  rw [max_eq_right hR]
  have hmul := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc
    _ ≤ r.factorial * 1 * ((r + 1) * R *
        ((r + 1) * (r.factorial * (R * (2 * R) ^ d) * R ^ r))) := by
      have hn := zero_le_one.trans hR
      gcongr
    _ = K₀ * T ^ e * (1 + ‖ξ‖) ^ e := by
      dsimp [K₀, e, R]
      simp only [pow_add, mul_pow, pow_succ, pow_zero]
      ring


omit [DecidableEq I] [Fintype Y] in
/-- Continuity of the integrand in the angle and sample with parameters held fixed. -/
theorem angleTest_continuous_sample {C : ℝ} {f : ChartParams I Y → ℝ} (hf : Continuous f)
    (i : I) (a : AngleParams I Y) :
    Continuous (fun q : ℝ × GaussianSpace I => angleTest C f i q.1 q.2 a) := by
  have hx : Continuous (fun q : ℝ × GaussianSpace I => angleNoise C q.2 a.1.1) := by
    exact (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap.toContinuousLinearMap.continuous.comp
      ((covarianceFactor C a.1.1).continuous.comp continuous_snd)
  have hz : Continuous (fun q : ℝ × GaussianSpace I =>
      a.1.2 + Real.cos q.1 • (a.2.2 - a.1.2) +
        Real.sin q.1 • angleNoise C q.2 a.1.1) :=
    (continuous_const.add ((Real.continuous_cos.comp continuous_fst).smul
      continuous_const)).add ((Real.continuous_sin.comp continuous_fst).smul hx)
  exact ((continuous_apply i).comp hx).mul (hf.comp (continuous_const.prodMk hz))

theorem factorSmoothAt {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]
    [CompleteSpace A] {C : ℝ} {a : A} (ha : ‖1 - C⁻¹ • a‖ < 1) (r : ℕ) :
    ContDiffAt ℝ r (covarianceFactor C) a := by
  let ρ := ‖(1 - C⁻¹ • a : A)‖₊
  have hρ : ρ < 1 := ha
  obtain ⟨K, _, hK⟩ := boundedScalarSeriesJets ρ hρ r
  obtain ⟨hs, _⟩ := hK Bg.invSqrtCoeff (fun k => by
    obtain ⟨hpos, hle⟩ := Bg.InverseSqrtPolynomial.proof.1 k
    rwa [Real.norm_of_nonneg hpos.le]) (1 - C⁻¹ • a) le_rfl
  have hr' : (r : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  exact (contDiffAt_id.mul ((hs.of_le hr').comp a
    (contDiffAt_const.sub (contDiffAt_id.const_smul _)))).const_smul _

end

end SigmaModel.LiftGaussianCompareAnalysis





