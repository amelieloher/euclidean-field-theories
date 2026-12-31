module

public import SigmaModel.Proofs.Lift.GaussianCompare.AngleDifference
public import SigmaModel.Proofs.Lift.GaussianCompare.ClosedJets
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian averaging for the scalar and wedge comparisons

LiftGaussianCompare and LiftGaussianVectorCompare, L3958–L3967 and L4478. Both
covariance laws are pulled back to the same standard Gaussian before averaging the jet bound.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.Elementwise Topology

namespace SigmaModel.LiftGaussianCompareAnalysis

noncomputable section

private def angleVolume : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))

private instance : IsFiniteMeasure angleVolume := by
  constructor
  simp [angleVolume, Real.volume_Ioc]

private def angleNoiseLaw (I : Type) [Fintype I] : Measure (ℝ × GaussianSpace I) :=
  angleVolume.prod (stdGaussian (GaussianSpace I))

private theorem angleMoment (q : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {I : Type} [Fintype I],
      let μ := angleNoiseLaw I
      let b := fun y : ℝ × GaussianSpace I => (1 + ‖y.2‖) ^ q
      Integrable b μ ∧ (∫ y, b y ∂μ) ≤ M * (1 + (Fintype.card I : ℝ)) ^ q := by
  obtain ⟨K, hK, h⟩ := Bg.GaussianPolynomialMoment.proof q
  refine ⟨(Real.pi / 2) * K * 2 ^ q, by positivity, ?_⟩
  intro I _
  classical
  have hm := h (1 : Matrix I I ℝ) 1 Matrix.PosSemidef.one zero_le_one (by simp)
  rw [multivariateGaussian_zero_one] at hm
  refine ⟨hm.1.comp_snd angleVolume, ?_⟩
  change (∫ y : ℝ × GaussianSpace I, (1 + ‖y.2‖) ^ q ∂angleNoiseLaw I) ≤ _
  rw [angleNoiseLaw, integral_fun_snd (fun x : GaussianSpace I => (1 + ‖x‖) ^ q),
    angleVolume, measureReal_restrict_apply_univ,
    measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, Real.sqrt_one, one_add_one_eq_two] at hm ⊢
  calc
    _ ≤ (Real.pi / 2) * (K * (1 + (Fintype.card I : ℝ)) ^ q * 2 ^ q) :=
      mul_le_mul_of_nonneg_left hm.2 (by positivity)
    _ = _ := by ring

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty I]

/-- This expression includes both the unit weight and the wedge's cosine weight. -/
@[expose] def weightedAngle (ω : ℝ → ℝ) (P : Matrix I I ℝ) (m : I → ℝ)
    (f : (I → ℝ) → ℝ) (z : I → ℝ) (i : I) : ℝ :=
  ∫ θ in Ioc 0 (Real.pi / 2), ω θ *
    ∫ ζ, ζ i * f (Bg.gaussianAngle m z ζ θ) ∂Bg.gaussianCoords 0 P

omit [Fintype Y] in
private theorem weightedAngle_eq_average {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (ω : ℝ → ℝ) {P : Matrix I I ℝ} (hP : Bg.MatrixInSpectralInterval c C P)
    (m : I → ℝ) (f : ChartParams I Y → ℝ) (hf : Continuous f) (p : ChartParams I Y) (i : I)
    (hi : Integrable (fun q : ℝ × GaussianSpace I =>
      ω q.1 * angleTest C f i q.1 q.2 ((matrixOperator P, m), p)) (angleNoiseLaw I)) :
    weightedAngle ω P m (fun z => f (p.1, z)) p.2 i =
      ∫ q, ω q.1 * angleTest C f i q.1 q.2 ((matrixOperator P, m), p) ∂angleNoiseLaw I := by
  rw [angleNoiseLaw, integral_prod _ hi]
  unfold weightedAngle angleVolume
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  change ω θ * (∫ ζ, ζ i * f (p.1, Bg.gaussianAngle m p.2 ζ θ)
    ∂Bg.gaussianCoords 0 P) =
      ∫ ξ, ω θ * angleTest C f i θ ξ ((matrixOperator P, m), p)
        ∂stdGaussian (GaussianSpace I)
  rw [integral_const_mul]
  congr 1
  unfold Bg.gaussianCoords multivariateGaussian
  let H (x : I → ℝ) := x i * f (p.1, Bg.gaussianAngle m p.2 x θ)
  have hH : Continuous H := by
    change Continuous (fun x : I → ℝ => x i *
      f (p.1, m + Real.cos θ • (p.2 - m) + Real.sin θ • x))
    fun_prop
  change (∫ ζ, H ζ ∂_) = _
  rw [Measure.map_map (by fun_prop) (by fun_prop), integral_map (by fun_prop)
    hH.aestronglyMeasurable]
  simp only [WithLp.toLp_zero, zero_add, Function.comp_apply, angleTest, angleNoise, H]
  rw [matrixOperator_apply, covarianceFactor_toEuclideanCLM hc hcC hP]

private def liftAngleParams (P : (Y → ℝ) → Matrix I I ℝ) (m : (Y → ℝ) → I → ℝ)
    (p : ChartParams I Y) : AngleParams I Y := ((matrixOperator (P p.1), m p.1), p)

omit [Nonempty I] in
private theorem paramsJet {r : ℕ} {p : ChartParams I Y} {T : ℝ}
    {P : (Y → ℝ) → Matrix I I ℝ} {m : (Y → ℝ) → I → ℝ}
    (hT : 1 ≤ T) (hp : ‖p‖ ≤ T) (hP : JetAt r (matrixOperator ∘ P) p.1 T)
    (hm : JetAt r m p.1 T) : JetAt r (liftAngleParams P m) p T := by
  let L := ContinuousLinearMap.fst ℝ (Y → ℝ) (I → ℝ)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have hid : JetAt r (fun p : ChartParams I Y => p) p T :=
    JetAt.linear (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.norm_id_le.trans hT) hp
  exact (((hP.linearRight L hL).prodMk (hm.linearRight L hL)).prodMk hid).mono
    (by simp)

omit [Nonempty I] in
private theorem paramsSubJet {r : ℕ} {p : ChartParams I Y} {T : ℝ}
    {P Q : (Y → ℝ) → Matrix I I ℝ} {m m' : (Y → ℝ) → I → ℝ}
    (hP : JetAt r (matrixOperator ∘ (P - Q)) p.1 T) (hm : JetAt r (m - m') p.1 T) :
    JetAt r (fun z => liftAngleParams P m z - liftAngleParams Q m' z) p T := by
  let L := ContinuousLinearMap.fst ℝ (Y → ℝ) (I → ℝ)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have he : (fun z => liftAngleParams P m z - liftAngleParams Q m' z) =
      (fun z => ((matrixOperator ((P - Q) (L z)), (m - m') (L z)), 0)) := by
    funext z
    change ((matrixOperator (P z.1) - matrixOperator (Q z.1), m z.1 - m' z.1),
      z - z) = _
    rw [sub_self]
    congr 2
    exact (map_sub matrixOperator (P z.1) (Q z.1)).symm
  rw [he]
  have h0 : JetAt r (fun _ : ChartParams I Y => (0 : ChartParams I Y)) p 0 := by
    simpa using JetAt.const (x := p) (0 : ChartParams I Y)
  exact (((hP.linearRight L hL).prodMk (hm.linearRight L hL)).prodMk h0).mono
    (by simp [max_eq_left hP.nonneg])


private theorem smoothAngleParamsAt (C : ℝ) (r : ℕ)
  (f : ChartParams I Y → ℝ) (hf : ContDiff ℝ (r + 1 : ℕ) f) (i : I)
  (A : (Y → ℝ) → Matrix I I ℝ) (n : (Y → ℝ) → I → ℝ)
    (hA : ContDiff ℝ r A) (hn : ContDiff ℝ r n) (x : ChartParams I Y)
    (hx : ‖1 - C⁻¹ • (liftAngleParams A n x).1.1‖ < 1) (y : ℝ × GaussianSpace I) :
    ContDiffAt ℝ r (fun p => angleTest C f i y.1 y.2 (liftAngleParams A n p)) x := by
  let g : ChartParams I Y → GaussianOperator I := fun p => matrixOperator (A p.1)
  have hA' : ContDiff ℝ r (fun w : Y → ℝ => (A w : I → I → ℝ)) := hA
  let L : (I → I → ℝ) →L[ℝ] GaussianOperator I := matrixOperator
  have hArg : ContDiffAt ℝ r (fun p : ChartParams I Y => (A p.1 : I → I → ℝ)) x :=
    (hA'.comp contDiff_fst).contDiffAt
  have hg : ContDiffAt ℝ r g x := by
    change ContDiffAt ℝ r (L ∘ fun p : ChartParams I Y => (A p.1 : I → I → ℝ)) x
    exact L.contDiff.contDiffAt.comp x hArg
  have hfac : ContDiffAt ℝ r (covarianceFactor C) (g x) := factorSmoothAt hx r
  have hsample : ContDiffAt ℝ r (fun B : GaussianOperator I => (B y.2).ofLp)
      (covarianceFactor C (g x)) := sampleMap_contDiffAt
  have hX : ContDiffAt ℝ r (fun p : ChartParams I Y =>
      angleNoise C y.2 (matrixOperator (A p.1))) x := by
    change ContDiffAt ℝ r ((fun B : GaussianOperator I => (B y.2).ofLp) ∘
      (covarianceFactor C ∘ g)) x
    exact hsample.comp x (hfac.comp x hg)
  have hM := (hn.comp contDiff_fst).contDiffAt (x := x)
  have hz : ContDiffAt ℝ r (fun p : ChartParams I Y =>
      n p.1 + Real.cos y.1 • (p.2 - n p.1) +
        Real.sin y.1 • angleNoise C y.2 (matrixOperator (A p.1))) x :=
    (hM.add ((contDiff_snd.contDiffAt.sub hM).const_smul _)).add (hX.const_smul _)
  have hf' : ContDiff ℝ r f := hf.of_le (by exact_mod_cast Nat.le_succ r)
  have hfun := hf'.contDiffAt.comp x (contDiff_fst.contDiffAt.prodMk hz)
  let Lᵢ : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hproj : ContDiffAt ℝ r (fun p : ChartParams I Y =>
      angleNoise C y.2 (matrixOperator (A p.1)) i) x := by
    change ContDiffAt ℝ r (Lᵢ ∘ fun p : ChartParams I Y =>
      angleNoise C y.2 (matrixOperator (A p.1))) x
    exact Lᵢ.contDiff.contDiffAt.comp x hX
  exact hproj.mul hfun


private theorem differenceMeasurable (C : ℝ) (r : ℕ)
    (P Q : (Y → ℝ) → Matrix I I ℝ) (m m' : (Y → ℝ) → I → ℝ)
    (f : ChartParams I Y → ℝ) (ω : ℝ → ℝ) (i : I) (μ : Measure (ℝ × GaussianSpace I))
    (hPsm : ContDiff ℝ r P) (hQsm : ContDiff ℝ r Q)
    (hmsm : ContDiff ℝ r m) (hm'sm : ContDiff ℝ r m')
    (hf : ContDiff ℝ (r + 1 : ℕ) f) (hωm : Measurable ω)
    (x : ChartParams I Y)
    (hx : ‖1 - C⁻¹ • matrixOperator (P x.1)‖ < 1 ∧
          ‖1 - C⁻¹ • matrixOperator (Q x.1)‖ < 1)
    (j : ℕ) (hj : j ≤ r) :
    AEStronglyMeasurable (fun y => iteratedFDeriv ℝ j
      (fun p => ω y.1 * angleTest C f i y.1 y.2 (liftAngleParams P m p) -
        ω y.1 * angleTest C f i y.1 y.2 (liftAngleParams Q m' p)) x) μ := by
  let g := liftAngleParams P m
  let h := liftAngleParams Q m'
  let G := fun (x : ChartParams I Y) (y : ℝ × GaussianSpace I) =>
    ω y.1 * angleTest C f i y.1 y.2 (g x) -
    ω y.1 * angleTest C f i y.1 y.2 (h x)
  have hc₀ (x : ChartParams I Y) :
      AEStronglyMeasurable (G x) μ := by
    have h₁ := (angleTest_continuous_sample (C := C) hf.continuous i (g x)).measurable
    have h₂ := (angleTest_continuous_sample (C := C) hf.continuous i (h x)).measurable
    exact (((hωm.comp measurable_fst).mul h₁).sub
      ((hωm.comp measurable_fst).mul h₂)).aestronglyMeasurable
  let S := {x : ChartParams I Y |
    ‖1 - C⁻¹ • (g x).1.1‖ < 1 ∧ ‖1 - C⁻¹ • (h x).1.1‖ < 1}
  have hS : IsOpen S := by
    change IsOpen ({x | ‖1 - C⁻¹ • (g x).1.1‖ < 1} ∩
      {x | ‖1 - C⁻¹ • (h x).1.1‖ < 1})
    have hg₀ : Continuous (fun x => (g x).1.1) :=
      matrixOperator.continuous.comp (hPsm.continuous.comp continuous_fst)
    have hh₀ : Continuous (fun x => (h x).1.1) :=
      matrixOperator.continuous.comp (hQsm.continuous.comp continuous_fst)
    have hconst : Continuous (fun _ : ChartParams I Y => (1 : GaussianOperator I)) :=
      continuous_const
    have hg₁ : Continuous (fun x : ChartParams I Y => ‖1 - C⁻¹ • (g x).1.1‖) :=
      (hconst.sub (hg₀.const_smul C⁻¹)).norm
    have hh₁ : Continuous (fun x : ChartParams I Y => ‖1 - C⁻¹ • (h x).1.1‖) :=
      (hconst.sub (hh₀.const_smul C⁻¹)).norm
    exact (isOpen_Iio.preimage hg₁).inter (isOpen_Iio.preimage hh₁)
  have hGS (y : ℝ × GaussianSpace I) : ContDiffOn ℝ r (G · y) S := by
    intro z hz
    have hz₁ : ‖1 - C⁻¹ • (liftAngleParams P m z).1.1‖ < 1 := hz.1
    have hz₂ : ‖1 - C⁻¹ • (liftAngleParams Q m' z).1.1‖ < 1 := hz.2
    have h₁ := smoothAngleParamsAt C r f hf i P m hPsm hmsm z hz₁ y
    have h₂ := smoothAngleParamsAt C r f hf i Q m' hQsm hm'sm z hz₂ y
    have h₁' := h₁.const_smul (ω y.1)
    have h₂' := h₂.const_smul (ω y.1)
    change ContDiffWithinAt ℝ r (fun p => ω y.1 • angleTest C f i y.1 y.2 (g p) -
      ω y.1 • angleTest C f i y.1 y.2 (h p)) S z
    exact (h₁'.sub h₂').contDiffWithinAt
  exact Bg.IteratedFDerivMeasurable.proof (𝕜 := ℝ) (V := ChartParams I Y) (W := ℝ)
    μ r S G hS (fun p _ => hc₀ p)
    (ae_of_all _ hGS) x hx j hj

theorem compareWeighted {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (r d : ℕ) :
    ∃ K : ℝ, ∃ e q : ℕ, 0 < K ∧
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty I]
      (a b T η : ℝ) (P Q : (Y → ℝ) → Matrix I I ℝ)
      (m m' : (Y → ℝ) → I → ℝ) (f : ChartParams I Y → ℝ) (ω : ℝ → ℝ),
      let W := Metric.closedBall (0 : Y → ℝ) a
      let U := W ×ˢ Metric.closedBall (0 : I → ℝ) b
      0 < a → 0 < b → a ≤ T → b ≤ T → 1 ≤ T → 0 ≤ η →
      (∀ w ∈ W, Bg.MatrixInSpectralInterval c C (P w) ∧
        Bg.MatrixInSpectralInterval c C (Q w)) →
      ContDiff ℝ r P → ContDiff ℝ r Q → ContDiff ℝ r m → ContDiff ℝ r m' →
      (∀ w ∈ W, JetAt r (matrixOperator ∘ P) w T ∧ JetAt r (matrixOperator ∘ Q) w T ∧
        JetAt r m w T ∧ JetAt r m' w T ∧ JetAt r (matrixOperator ∘ (P - Q)) w (η * T) ∧
        JetAt r (m - m') w (η * T)) →
      ContDiff ℝ (r + 1 : ℕ) f →
      (∀ w ∈ W, ∀ z, ∀ j ≤ r + 1,
        ‖iteratedFDeriv ℝ j f (w, z)‖ ≤ T * (1 + ‖z‖) ^ d) →
      Measurable ω → (∀ θ, ‖ω θ‖ ≤ 1) → ∀ i,
      let F := fun p : ChartParams I Y =>
        weightedAngle ω (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i -
        weightedAngle ω (Q p.1) (m' p.1) (fun z => f (p.1, z)) p.2 i
      ContDiffOn ℝ r F U ∧ ∀ x ∈ U, ∀ k ≤ r,
        ‖iteratedFDerivWithin ℝ k F U x‖ ≤ K * η * T ^ e * (1 + (Fintype.card I : ℝ)) ^ q := by
  obtain ⟨K, e, q, hK, hdiff⟩ := angleDifferenceJets hc hcC r d
  obtain ⟨L, hL, hmoment⟩ := angleMoment q
  obtain ⟨D, k, hD, hsingle⟩ := angleTestJets hc hcC (r + 1) d
  obtain ⟨_, _, hsingleMoment⟩ := angleMoment k
  refine ⟨K * L, e, q, mul_pos hK hL, ?_⟩
  intro I Y _ _ _ _ a b T η P Q m m' f ω W U ha hb haT hbT hT hη hPQ
    hPsm hQsm hmsm hm'sm hjets hf hfg hωm hω i F
  let g := liftAngleParams P m
  let h := liftAngleParams Q m'
  let G₁ := fun (x : ChartParams I Y) (y : ℝ × GaussianSpace I) =>
    ω y.1 * angleTest C f i y.1 y.2 (g x)
  let G₂ := fun (x : ChartParams I Y) (y : ℝ × GaussianSpace I) =>
    ω y.1 * angleTest C f i y.1 y.2 (h x)
  let G := fun x y => G₁ x y - G₂ x y
  let B := fun y : ℝ × GaussianSpace I => K * η * T ^ e * (1 + ‖y.2‖) ^ q
  let μ := angleNoiseLaw I
  have hU₀ : IsClosed U := (Metric.isClosed_closedBall (x := (0 : Y → ℝ)) (ε := a)).prod
    (Metric.isClosed_closedBall (x := (0 : I → ℝ)) (ε := b))
  have hU₁ : Convex ℝ U := (convex_closedBall (0 : Y → ℝ) a).prod (convex_closedBall (0 : I → ℝ) b)
  have hU₂ : (interior U).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    change (0, 0) ∈ interior (W ×ˢ Metric.closedBall 0 b)
    rw [interior_prod_eq]
    exact ⟨interior_mono (Metric.ball_subset_closedBall (x := (0 : Y → ℝ)) (ε := a))
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self ha),
      interior_mono (Metric.ball_subset_closedBall (x := (0 : I → ℝ)) (ε := b))
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hb)⟩
  have hpT (x : ChartParams I Y) (hx : x ∈ U) : ‖x‖ ≤ T :=
    max_le ((mem_closedBall_zero_iff.1 hx.1).trans haT)
      ((mem_closedBall_zero_iff.1 hx.2).trans hbT)
  have hpt (x : ChartParams I Y) (hx : x ∈ U) (y : ℝ × GaussianSpace I) :
      JetAt r (G · y) x (B y) := by
    obtain ⟨hp, hq, hm, hm', hpq, hmm'⟩ := hjets x.1 hx.1
    obtain ⟨h₁, h₂⟩ := hPQ x.1 hx.1
    obtain ⟨h₁a, h₁b⟩ := matrixOperator_spectrum hc hcC h₁
    obtain ⟨h₂a, h₂b⟩ := matrixOperator_spectrum hc hcC h₂
    have hk := hdiff f i y.1 y.2 x T η hT (hpT x hx) hη g h rfl rfl ⟨h₁a, h₂a⟩ ⟨h₁b, h₂b⟩
      (paramsJet hT (hpT x hx) hp hm) (paramsJet hT (hpT x hx) hq hm')
      (paramsSubJet hpq hmm') fun z => ⟨hf.contDiffAt, hfg x.1 hx.1 z⟩
    have hEq : (G · y) = fun z => ω y.1 • (angleTest C f i y.1 y.2 (g z) -
        angleTest C f i y.1 y.2 (h z)) := by
      funext z
      simp [G, G₁, G₂, mul_sub]
    rw [hEq]
    exact (hk.smul (ω y.1)).mono (mul_le_of_le_one_left hk.nonneg (hω y.1))
  have hm (x : ChartParams I Y) (hx : x ∈ U) (j : ℕ) (hj : j ≤ r) :
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ j (G · y) x) μ := by
    obtain ⟨h₁, h₂⟩ := hPQ x.1 hx.1
    have hs : 1 - c / C < 1 := sub_lt_self _ (div_pos hc (hc.trans_le hcC))
    exact differenceMeasurable C r P Q m m' f ω i μ hPsm hQsm hmsm hm'sm hf hωm x
      ⟨(matrixOperator_spectrum hc hcC h₁).2.trans_lt hs,
        (matrixOperator_spectrum hc hcC h₂).2.trans_lt hs⟩ j hj
  have hB : Integrable B μ := (hmoment (I := I)).1.const_mul _
  obtain ⟨hGc, hGj⟩ := closedIntegralJets μ G B hU₀ hU₁ hU₂ hB hm
    (ae_of_all _ fun y x hx => hpt x hx y)
  have hInt (A : Matrix I I ℝ) (n : I → ℝ) (x : ChartParams I Y) (hx : x ∈ U)
      (hA : Bg.MatrixInSpectralInterval c C A) (hn : ‖n‖ ≤ T) :
      Integrable (fun y : ℝ × GaussianSpace I =>
        ω y.1 * angleTest C f i y.1 y.2 ((matrixOperator A, n), x)) μ := by
    have ha := matrixOperator_spectrum hc hcC hA
    have hc := angleTest_continuous_sample (C := C) hf.continuous i ((matrixOperator A, n), x)
    apply ((hsingleMoment (I := I)).1.const_mul (D * T ^ k)).mono'
      (((hωm.comp measurable_fst).mul hc.measurable).aestronglyMeasurable)
    filter_upwards with y
    have hval := (hsingle f i y.1 y.2 ((matrixOperator A, n), x)
      T hT ha.1 ha.2 hn (hpT x hx) (fun z => ⟨hf.contDiffAt, hfg x.1 hx.1 z⟩)).2
        0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at hval
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hω y.1)).trans hval)
  have heq : EqOn F (fun x => ∫ y, G x y ∂μ) U := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := hPQ x.1 hx.1
    obtain ⟨_, _, hm₁, hm₂, _⟩ := hjets x.1 hx.1
    have hi₁ := hInt (P x.1) (m x.1) x hx h₁ (by simpa using hm₁.2 0 r.zero_le)
    have hi₂ := hInt (Q x.1) (m' x.1) x hx h₂ (by simpa using hm₂.2 0 r.zero_le)
    dsimp only [F]
    rw [weightedAngle_eq_average hc hcC ω h₁ _ f hf.continuous _ i hi₁,
      weightedAngle_eq_average hc hcC ω h₂ _ f hf.continuous _ i hi₂]
    exact (integral_sub hi₁ hi₂).symm
  refine ⟨hGc.congr heq, fun x hx j hj => ?_⟩
  rw [iteratedFDerivWithin_congr heq hx, hGj x hx j hj]
  refine (norm_integral_le_of_norm_le hB (ae_of_all _ fun y => (hpt x hx y).2 j hj)).trans ?_
  show (∫ y, B y ∂μ) ≤ _
  change (∫ y : ℝ × GaussianSpace I, (K * η * T ^ e) * (1 + ‖y.2‖) ^ q ∂μ) ≤ _
  rw [integral_const_mul]
  calc
    _ ≤ (K * η * T ^ e) * (L * (1 + (Fintype.card I : ℝ)) ^ q) :=
      mul_le_mul_of_nonneg_left (hmoment (I := I)).2 (by positivity)
    _ = _ := by ring


private theorem integral_gaussianFactor {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    {P : Matrix I I ℝ} (hP : Bg.MatrixInSpectralInterval c C P)
    (H : (I → ℝ) → ℝ) (hH : Continuous H) :
    (∫ ζ, H ζ ∂Bg.gaussianCoords 0 P) =
      ∫ ξ, H (angleNoise C ξ (matrixOperator P)) ∂stdGaussian (GaussianSpace I) := by
  unfold Bg.gaussianCoords multivariateGaussian
  have hL := covarianceFactor_toEuclideanCLM hc hcC hP
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) hH.aestronglyMeasurable]
  simp only [WithLp.toLp_zero, zero_add, Function.comp_apply, angleNoise, matrixOperator_apply, hL]

theorem wedge_eq_weightedAngles {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    {P : Matrix I I ℝ} (hP : Bg.MatrixInSpectralInterval c C P)
    (m : I → ℝ) (p : ChartParams I Y) (f : ChartParams I Y → I → ℝ) (i j : I)
    (d : ℕ) (T : ℝ) (hT : 1 ≤ T) (hm : ‖m‖ ≤ T) (hp : ‖p‖ ≤ T)
    (hf : Continuous f)
    (hg : ∀ l z, ‖f (p.1, z) l‖ ≤ T * (1 + ‖z‖) ^ d) :
    Bg.gaussianG1 P m (fun z => f (p.1, z)) p.2 i j =
      weightedAngle Real.cos P m (fun z => f (p.1, z) j) p.2 i -
      weightedAngle Real.cos P m (fun z => f (p.1, z) i) p.2 j := by
  let F (k l : I) (y : ℝ × GaussianSpace I) :=
    Real.cos y.1 * angleTest C (fun z => f z l) k y.1 y.2 ((matrixOperator P, m), p)
  obtain ⟨K, a, hK, hjet⟩ := angleTestJets hc hcC 0 d
  obtain ⟨_, _, hmoment⟩ := angleMoment a
  obtain ⟨hA, hshift⟩ := matrixOperator_spectrum hc hcC hP
  have hfc (l : I) : Continuous (fun z => f z l) := (continuous_apply l).comp hf
  have hI (k l : I) : Integrable (F k l) (angleNoiseLaw I) := by
    have hC := angleTest_continuous_sample (C := C) (hfc l) k ((matrixOperator P, m), p)
    refine ((hmoment (I := I)).1.const_mul (K * T ^ a)).mono'
      (((Real.continuous_cos.comp continuous_fst).mul hC).aestronglyMeasurable) ?_
    filter_upwards with y
    have hj (z : I → ℝ) : JetAt 0 (fun p : ChartParams I Y => f p l) (p.1, z)
        (T * (1 + ‖z‖) ^ d) := by
      refine ⟨(contDiff_zero.2 (hfc l)).contDiffAt, fun k hk => ?_⟩
      have he : k = 0 := by omega
      subst k
      simpa only [norm_iteratedFDeriv_zero] using hg l z
    have hh := hjet (fun z => f z l) k y.1 y.2 ((matrixOperator P, m), p) T
      hT hA hshift hm hp hj
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one y.1)).trans
      (by simpa only [norm_iteratedFDeriv_zero] using hh.2 0 le_rfl))
  rw [weightedAngle_eq_average hc hcC Real.cos hP m _ (hfc j) p i (hI i j),
    weightedAngle_eq_average hc hcC Real.cos hP m _ (hfc i) p j (hI j i),
    ← integral_sub (hI i j) (hI j i)]
  change _ = ∫ y, (F i j - F j i) y ∂angleNoiseLaw I
  rw [angleNoiseLaw, integral_prod _ ((hI i j).sub (hI j i))]
  unfold Bg.gaussianG1 angleVolume
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  let H := fun ζ : I → ℝ => Bg.wedgeCoeffs ζ (f (p.1, Bg.gaussianAngle m p.2 ζ θ)) i j
  have hH : Continuous H := by
    change Continuous (fun ζ : I → ℝ => ζ i *
      f (p.1, m + Real.cos θ • (p.2 - m) + Real.sin θ • ζ) j -
      ζ j * f (p.1, m + Real.cos θ • (p.2 - m) + Real.sin θ • ζ) i)
    fun_prop
  change Real.cos θ * (∫ ζ, H ζ ∂Bg.gaussianCoords 0 P) = _
  rw [integral_gaussianFactor hc hcC hP H hH, ← integral_const_mul]
  congr 1
  funext ξ
  simp only [F, Pi.sub_apply, angleTest, H, Bg.wedgeCoeffs]
  ring

end

end SigmaModel.LiftGaussianCompareAnalysis







