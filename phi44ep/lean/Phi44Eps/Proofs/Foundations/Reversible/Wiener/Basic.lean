module

public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Path
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.BrownianMotion.Basic
import Phi44Eps.Proofs.Foundations.Noise.Brownian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel

/-!
# The Wiener measure on `C([0,∞), ℝ^ι)`

Independent standard Brownian motions, one for every coordinate, have a law on the space of continuous paths
(`isStandard_map_of_brownian`): the coordinates are a centred Gaussian process with the covariance
`δ_{ij} min(s, t)`. Such a law is a Wiener law (`IsStandard.isWienerLaw`), and there is only one
(`IsWienerLaw.eq`). The existence comes from the Brownian motion of `Proofs/Foundations/Noise/Brownian.lean`;
`wienerMeasure ι` is the law.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). The proof that
the law is a Wiener law is ported from the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev/Wiener/Basic.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps.Proofs.Reversible.Wiener

/-- Each real coordinate `γ ↦ γ t i` of a path is a measurable function on path space. -/
lemma measurable_eval_coord {κ : Type*} [Fintype κ] (t : ℝ≥0) (i : κ) :
    Measurable fun γ : WienerPath κ => γ t i :=
  (by fun_prop : Continuous fun γ : WienerPath κ => γ t i).measurable

variable {ι : Type*} [Fintype ι]

/-- The coordinates of the path are, under `μ`, a centred Gaussian process with the covariance
`δ_{ij} min(s, t)`, which starts at `0`. -/
structure IsStandard (μ : Measure (WienerPath ι)) : Prop where
  start : ∀ᵐ γ ∂μ, γ 0 = 0
  gaussian : IsGaussianProcess (fun (p : ι × ℝ≥0) (γ : WienerPath ι) => γ p.2 p.1) μ
  covariance_same : ∀ (i : ι) (s t : ℝ≥0), cov[fun γ : WienerPath ι => γ s i, fun γ : WienerPath ι => γ t i; μ] = min (s : ℝ) t
  covariance_ne : ∀ (i j : ι) (s t : ℝ≥0), i ≠ j → cov[fun γ : WienerPath ι => γ s i, fun γ : WienerPath ι => γ t j; μ] = 0
  increment : ∀ (i : ι) (s t : ℝ≥0), s ≤ t → μ.map (fun γ : WienerPath ι => γ t i - γ s i) = gaussianReal 0 (Real.toNNReal ((t : ℝ) - s))

/-! ### Independent Brownian motions -/

section Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}

/-- Independent Brownian motions are jointly Gaussian. -/
theorem isGaussianProcess_of_brownian (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) :
    IsGaussianProcess (fun (p : ι × ℝ≥0) (ω : Ω) => W p.1 p.2 ω) P where
  hasGaussianLaw I := by
    classical
    let J : Finset ℝ≥0 := I.image Prod.snd
    have h1 (i : ι) : HasGaussianLaw (fun ω => J.restrict (W i · ω)) P :=
      (hW i).isGaussianProcess.hasGaussianLaw J
    have h2 : iIndepFun (fun i ω => J.restrict (W i · ω)) P :=
      hind.comp (fun _ f => J.restrict f) fun _ => Finset.measurable_restrict J
    have h3 := h2.hasGaussianLaw h1
    let L : (ι → J → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ)
        ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => J → ℝ) p.1.1)
    exact h3.map L

/-- The law of the path of independent Brownian motions. -/
theorem isStandard_map_of_brownian (hW : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) {G : Ω → WienerPath ι} (hG : AEMeasurable G P)
    (hGW : ∀ᵐ ω ∂P, ∀ t i, G ω t i = W i t ω) : IsStandard (P.map G) := by
  have hco (i : ι) (t : ℝ≥0) : (fun ω => G ω t i) =ᵐ[P] W i t := by
    filter_upwards [hGW] with ω hω using hω t i
  have hcov (i j : ι) (s t : ℝ≥0) :
      cov[fun γ : WienerPath ι => γ s i, fun γ : WienerPath ι => γ t j; P.map G] = cov[W i s, W j t; P] := by
    rw [covariance_map (measurable_eval_coord s i).aestronglyMeasurable
      (measurable_eval_coord t j).aestronglyMeasurable hG]
    unfold covariance
    have h1 : P[fun ω => G ω s i] = P[W i s] := integral_congr_ae (hco i s)
    have h2 : P[fun ω => G ω t j] = P[W j t] := integral_congr_ae (hco j t)
    refine integral_congr_ae ?_
    filter_upwards [hco i s, hco j t] with ω h3 h4
    change (G ω s i - P[fun ω => G ω s i]) * (G ω t j - P[fun ω => G ω t j]) = _
    rw [h1, h2, h3, h4]
  refine ⟨?_, ⟨fun I => ?_⟩, fun i s t => ?_, fun i j s t hij => ?_, fun i s t hst => ?_⟩
  · have hm : MeasurableSet {γ : WienerPath ι | γ 0 = 0} :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).preimage
        (continuous_eval_const (0 : ℝ≥0)).measurable
    rw [ae_map_iff hG hm]
    filter_upwards [hGW, ae_all_iff.2 fun i => (hW i).eval_zero_ae_eq_zero] with ω h1 h2
    ext i
    rw [h1 0 i, h2 i]
    rfl
  · have hm : Measurable fun γ : WienerPath ι => I.restrict fun p : ι × ℝ≥0 => γ p.2 p.1 :=
      measurable_pi_iff.2 fun p => measurable_eval_coord p.1.2 p.1.1
    refine ⟨hm.aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hG]
    refine (((isGaussianProcess_of_brownian hW hind).hasGaussianLaw I).congr ?_).isGaussian_map
    filter_upwards [hGW] with ω hω
    funext p
    exact (hω p.1.2 p.1.1).symm
  · rw [hcov, (hW i).covariance_eval]
    rfl
  · rw [hcov]
    exact ((hind.indepFun hij).comp (measurable_pi_apply s) (measurable_pi_apply t)).covariance_eq_zero
      ((hW i).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      ((hW j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  · have hm : Measurable fun γ : WienerPath ι => γ t i - γ s i :=
      (measurable_eval_coord t i).sub (measurable_eval_coord s i)
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hG]
    have h : (fun γ : WienerPath ι => γ t i - γ s i) ∘ G =ᵐ[P] W i t - W i s := by
      filter_upwards [hGW] with ω hω
      simp only [Function.comp_apply, hω, Pi.sub_apply]
    rw [Measure.map_congr h, ((hW i).hasLaw_sub t s).map_eq]
    congr 1
    apply NNReal.eq
    rw [coe_nndist, Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
    exact (Real.dist_eq _ _).trans (abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)))

end Brownian

variable (ι) in
/-- There is a standard law. -/
theorem exists_isStandard : ∃ μ : Measure (WienerPath ι), IsStandard μ := by
  obtain ⟨P, B, hP, hB, hBm, hBc⟩ := Noise.exists_continuousBrownian
  let Q : Measure (ι → ℝ≥0 → ℝ) := Measure.pi fun _ => P
  have hev (i : ι) : MeasurePreserving (fun q : ι → ℝ≥0 → ℝ => q i) Q P := measurePreserving_eval _ i
  let G : (ι → ℝ≥0 → ℝ) → WienerPath ι := fun q =>
    ⟨fun t => WithLp.toLp 2 fun i => B t (q i),
      (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp (continuous_pi fun i => hBc (q i))⟩
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.2 fun t =>
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
      (measurable_pi_iff.2 fun i => (hBm t).comp (measurable_pi_apply i))
  have hW (i : ι) : IsBrownianReal (fun t (q : ι → ℝ≥0 → ℝ) => B t (q i)) Q :=
    ⟨⟨fun I => (hB.hasLaw I).fun_comp (hev i).hasLaw⟩, ae_of_all _ fun q => hBc (q i)⟩
  have hind : iIndepFun (fun i (q : ι → ℝ≥0 → ℝ) t => B t (q i)) Q :=
    iIndepFun_pi (X := fun _ (ω : ℝ≥0 → ℝ) (t : ℝ≥0) => B t ω)
      fun _ => (measurable_pi_iff.2 hBm).aemeasurable
  exact ⟨Q.map G, isStandard_map_of_brownian hW hind hG.aemeasurable (ae_of_all _ fun _ _ _ => rfl)⟩

/-! ### A standard law is a Wiener law -/

section Law

variable {μ : Measure (WienerPath ι)}

/-- The coordinates are square integrable. -/
theorem IsStandard.memLp_two (h : IsStandard μ) (t : ℝ≥0) (i : ι) :
    MemLp (fun γ : WienerPath ι => γ t i) 2 μ :=
  (h.gaussian.hasGaussianLaw_eval (i, t)).memLp_two

/-- The coordinates of an increment are independent. -/
theorem IsStandard.iIndepFun_increment_coord (h : IsStandard μ) (s t : ℝ≥0) :
    iIndepFun (fun (i : ι) (γ : WienerPath ι) => γ t i - γ s i) μ := by
  classical
  have := h.gaussian.isProbabilityMeasure
  have hGPd : IsGaussianProcess (fun (p : (_ : ι) × Unit) (γ : WienerPath ι) => γ t p.1 - γ s p.1) μ := by
    refine h.gaussian.of_isGaussianProcess fun p => ⟨{(p.1, t), (p.1, s)},
      { toFun x := x ⟨(p.1, t), by simp⟩ - x ⟨(p.1, s), by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [mul_sub] }, by simp⟩
  have hind := hGPd.iIndepFun_of_covariance_eq_zero
    (X := fun (i : ι) (_ : Unit) (γ : WienerPath ι) => γ t i - γ s i)
    (fun i _ => ((measurable_eval_coord t i).sub (measurable_eval_coord s i)).aemeasurable)
    (fun i j hij _ _ => by
      simp only
      rw [covariance_fun_sub_fun_sub (h.memLp_two _ _) (h.memLp_two _ _) (h.memLp_two _ _) (h.memLp_two _ _)]
      simp [h.covariance_ne _ _ _ _ hij])
  exact hind.comp (fun _ (f : Unit → ℝ) => f ()) (fun _ => measurable_pi_apply ())

/-- The increment over `[s, t]` has the centred Gaussian law with the covariance `(t - s) I`. -/
theorem IsStandard.map_increment (h : IsStandard μ) {s t : ℝ≥0} (hst : s ≤ t) :
    μ.map (fun γ : WienerPath ι => γ t - γ s) = gaussianVec ι (Real.toNNReal ((t : ℝ) - s)) := by
  have := h.gaussian.isProbabilityMeasure
  have hmeas : ∀ i : ι, Measurable fun γ : WienerPath ι => γ t i - γ s i :=
    fun i => (measurable_eval_coord t i).sub (measurable_eval_coord s i)
  have hvec : μ.map (fun γ : WienerPath ι => γ t - γ s) =
      (μ.map (fun γ i => γ t i - γ s i)).map (WithLp.toLp 2) := by
    rw [Measure.map_map (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable
      (measurable_pi_iff.2 hmeas)]
    rfl
  rw [hvec, (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)).1
    (h.iIndepFun_increment_coord s t)]
  unfold gaussianVec
  congr 2
  funext i
  exact h.increment i s t hst

/-- The path of the increments after the time `s` is independent of the past up to time `s`. -/
theorem IsStandard.indep_past_of_future (h : IsStandard μ) (s : ℝ≥0) :
    Indep (wienerFiltration ι s)
      (MeasurableSpace.comap (fun (γ : WienerPath ι) (p : ι × ℝ≥0) => γ (s + p.2) p.1 - γ s p.1) inferInstance) μ := by
  classical
  have := h.gaussian.isProbabilityMeasure
  let X : ι × Set.Iic s → WienerPath ι → ℝ := fun p γ => γ p.2.1 p.1
  let Y : ι × ℝ≥0 → WienerPath ι → ℝ := fun p γ => γ (s + p.2) p.1 - γ s p.1
  have hXY : IsGaussianProcess (Sum.elim X Y) μ := by
    refine h.gaussian.of_isGaussianProcess ?_
    rintro (p | p)
    · exact ⟨{(p.1, p.2.1)},
        { toFun x := x ⟨(p.1, p.2.1), by simp⟩
          map_add' := by simp
          map_smul' := by simp }, by simp [X]⟩
    · exact ⟨{(p.1, s + p.2), (p.1, s)},
        { toFun x := x ⟨(p.1, s + p.2), by simp⟩ - x ⟨(p.1, s), by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp [mul_sub] }, by simp [Y]⟩
  have mX : ∀ p, AEMeasurable (X p) μ := fun p => (measurable_eval_coord _ _).aemeasurable
  have mY : ∀ p, AEMeasurable (Y p) μ :=
    fun p => ((measurable_eval_coord (s + p.2) p.1).sub (measurable_eval_coord s p.1)).aemeasurable
  have hcov : ∀ p q, cov[X p, Y q; μ] = 0 := by
    intro p q
    have hps : p.2.1 ≤ s := p.2.2
    have ht : s ≤ s + q.2 := le_add_of_nonneg_right zero_le
    change cov[fun γ : WienerPath ι => γ p.2.1 p.1, fun γ : WienerPath ι => γ (s + q.2) q.1 - γ s q.1; μ] = 0
    rw [covariance_fun_sub_right (h.memLp_two _ _) (h.memLp_two _ _) (h.memLp_two _ _)]
    by_cases hpq : p.1 = q.1
    · rw [hpq, h.covariance_same, h.covariance_same, min_eq_left (NNReal.coe_le_coe.mpr (hps.trans ht)),
        min_eq_left (NNReal.coe_le_coe.mpr hps), sub_self]
    · rw [h.covariance_ne _ _ _ _ hpq, h.covariance_ne _ _ _ _ hpq, sub_self]
  have hind := (IndepFun_iff_Indep _ _ _).mp (hXY.indepFun_of_covariance_eq_zero mX mY hcov)
  refine indep_of_indep_of_le_left hind ?_
  have e : wienerFiltration ι s =
      MeasurableSpace.comap (fun γ : WienerPath ι => fun j : Set.Iic s => γ j.1) inferInstance :=
    Filtration.natural_eq_comap _ _ s
  rw [e]
  have hΨ : Measurable (fun (f : ι × Set.Iic s → ℝ) (j : Set.Iic s) =>
      (WithLp.toLp 2 (fun i => f (i, j)) : EuclideanSpace ℝ ι)) :=
    measurable_pi_iff.2 fun j => (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (i, j))
  have hfun : (fun γ : WienerPath ι => fun j : Set.Iic s => γ j.1) =
      (fun (f : ι × Set.Iic s → ℝ) (j : Set.Iic s) =>
        (WithLp.toLp 2 (fun i => f (i, j)) : EuclideanSpace ℝ ι)) ∘ (fun γ (p : ι × Set.Iic s) => X p γ) := by
    funext γ j
    ext i
    simp [X]
  rw [hfun, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hΨ.comap_le

/-- A standard law is a Wiener law. -/
theorem IsStandard.isWienerLaw (h : IsStandard μ) : IsWienerLaw μ where
  isProbabilityMeasure := h.gaussian.isProbabilityMeasure
  start := h.start
  map_increment _ _ hst := h.map_increment hst
  indep_past s t hst := by
    refine indep_of_indep_of_le_right (h.indep_past_of_future s) ?_
    have hΨ : Measurable fun f : ι × ℝ≥0 → ℝ =>
        (WithLp.toLp 2 (fun i => f (i, t - s)) : EuclideanSpace ℝ ι) :=
      (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
        (measurable_pi_iff.2 fun i => measurable_pi_apply (i, t - s))
    have hfun : (fun γ : WienerPath ι => γ t - γ s) =
        (fun f : ι × ℝ≥0 → ℝ => (WithLp.toLp 2 (fun i => f (i, t - s)) : EuclideanSpace ℝ ι)) ∘
          (fun (γ : WienerPath ι) (p : ι × ℝ≥0) => γ (s + p.2) p.1 - γ s p.1) := by
      funext γ
      ext i
      simp [add_tsub_cancel_of_le hst]
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΨ.comap_le

end Law

/-! ### The Wiener measure -/

variable (ι)

/-- The Wiener measure on `C([0,∞), ℝ^ι)`: the one law of the path of independent standard Brownian motions. -/
noncomputable def wienerMeasure : Measure (WienerPath ι) := Classical.choose (exists_isStandard ι)

theorem isStandard_wienerMeasure : IsStandard (wienerMeasure ι) := Classical.choose_spec (exists_isStandard ι)

instance instWienerMeasureIsProbability : IsProbabilityMeasure (wienerMeasure ι) :=
  (isStandard_wienerMeasure ι).gaussian.isProbabilityMeasure

/-- Paths of the Wiener measure start at the origin. -/
theorem start_wienerMeasure : ∀ᵐ γ ∂(wienerMeasure ι), γ 0 = 0 := (isStandard_wienerMeasure ι).start

/-- The increment over `[s, t]` has the centred Gaussian law with the covariance `(t - s) I`. -/
theorem map_increment_wienerMeasure {s t : ℝ≥0} (hst : s ≤ t) :
    (wienerMeasure ι).map (fun γ : WienerPath ι => γ t - γ s) = gaussianVec ι (Real.toNNReal ((t : ℝ) - s)) :=
  (isStandard_wienerMeasure ι).map_increment hst

/-- The increment over `[s, t]` is independent of the past up to time `s`. -/
theorem indep_past_wienerMeasure {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (wienerFiltration ι s)
      (MeasurableSpace.comap (fun γ : WienerPath ι => γ t - γ s) inferInstance) (wienerMeasure ι) :=
  (isStandard_wienerMeasure ι).isWienerLaw.indep_past s t hst

/-- A measure on path space is a Wiener law if and only if it is the Wiener measure. -/
theorem isWienerLaw_iff {μ : Measure (WienerPath ι)} : IsWienerLaw μ ↔ μ = wienerMeasure ι :=
  ⟨fun h => h.eq (isStandard_wienerMeasure ι).isWienerLaw,
    fun h => h ▸ (isStandard_wienerMeasure ι).isWienerLaw⟩

/-- Under the Wiener measure `γ t` has the centred Gaussian law with the covariance `t I`. -/
theorem map_eval_wienerMeasure (t : ℝ≥0) :
    (wienerMeasure ι).map (fun γ : WienerPath ι => γ t) = gaussianVec ι (Real.toNNReal (t : ℝ)) := by
  have h := map_increment_wienerMeasure ι (s := 0) (t := t) bot_le
  have hae : (fun γ : WienerPath ι => γ t - γ 0) =ᵐ[wienerMeasure ι] fun γ => γ t := by
    filter_upwards [start_wienerMeasure ι] with γ hγ
    simp [hγ]
  rw [Measure.map_congr hae] at h
  simpa using h

end Phi44Eps.Proofs.Reversible.Wiener
