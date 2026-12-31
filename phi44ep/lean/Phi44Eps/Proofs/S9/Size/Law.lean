module

public import Phi44Eps.Proofs.S9.Size.Family
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import Phi44Eps.Proofs.S9.Size.GaussianLaw
import Phi44Eps.Proofs.S9.Size.Joint
import Phi44Eps.Proofs.S9.Size.Noise
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The law of the fluctuation of an observation

Paper `paper/phi44eps.tex`, lines 3050–3056: `h_r - E'[h_r] = D_{r,R}(φ - E'φ) + ζ_r` has the law of `K_{r/2} f` with `f = D'(φ - E'φ) + ζ'`, where `ζ'` is Gaussian and independent of `φ`. Here `φ - E'φ` is `u`, a random field with
bounded first moments, and the exponential moments of `D' u` are a hypothesis on finite sums; they pass to the infinite sums by Fatou's lemma. The exponential moments of `f` are the products of those of `D' u` and `ζ'`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsSize

variable {X : Type} [AddCommGroup X] [Countable X] {p : ℝ → X → ℝ} {κ : Measure ℝ} [IsFiniteMeasure κ] {a : ℝ}

/-- The exponential moments of a centred Gaussian variable. -/
private theorem lintegral_exp_gaussian {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {Z : Ω → ℝ} (g : HasGaussianLaw Z Q) (hZ : Measurable Z) (h0 : ∫ ω, Z ω ∂Q = 0) {v : ℝ}
    (hv : ∫ ω, Z ω * Z ω ∂Q = v) (t : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Z ω)) ∂Q = ENNReal.ofReal (Real.exp (v / 2 * t ^ 2)) := by
  have hQ := g.isProbabilityMeasure
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg fun ω => mul_self_nonneg _
  have e : Var[Z; Q] = v := by
    rw [variance_eq_integral hZ.aemeasurable, h0, ← hv]
    exact integral_congr_ae (.of_forall fun ω => by simp only [sub_zero, pow_two])
  have hl : Q.map Z = gaussianReal 0 v.toNNReal := by rw [g.map_eq_gaussianReal, h0, e]
  have h1 : mgf Z Q t = Real.exp (v / 2 * t ^ 2) := by
    rw [mgf_gaussianReal ⟨hZ.aemeasurable, hl⟩, Real.coe_toNNReal _ hv0]
    congr 1
    ring
  have h2 : Integrable (fun ω => Real.exp (t * Z ω)) Q := by
    by_contra h
    have := mgf_undef h
    rw [h1] at this
    exact (Real.exp_pos _).ne' this
  rw [← h1, mgf, ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun ω => (Real.exp_pos _).le)]

omit [AddCommGroup X] in
private theorem measurable_tsum_conv (q : X → X → ℝ) (x : X) : Measurable fun u : X → ℝ => ∑' y, q x y * u y :=
  Measurable.tsum fun y => (measurable_pi_apply y).const_mul _

/-- **The law of the fluctuation** (e.src.fluct, line 3043). -/
theorem exists_smooth_law (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, a ≤ t) (ha : 0 ≤ a) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u ζ : Ω → X → ℝ} (hu : Measurable u) (hζ : Measurable ζ) (hind : IndepFun u ζ P) (gζ : IsGaussianProcess (fun x ω => ζ ω x) P) (h0 : ∀ x, ∫ ω, ζ ω x ∂P = 0)
    (hc : ∀ x y, cov[fun ω => ζ ω x, fun ω => ζ ω y; P] = mix κ p 0 (x - y)) {A : ℝ≥0∞} (hA : A ≠ ⊤) (huA : ∀ y, ∫⁻ ω, ENNReal.ofReal |u ω y| ∂P ≤ A) {B : ℝ}
    (hB : ∀ (t : ℝ) (z : X) (s : Finset X), ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ y ∈ s, mix κ p (a / 4) (z - y) * u ω y)) ∂P ≤ ENNReal.ofReal (Real.exp (B * t ^ 2))) :
    ∃ ν : Measure (X → ℝ), IsProbabilityMeasure ν ∧
      (∀ (t : ℝ) (z : X), Integrable (fun f => Real.exp (t * f z)) ν ∧ ∫ f, Real.exp (t * f z) ∂ν ≤ Real.exp ((B + mix κ p (a / 2) 0 / 2) * t ^ 2)) ∧
      (∀ᵐ f ∂ν, ∀ x, Summable fun z => p (a / 4) (x - z) * f z) ∧
      P.map (fun ω x => ∑' y, mix κ p 0 (x - y) * u ω y + ζ ω x) = ν.map fun f x => ∑' z, p (a / 4) (x - z) * f z := by
  obtain ⟨Ω', mΩ', Q, Z, hQ, mZ, gZ, Z0, cZ⟩ := exists_noisePair hp hκ
  have ha2 : a / 2 ≤ a := by linarith
  have ha4 : a / 4 ≤ a := by linarith
  have gs (s : ℝ) (hs : s ≤ a) : IsGaussianProcess (fun x ω => Z s ω x) Q := gZ.comp_right fun x : X => ((⟨s, hs⟩ : Set.Iic a), x)
  have lZ (s : ℝ) (hs : s ≤ a) (x : X) : MemLp (fun ω => Z s ω x) 2 Q := ((gs s hs).hasGaussianLaw_eval x).memLp_two
  have mev (s : ℝ) (x : X) : Measurable fun ω => Z s ω x := (measurable_pi_apply x).comp (mZ s)
  have hnoise : ∀ᵐ ω ∂Q, ∀ x, HasSum (fun z => p (a / 4) (x - z) * Z (a / 2) ω z) (Z 0 ω x) := by
    refine ae_hasSum_noise hp hκ ha (mZ 0) (mZ (a / 2)) (lZ 0 ha) (lZ _ ha2) (fun x => ?_) (fun x y => ?_) fun x y => ?_
    · rw [cZ 0 ha 0 ha, sub_self]; norm_num
    · rw [cZ 0 ha _ ha2]; congr 1; ring
    · rw [cZ _ ha2 _ ha2]; congr 1; ring
  have hlaw : P.map ζ = Q.map (Z 0) := by
    refine map_eq_of_covariance hζ (mZ 0) gζ (gs 0 ha) h0 (Z0 0 ha) fun x y => ?_
    rw [hc, covariance_eq_sub (lZ 0 ha x) (lZ 0 ha y), Z0 0 ha, zero_mul, sub_zero]
    simp only [Pi.mul_apply]
    rw [cZ 0 ha 0 ha]
    norm_num
  let μ : Measure (X → ℝ) := P.map u
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  let D : (X → ℝ) → X → ℝ := fun v z => ∑' y, mix κ p (a / 4) (z - y) * v y
  have mD : Measurable D := Measurable.of_eval fun z => measurable_tsum_conv (fun z y => mix κ p (a / 4) (z - y)) z
  let F : (X → ℝ) × Ω' → X → ℝ := fun q z => D q.1 z + Z (a / 2) q.2 z
  have mF : Measurable F := Measurable.of_eval fun z => (((measurable_pi_apply z).comp mD).comp measurable_fst).add ((mev _ z).comp measurable_snd)
  let K : (X → ℝ) → X → ℝ := fun f x => ∑' z, p (a / 4) (x - z) * f z
  have mK : Measurable K := Measurable.of_eval fun x => measurable_tsum_conv (fun x y => p (a / 4) (x - y)) x
  -- the first moments under `μ`, and the convergence of the sums
  have hμA (y : X) : ∫⁻ v, ENNReal.ofReal |v y| ∂μ ≤ A := by
    rw [lintegral_map (by fun_prop) hu]
    exact huA y
  have hs (s : ℝ) (hs : s ≤ a) : ∀ᵐ v ∂μ, ∀ x, Summable fun y => mix κ p s (x - y) * v y :=
    ae_summable_conv (mix_nonneg hp hκ hs) (hasSum_mix hp hκ hs).summable measurable_id hA hμA
  have hsum : ∀ᵐ q ∂(μ.prod Q), ∀ x, HasSum (fun z => p (a / 4) (x - z) * F q z) (∑' y, mix κ p 0 (x - y) * q.1 y + Z 0 q.2 x) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hs 0 ha), Measure.quasiMeasurePreserving_snd.ae hnoise] with q h1 h2 x
    refine ((hasSum_conv_assoc hp hκ (by linarith) ha4 x (h1 x)).add (h2 x)).congr_fun fun z => ?_
    simp only [F, D]
    ring
  -- the exponential moments
  have hexpD (t : ℝ) (z : X) : ∫⁻ v, ENNReal.ofReal (Real.exp (t * D v z)) ∂μ ≤ ENNReal.ofReal (Real.exp (B * t ^ 2)) := by
    obtain ⟨w, hw⟩ := exists_seq_tendsto (atTop : Filter (Finset X))
    have hm (n : ℕ) : Measurable fun v : X → ℝ => ENNReal.ofReal (Real.exp (t * ∑ y ∈ w n, mix κ p (a / 4) (z - y) * v y)) := by fun_prop
    have h1 : ∫⁻ v, liminf (fun n => ENNReal.ofReal (Real.exp (t * ∑ y ∈ w n, mix κ p (a / 4) (z - y) * v y))) atTop ∂μ ≤
        liminf (fun n => ∫⁻ v, ENNReal.ofReal (Real.exp (t * ∑ y ∈ w n, mix κ p (a / 4) (z - y) * v y)) ∂μ) atTop := lintegral_liminf_le hm
    have h2 : ∫⁻ v, ENNReal.ofReal (Real.exp (t * D v z)) ∂μ = ∫⁻ v, liminf (fun n => ENNReal.ofReal (Real.exp (t * ∑ y ∈ w n, mix κ p (a / 4) (z - y) * v y))) atTop ∂μ := by
      refine lintegral_congr_ae ((hs _ ha4).mono fun v hv => ?_)
      have h3 : Tendsto (fun n => ENNReal.ofReal (Real.exp (t * ∑ y ∈ w n, mix κ p (a / 4) (z - y) * v y))) atTop (𝓝 (ENNReal.ofReal (Real.exp (t * D v z)))) :=
        ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp (((hv z).hasSum.comp hw).const_mul t))
      exact h3.liminf_eq.symm
    rw [h2]
    refine h1.trans (liminf_le_of_le ⟨0, .of_forall fun _ => zero_le⟩ fun b hb => ?_)
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [lintegral_map (hm n) hu]
    exact hB t z (w n)
  have hexp (t : ℝ) (z : X) : ∫⁻ f, ENNReal.ofReal (Real.exp (t * f z)) ∂((μ.prod Q).map F) ≤ ENNReal.ofReal (Real.exp ((B + mix κ p (a / 2) 0 / 2) * t ^ 2)) := by
    rw [lintegral_map (by fun_prop) mF]
    have e (q : (X → ℝ) × Ω') : ENNReal.ofReal (Real.exp (t * F q z)) = ENNReal.ofReal (Real.exp (t * D q.1 z)) * ENNReal.ofReal (Real.exp (t * Z (a / 2) q.2 z)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
    simp only [e]
    have m1 : Measurable fun v => ENNReal.ofReal (Real.exp (t * D v z)) := (Real.measurable_exp.comp (((measurable_pi_apply z).comp mD).const_mul t)).ennreal_ofReal
    have m2 : Measurable fun ω => ENNReal.ofReal (Real.exp (t * Z (a / 2) ω z)) := (Real.measurable_exp.comp ((mev _ z).const_mul t)).ennreal_ofReal
    have c2 : ∫ ω, Z (a / 2) ω z * Z (a / 2) ω z ∂Q = mix κ p (a / 2) 0 := by rw [cZ _ ha2 _ ha2, sub_self]; congr 1; ring
    rw [lintegral_prod_mul m1.aemeasurable m2.aemeasurable, lintegral_exp_gaussian ((gs _ ha2).hasGaussianLaw_eval z) (mev _ z) (Z0 _ ha2 z) c2, add_mul, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_left (hexpD t z) _
  refine ⟨(μ.prod Q).map F, (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 inferInstance, fun t z => ?_, ?_, ?_⟩
  · have hm : Measurable fun f : X → ℝ => Real.exp (t * f z) := by fun_prop
    have hi : Integrable (fun f : X → ℝ => Real.exp (t * f z)) ((μ.prod Q).map F) :=
      (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (.of_forall fun f => (Real.exp_pos _).le)).1 ((hexp t z).trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨hi, ?_⟩
    have h1 := hexp t z
    rwa [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun f => (Real.exp_pos _).le), ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h1
  · have h1 : ∀ᵐ q ∂(μ.prod Q), ∀ x, Summable fun z => p (a / 4) (x - z) * F q z := hsum.mono fun q hq x => (hq x).summable
    have h2 : MeasurableSet {f : X → ℝ | ∀ x, Summable fun z => p (a / 4) (x - z) * f z} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun x => ?_
      have e : {f : X → ℝ | Summable fun z => p (a / 4) (x - z) * f z} = {f | ∑' z, ENNReal.ofReal |p (a / 4) (x - z) * f z| < ⊤} := by
        ext f
        refine ⟨fun h => h.abs.tsum_ofReal_lt_top, fun h => .of_abs ((ENNReal.summable_toReal (ne_of_lt h)).congr fun z => ENNReal.toReal_ofReal (abs_nonneg _))⟩
      rw [e]
      exact measurableSet_lt (Measurable.tsum fun z => by fun_prop) measurable_const
    exact (ae_map_iff mF.aemeasurable h2).2 h1
  · have mΦ : Measurable fun q : (X → ℝ) × (X → ℝ) => fun x => ∑' y, mix κ p 0 (x - y) * q.1 y + q.2 x := Measurable.of_eval fun x =>
      ((measurable_tsum_conv (fun x y => mix κ p 0 (x - y)) x).comp measurable_fst).add ((measurable_pi_apply x).comp measurable_snd)
    have h1 : P.map (fun ω => (u ω, ζ ω)) = (μ.prod Q).map fun q => (q.1, Z 0 q.2) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hζ.aemeasurable).1 hind, hlaw]
      have h2 := Measure.map_prod_map μ Q (f := id) measurable_id (mZ 0)
      rw [Measure.map_id] at h2
      exact h2
    calc P.map (fun ω x => ∑' y, mix κ p 0 (x - y) * u ω y + ζ ω x)
        = (P.map fun ω => (u ω, ζ ω)).map fun q x => ∑' y, mix κ p 0 (x - y) * q.1 y + q.2 x := (Measure.map_map mΦ (hu.prodMk hζ)).symm
      _ = (μ.prod Q).map fun q x => ∑' y, mix κ p 0 (x - y) * q.1 y + Z 0 q.2 x := by
        have h2 : Measurable fun q : (X → ℝ) × Ω' => (q.1, Z 0 q.2) := measurable_fst.prodMk ((mZ 0).comp measurable_snd)
        rw [h1, Measure.map_map mΦ h2]
        rfl
      _ = (μ.prod Q).map (K ∘ F) := Measure.map_congr (hsum.mono fun q hq => funext fun x => (hq x).tsum_eq.symm)
      _ = _ := (Measure.map_map mK mF).symm

end Phi44Eps.Proofs.ObsSize
