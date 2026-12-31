module

public import SigmaModel.Proofs.Prob.Substitution.ChartMeasure
public import SigmaModel.Proofs.Prob.ChartJacobian.Jacobian
public import SigmaModel.Proofs.Prob.Jacobian.Extended
public import SigmaModel.Proofs.Prob.Jacobian.MeasurabilityTools
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Local product hemisphere change of variables, P2:L1839–1845. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel
namespace ProbSubstitution

noncomputable section

variable {I : Type*} [Fintype I] {n : ℕ}

private def domain {a : Config I n} (e : Frame a) (b : Config I n)
    (S : Config I n → Config I n) : Set (I → Amb (n-1)) :=
  disk ∩ point e ⁻¹' (S ⁻¹' hemi b)

private theorem measurableSet_domain {a : Config I n} (e : Frame a) (b : Config I n)
    {S : Config I n → Config I n} (hS : Measurable S) :
    MeasurableSet (domain e b S) :=
  measurableSet_disk.inter ((measurableSet_hemi b).preimage (hS.comp (measurable_point e)))

private def transition {a b : Config I n} (e : Frame a) (e' : Frame b)
    (G : (I → Amb n) → I → Amb n) (z : I → Amb (n-1)) : I → Amb (n-1) :=
  read e' (G (graph e z))

omit [Fintype I] in
private theorem transition_value {a b : Config I n} (e : Frame a) (e' : Frame b)
    {S : Config I n → Config I n} {G : (I → Amb n) → I → Amb n}
    (hG : ∀ q, G (Bg.ambientConfig q) = Bg.ambientConfig (S q))
    {z : I → Amb (n-1)} (hz : z ∈ disk) :
    transition e e' G z = read e' (Bg.ambientConfig (S (point e z))) := by
  unfold transition
  rw [← ambient_point e hz, hG]

omit [Fintype I] in
private theorem point_transition {a b : Config I n} (e : Frame a) (e' : Frame b)
    {S : Config I n → Config I n} {G : (I → Amb n) → I → Amb n}
    (hG : ∀ q, G (Bg.ambientConfig q) = Bg.ambientConfig (S q))
    {z : I → Amb (n-1)} (hz : z ∈ domain e b S) :
    point e' (transition e e' G z) = S (point e z) := by
  rw [transition_value e e' hG hz.1]
  exact point_read e' hz.2

omit [Fintype I] in
private theorem transition_image {a b : Config I n} (e : Frame a) (e' : Frame b)
    {S T : Config I n → Config I n} {G : (I → Amb n) → I → Amb n}
    (hG : ∀ q, G (Bg.ambientConfig q) = Bg.ambientConfig (S q))
    (hst : Function.LeftInverse S T) (hts : Function.RightInverse S T) :
    transition e e' G '' domain e b S = domain e' a T := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [transition_value e e' hG hz.1]
      exact read_mem_disk e' hz.2
    · change T (point e' (transition e e' G z)) ∈ hemi a
      rw [point_transition e e' hG hz, hts]
      exact point_mem_hemi e hz.1
  · intro hw
    let z := read e (Bg.ambientConfig (T (point e' w)))
    have hz : z ∈ disk := read_mem_disk e hw.2
    have hp : point e z = T (point e' w) := point_read e hw.2
    have hdom : z ∈ domain e b S := by
      refine ⟨hz, ?_⟩
      change S (point e z) ∈ hemi b
      rw [hp, hst]
      exact point_mem_hemi e' hw.1
    refine ⟨z, hdom, ?_⟩
    rw [transition_value e e' hG hz, hp, hst, ambient_point e' hw.1, read_graph]

omit [Fintype I] in
private theorem transition_injOn {a b : Config I n} (e : Frame a) (e' : Frame b)
    {S T : Config I n → Config I n} {G : (I → Amb n) → I → Amb n}
    (hG : ∀ q, G (Bg.ambientConfig q) = Bg.ambientConfig (S q))
    (hts : Function.RightInverse S T) :
    InjOn (transition e e' G) (domain e b S) := by
  intro z hz w hw h
  have hp := congrArg (point e') h
  rw [point_transition e e' hG hz, point_transition e e' hG hw] at hp
  have he := congrArg (read e ∘ Bg.ambientConfig ∘ T) hp
  simp only [Function.comp_apply] at he
  rw [hts (point e z), hts (point e w)] at he
  rwa [ambient_point e hz.1, ambient_point e hw.1, read_graph, read_graph] at he

private theorem transition_differentiable {a b : Config I n} (e : Frame a) (e' : Frame b)
    {G : (I → Amb n) → I → Amb n}
    (hd : ∀ q, ContDiffAt ℝ 1 G (Bg.ambientConfig q))
    {z : I → Amb (n-1)} (hz : z ∈ disk) :
    DifferentiableAt ℝ (transition e e' G) z := by
  have h := (hd (point e z)).differentiableAt (by norm_num)
  rw [ambient_point e hz] at h
  exact (differentiableAt_read e' _).comp z (h.comp z (differentiableAt_graph e hz))

private theorem weighted_det {a b : Config I n} (hn : 2 ≤ n) (e : Frame a) (e' : Frame b)
    {S : Config I n → Config I n} {G : (I → Amb n) → I → Amb n}
    (hd : ∀ q, ContDiffAt ℝ 1 G (Bg.ambientConfig q))
    (hG : ∀ q, G (Bg.ambientConfig q) = Bg.ambientConfig (S q))
    {z : I → Amb (n-1)} (hz : z ∈ domain e b S) :
    ENNReal.ofReal |LinearMap.det (fderiv ℝ (transition e e' G) z).toLinearMap| *
      weight (transition e e' G z) =
      weight z * ENNReal.ofReal (probSphereJacobian S G (point e z)) := by
  let d := |LinearMap.det (fderiv ℝ (transition e e' G) z).toLinearMap|
  let j := probSphereJacobian S G (point e z)
  have he : d * height z = j * height (transition e e' G z) :=
    ProbSphereChartJacobian.proof I n hn a b e e' S G hd hG (point e z) z hz.1
      (ambient_point e hz.1) hz.2
  have hcoor : transition e e' G z ∈ disk := by
    rw [transition_value e e' hG hz.1]
    exact read_mem_disk e' hz.2
  have hp := height_pos hz.1
  have hp' := height_pos hcoor
  have hd0 : 0 ≤ d := abs_nonneg _
  have hj0 : 0 ≤ j := by unfold j probSphereJacobian probExtendedJacobian; exact abs_nonneg _
  have hr : d * (height (transition e e' G z))⁻¹ = (height z)⁻¹ * j := by
    field_simp
    linarith
  change ENNReal.ofReal d * weight (transition e e' G z) = weight z * ENNReal.ofReal j
  unfold weight
  rw [mul_left_comm, ← ENNReal.ofReal_mul hd0, mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), hr]

private theorem measurable_jacobian {S : Config I n → Config I n}
    {G : (I → Amb n) → I → Amb n} (hS : Measurable S)
    (hd : ∀ q, ContDiffAt ℝ 1 G (Bg.ambientConfig q)) :
    Measurable (probSphereJacobian S G) := by
  have hA : Continuous (Bg.ambientConfig : Config I n → I → Amb n) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hD : Continuous fun q : Config I n => fderiv ℝ G (Bg.ambientConfig q) :=
    continuous_iff_continuousAt.mpr fun q =>
      ((hd q).continuousAt_fderiv (by norm_num)).comp hA.continuousAt
  let L (q : Config I n) := ProbJacobian.extendedMap (Bg.ambientConfig q)
    (Bg.ambientConfig (S q)) (fderiv ℝ G (Bg.ambientConfig q))
  have hL (v : I → Amb n) : Measurable fun q => L q v := by
    have hw : Continuous fun q : Config I n => fun i => Bg.spinProj (q i) (v i) := by
      apply continuous_pi
      intro i
      unfold Bg.spinProj
      have hq := continuous_subtype_val.comp
        (continuous_apply i : Continuous fun q : Config I n => q i)
      exact continuous_const.sub ((hq.inner (𝕜 := ℝ)
        (continuous_const (y := v i))).smul hq)
    have hN : Measurable (fun q : Config I n =>
        fun i => inner ℝ (q i : Amb n) (v i) • (S q i : Amb n)) := by
      apply Measurable.of_eval
      intro i
      exact (((continuous_subtype_val.comp
        (continuous_apply i : Continuous fun q : Config I n => q i)).inner (𝕜 := ℝ)
        (continuous_const (y := v i))).measurable).smul
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp hS))
    simp only [L, ProbJacobian.extendedMap_apply, Bg.ambientConfig]
    exact (hD.clm_apply hw).measurable.add hN
  have he : probSphereJacobian S G = fun q => |LinearMap.det (L q)| :=
    funext (ProbJacobian.sphereJacobian_eq S G)
  rw [he]
  exact continuous_abs.measurable.comp (ProbJacobian.measurable_det_of_apply L hL)

private theorem local_substitution (hn : 2 ≤ n)
    (T S : Config I n → Config I n) (G : (I → Amb n) → I → Amb n)
    (hd : ∀ q, ContDiffAt ℝ 1 G (Bg.ambientConfig q))
    (hT : Measurable T) (hS : Measurable S)
    (hG : ∀ q, G (Bg.ambientConfig q) = Bg.ambientConfig (S q))
    (hst : Function.LeftInverse S T) (hts : Function.RightInverse S T)
    (a b : Config I n) :
    ((productUnif I n).restrict (hemi a ∩ T ⁻¹' hemi b)).map T =
      ((productUnif I n).restrict (hemi b ∩ S ⁻¹' hemi a)).withDensity
        (fun q => ENNReal.ofReal (probSphereJacobian S G q)) := by
  let e := frame a
  let e' := frame b
  let c := transition e' e G
  let D := domain e' a S
  let E := domain e b T
  have hJ : Measurable (fun q => ENNReal.ofReal (probSphereJacobian S G q)) :=
    (measurable_jacobian hS hd).ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hT, lintegral_withDensity_eq_lintegral_mul _ hJ hf]
  have h1 := chart_lintegral (by omega : 0 < n) e
    ((measurableSet_hemi b).preimage hT) (hf.comp hT)
  have h2 := chart_lintegral (by omega : 0 < n) e'
    ((measurableSet_hemi a).preimage hS) (hJ.mul hf)
  change (∫⁻ q in hemi a ∩ T ⁻¹' hemi b, f (T q) ∂productUnif I n) =
    ∫⁻ q in hemi b ∩ S ⁻¹' hemi a,
      (fun q => ENNReal.ofReal (probSphereJacobian S G q) * f q) q ∂productUnif I n
  simp only [Function.comp_apply, Pi.mul_apply] at h1 h2
  rw [h1, h2]
  change (∫⁻ w in E, weight w * f (T (point e w))) =
    ∫⁻ z in D, weight z * (ENNReal.ofReal (probSphereJacobian S G (point e' z)) *
      f (point e' z))
  have himage : c '' D = E := transition_image e' e hG hst hts
  have hdiff (z : I → Amb (n-1)) (hz : z ∈ D) :
      HasFDerivWithinAt c (fderiv ℝ c z) D z :=
    (transition_differentiable e' e hd hz.1).hasFDerivAt.hasFDerivWithinAt
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_domain e' a hS) hdiff (transition_injOn e' e hG hts)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_domain e' a hS)] with z hz
  rw [← mul_assoc, weighted_det hn e' e hd hG hz,
    point_transition e' e hG hz, hts, mul_assoc]

end

end ProbSubstitution

theorem ProbSphereChartSubstitution.proof : ProbSphereChartSubstitution.Stmt := by
  intro I _ n hn T S F G hd hT hS ha hst hts a b
  exact ProbSubstitution.local_substitution hn T S G (fun q => (hd q).2)
    hT hS (fun q => (ha q).2) hst hts a b

end SigmaModel
