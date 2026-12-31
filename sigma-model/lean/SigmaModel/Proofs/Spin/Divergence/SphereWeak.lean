module

public import SigmaModel.Statements.Spin.Divergence
public import SigmaModel.Proofs.Tools.History.ReverseIBP
public import SigmaModel.Proofs.Tools.SphereBasics.Fibres
public import SigmaModel.Proofs.Lift.Pushforward.SphereTrace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Weak sphere divergence from the rotation frame

L3358–L3364. A C¹ tangent field on a finite sphere product satisfies
the density-weighted rotation integration-by-parts formula.
-/

public section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace SigmaModel.SpinDivergence

open Bg LiftPushforward

/-- A test C¹ on an open neighbourhood of the sphere product has a global
C¹ extension agreeing on an open neighbourhood of the same product. -/
theorem spinCOne_extension {G : Type} [Fintype G] {n : ℕ}
    (F : (G → Amb n) → ℝ) (hF : SpinCOne F) :
    ∃ F' : (G → Amb n) → ℝ, ContDiff ℝ 1 F' ∧
      ∀ q : Config G n, F' =ᶠ[𝓝 (ambientConfig q)] F := by
  obtain ⟨U,hU,hF,hmem⟩ := hF
  let K := Set.range (ambientConfig (ι := G) (n := n))
  have hK : IsClosed K :=
    (isCompact_range (continuous_pi fun i => continuous_subtype_val.comp
      (continuous_apply i))).isClosed
  have hKU : K ⊆ U := Set.range_subset_iff.mpr hmem
  obtain ⟨V,hV,hKV,hVU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨V',hV',hKV',hV'V⟩ := normal_exists_closure_subset hK hV hKV
  obtain ⟨χ,hχ,_,hχsupp,hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hV isClosed_closure hV'V
  refine ⟨fun p => χ p * F p, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ U
    · exact hχ.contDiffAt.mul (hF.contDiffAt (hU.mem_nhds hp))
    · have hv : p ∈ (closure V)ᶜ := fun h => hp (hVU h)
      apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hv] with x hx
      have hx' : x ∉ V := fun h => hx (subset_closure h)
      have hz : χ x = 0 := by
        apply Function.notMem_support.mp
        rw [hχsupp]
        exact hx'
      simp [hz]
  · intro q
    filter_upwards [hV'.mem_nhds (hKV' (Set.mem_range_self q))] with x hx
    rw [(hχone x).mp (subset_closure hx), one_mul]

theorem direction_as_rotation_sum {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (q : Config G n) (v : G → Amb n) (hv : ∀ x, inner ℝ (q x : Amb n) (v x) = 0) :
    (∑ x : G, ∑ a : RotPlane n,
      inner ℝ (planeGenerator a (q x)) (v x) • siteGenerator x (planeGenerator a)
        (ambientConfig q)) = v := by
  change (∑ x : G, ∑ a : RotPlane n,
    inner ℝ (planeGenerator a (q x)) (v x) • Pi.single x (planeGenerator a (q x))) = v
  simp_rw [← Pi.single_smul]
  have he (x : G) : (∑ a : RotPlane n,
      Pi.single (M := fun _ : G => Amb n) x
        (inner ℝ (planeGenerator a (q x)) (v x) • planeGenerator a (q x))) =
      Pi.single x (v x) := by
    funext y
    simp only [Finset.sum_apply]
    by_cases hy : y = x
    · subst y
      simpa using horizontal_reconstruct (q x) (v x) (hv x)
    · simp [Pi.single_eq_of_ne hy]
  rw [show (∑ x : G, ∑ a : RotPlane n,
      Pi.single (M := fun _ : G => Amb n) x
        (inner ℝ (planeGenerator a (q x)) (v x) • planeGenerator a (q x))) =
      ∑ x, Pi.single x (v x) from Finset.sum_congr rfl fun x _ => he x]
  exact LinearMap.sum_single_apply (fun _ : G => Amb n) v

/-- The coefficients of a tangent field in the rotation frame give its
density-weighted weak divergence. -/
theorem sphere_weak_divergence {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (D : (G → Amb n) → ℝ) (hD : ContDiff ℝ 1 D)
    (U : (G → Amb n) → G → Amb n) (hU : ContDiff ℝ 1 U)
    (hTan : ∀ (q : Config G n) x, inner ℝ (q x : Amb n) (U (ambientConfig q) x) = 0) :
    let μ := (productUnif G n).withDensity (fun q => ENNReal.ofReal
      (Real.exp (-D (ambientConfig q))))
    let c := fun x a (p : G → Amb n) => inner ℝ (planeGenerator a (p x)) (U p x)
    let r := fun q : Config G n => ∑ x : G, ∑ a : RotPlane n,
      (c x a (ambientConfig q) * rotDeriv x (planeGenerator a) D (ambientConfig q) -
        rotDeriv x (planeGenerator a) (c x a) (ambientConfig q))
    SpinWeakDivergence μ (fun q => U (ambientConfig q)) r := by
  intro μ c r
  have ha : Continuous (ambientConfig (ι := G) (n := n)) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hc (x : G) (a : RotPlane n) : ContDiff ℝ 1 (c x a) := by
    exact ((planeGenerator a).contDiff.comp (contDiff_apply ℝ _ x)).inner ℝ
      ((contDiff_apply ℝ _ x).comp hU)
  have hr : Continuous r := by
    have hrot (x : G) (a : RotPlane n) {f : (G → Amb n) → ℝ}
        (hf : ContDiff ℝ 1 f) : Continuous (fun q : Config G n =>
          rotDeriv x (planeGenerator a) f (ambientConfig q)) :=
      ((hf.continuous_fderiv one_ne_zero).clm_apply
        (siteGenerator x (planeGenerator a)).continuous).comp ha
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun a _ =>
      (((hc x a).continuous.comp ha).mul (hrot x a hD)).sub (hrot x a (hc x a))
  let : IsFiniteMeasure (productUnif G n) := by unfold productUnif sphUnif; infer_instance
  have hμ : IsFiniteMeasure μ := by
    have hρ : Continuous (fun q : Config G n => Real.exp (-D (ambientConfig q))) :=
      Real.continuous_exp.comp (hD.continuous.comp ha).neg
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
    constructor
    rw [show μ = _ from rfl, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal B)
      fun q => ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
    · exact (le_abs_self _).trans (hB q trivial)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let := hμ
  refine ⟨(hU.continuous.comp ha).stronglyMeasurable, ?_, hTan, ?_⟩
  · exact Tools.integrable_continuous_config hr
  · intro F hF
    obtain ⟨F',hF',he⟩ := spinCOne_extension F hF
    have he' (q : Config G n) : fderiv ℝ F (ambientConfig q) =
        fderiv ℝ F' (ambientConfig q) := (he q).fderiv_eq.symm
    have hFval (q : Config G n) : F (ambientConfig q) = F' (ambientConfig q) :=
      (he q).eq_of_nhds.symm
    simp only [he',hFval]
    have hd : Continuous (fun q : Config G n =>
        fderiv ℝ F' (ambientConfig q) (U (ambientConfig q))) :=
      ((hF'.continuous_fderiv one_ne_zero).comp ha).clm_apply (hU.continuous.comp ha)
    have ht : Continuous (fun q : Config G n => r q * F' (ambientConfig q)) :=
      hr.mul (hF'.continuous.comp ha)
    refine ⟨Tools.integrable_continuous_config hd, Tools.integrable_continuous_config ht, ?_⟩
    have hleft (q : Config G n) : fderiv ℝ F' (ambientConfig q) (U (ambientConfig q)) =
        ∑ x : G, ∑ a : RotPlane n, c x a (ambientConfig q) *
          rotDeriv x (planeGenerator a) F' (ambientConfig q) := by
      conv_lhs => rw [← direction_as_rotation_sum q _ (hTan q)]
      simp only [map_sum, map_smul, smul_eq_mul, c, rotDeriv, ambientConfig]
    simp_rw [hleft]
    have hIBP (x : G) (a : RotPlane n) := Bg.RotationIBP.proof n x (planeGenerator a)
      F' D (c x a) (fun _ => (1 : ℝ)) (Harmonics.plane_skew a) hF' hD (hc x a)
      (integrable_const _) (fun _ _ _ => rfl)
    -- Reweight the rotation identities by the density.
    have hdens : Measurable (fun q : Config G n => ENNReal.ofReal
        (Real.exp (-D (ambientConfig q)))) :=
      (Real.continuous_exp.comp (hD.continuous.comp ha).neg).measurable.ennreal_ofReal
    have hfin : ∀ᵐ q ∂productUnif G n, ENNReal.ofReal
        (Real.exp (-D (ambientConfig q))) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have heq (f : Config G n → ℝ) :
        (∫ q, f q ∂μ) = ∫ q, Real.exp (-D (ambientConfig q)) * f q ∂productUnif G n := by
      rw [show μ = _ from rfl, integral_withDensity_eq_integral_toReal_smul hdens hfin]
      simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
    have hi (f : Config G n → ℝ) (hf : Continuous f) : Integrable f μ :=
      Tools.integrable_continuous_config hf
    have hrot (x : G) (a : RotPlane n) (f : (G → Amb n) → ℝ)
        (hf : ContDiff ℝ 1 f) : Continuous (fun q : Config G n =>
          rotDeriv x (planeGenerator a) f (ambientConfig q)) :=
      ((hf.continuous_fderiv one_ne_zero).clm_apply
        (siteGenerator x (planeGenerator a)).continuous).comp ha
    have hL (x : G) (a : RotPlane n) : Integrable (fun q =>
        c x a (ambientConfig q) * rotDeriv x (planeGenerator a) F' (ambientConfig q)) μ :=
      hi _ (((hc x a).continuous.comp ha).mul (hrot x a F' hF'))
    have hR (x : G) (a : RotPlane n) : Integrable (fun q =>
        (c x a (ambientConfig q) * rotDeriv x (planeGenerator a) D (ambientConfig q) -
          rotDeriv x (planeGenerator a) (c x a) (ambientConfig q)) * F' (ambientConfig q)) μ :=
      hi _ ((((hc x a).continuous.comp ha).mul (hrot x a D hD)).sub
        (hrot x a (c x a) (hc x a)) |>.mul (hF'.continuous.comp ha))
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun a _ => hL x a))]
    simp_rw [integral_finsetSum _ (fun a _ => hL _ a)]
    dsimp only [r]
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun a _ => hR x a))]
    simp_rw [integral_finsetSum _ (fun a _ => hR _ a)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    rw [heq, heq]
    convert (hIBP x a).2.2 using 1 <;>
      apply integral_congr_ae <;> filter_upwards with q <;> simp <;> ring

/-- Reconstruct the density-weighted part of the divergence from the tangent
velocity, keeping only the rotation trace as a sum. -/
theorem sphere_weak_divergence_trace {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (D : (G → Amb n) → ℝ) (hD : ContDiff ℝ 1 D)
    (U : (G → Amb n) → G → Amb n) (hU : ContDiff ℝ 1 U)
    (hTan : ∀ (q : Config G n) x, inner ℝ (q x : Amb n) (U (ambientConfig q) x) = 0) :
    let μ := (productUnif G n).withDensity (fun q => ENNReal.ofReal
      (Real.exp (-D (ambientConfig q))))
    let r := fun q : Config G n =>
      fderiv ℝ D (ambientConfig q) (U (ambientConfig q)) -
      ∑ x : G, ∑ a : RotPlane n, rotDeriv x (planeGenerator a)
        (fun w => inner ℝ (planeGenerator a (w x)) (U w x)) (ambientConfig q)
    SpinWeakDivergence μ (fun q => U (ambientConfig q)) r := by
  intro μ r
  have h := sphere_weak_divergence D hD U hU hTan
  have he (q : Config G n) : fderiv ℝ D (ambientConfig q) (U (ambientConfig q)) =
      ∑ x : G, ∑ a : RotPlane n, inner ℝ (planeGenerator a (ambientConfig q x))
        (U (ambientConfig q) x) * rotDeriv x (planeGenerator a) D (ambientConfig q) := by
    conv_lhs => rw [← direction_as_rotation_sum q _ (hTan q)]
    simp only [map_sum, map_smul, smul_eq_mul, rotDeriv, ambientConfig]
  convert h using 1
  funext q
  simp only [r, he, Finset.sum_sub_distrib]

end SigmaModel.SpinDivergence
