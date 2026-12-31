module

public import SigmaModel.Proofs.Point.FreeHeat.GraphLift
public import SigmaModel.Proofs.Point.FreeHeat.FibreWeak
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini

/-! # PointFreeGenerator, L216–L225, L239–L246, L7458–L7463 and survey §3.3.
The free gradient and adjoint lift with the crossing-bond drift. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

namespace FreeHeat

open Bg ConditionalWave

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (Q : Finset (Site t w)) {ν : Measure (Config Q n)} {c : ENNReal}

private theorem exteriorField_glue (q : Config Q n) (η : Config (Site t w) n) (x : Q) :
    exteriorField Q (glue Q q η) x = exteriorField Q η x := by
  unfold exteriorField
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : (x : Site t w) + step t w i ∈ Q <;>
    by_cases hm : (x : Site t w) - step t w i ∈ Q <;> simp [hp, hm, glue]

private theorem form_pair_integral (hc : c ≠ ⊤) (h : μ.map Q.restrict ≤ c • ν)
    (d : FormL2 ν) (F : LocalFun (Site t w) n) (e : FormL2 μ)
    (he : e =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2) :
    Integrable (fun q => ∑ x : Q, ⟪d (Q.restrict q, x), F.grad q x⟫_ℂ) μ ∧
      ⟪formLift Q hc h d, e⟫_ℂ =
        ∫ q, ∑ x : Q, ⟪d (Q.restrict q, x), F.grad q x⟫_ℂ ∂μ := by
  let V := formLift Q hc h d
  let B (z : Config (Site t w) n × Site t w) := ⟪extendForm Q d z, F.grad z.1 z.2⟫_ℂ
  have hB : (fun z => ⟪V z, e z⟫_ℂ) =ᵐ[μ.prod Measure.count] B := by
    filter_upwards [formLift_ae Q hc h d, he] with z hz hz'
    rw [show V z = extendForm Q d z from hz, hz']
  have hi := (L2.integrable_inner V e).congr hB
  have hs : ∀ᵐ q ∂μ, (∫ x, B (q, x) ∂Measure.count) =
      ∑ x : Q, ⟪d (Q.restrict q, x), F.grad q x⟫_ℂ := by
    filter_upwards [hi.prod_right_ae] with q hq
    rw [integral_countable hq]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    rw [← tsum_subtype_eq_of_support_subset (s := (Q : Set (Site t w)))
      (f := fun x => B (q, x)) (by
        intro x hx
        by_contra hn
        have hn' : x ∉ Q := hn
        exact hx (by simp [B, extendForm, extendField, hn']))]
    simp [tsum_fintype, B, extendForm, extendField]
  refine ⟨hi.integral_prod_left.congr hs, ?_⟩
  rw [L2.inner_def, integral_congr_ae hB, integral_prod _ hi, integral_congr_ae hs]

omit [IsProbabilityMeasure μ] in
private theorem scalar_pair_integral (v a : FunL2 μ) (F : LocalFun (Site t w) n)
    (V : Config (Site t w) n → ℂ) (hv : v =ᵐ[μ] V) (ha : a =ᵐ[μ] F.val) :
    Integrable (fun q => star (V q) * F.val q) μ ∧
      ⟪v, a⟫_ℂ = ∫ q, star (V q) * F.val q ∂μ := by
  have he : (fun q => ⟪v q, a q⟫_ℂ) =ᵐ[μ] fun q => star (V q) * F.val q := by
    filter_upwards [hv, ha] with q hq hq'
    rw [hq, hq', RCLike.inner_apply]
    exact mul_comm _ _
  refine ⟨(L2.integrable_inner v a).congr he, ?_⟩
  rw [L2.inner_def, integral_congr_ae he]

variable {β : ℝ}

/-- The free adjoint lifts with the Gibbs crossing-bond drift. -/
theorem lift_generator (hn : 0 < n) (hβ : 0 ≤ β) (hμ : IsGibbsLaw β μ)
    (o : Site t w) (m : ℕ) (f h : FunL2 (rangeFreeLaw (n := n) β (square o m)))
    (d : FormL2 (rangeFreeLaw (n := n) β (square o m)))
    (hg : WithLp.toLp 2 (f, d) ∈ gradGraph (rangeFreeLaw β (square o m)))
    (ha : GraphAdjoint (gradGraph (rangeFreeLaw β (square o m))) d h) :
    let I := square o m
    ∃ u v : FunL2 μ,
      (u =ᵐ[μ] fun q => f (I.restrict q)) ∧
      (v =ᵐ[μ] fun q => h (I.restrict q) - (β : ℂ) * ∑ x : I, ∑ k : Fin n,
        (exteriorField I q x k : ℂ) * d (I.restrict q, x) k) ∧
      Spectrum.IsGenerator (gradGraph μ) u v := by
  dsimp only
  let I := square o m
  let ν := rangeFreeLaw (n := n) β I
  have : IsProbabilityMeasure ν := by
    rw [show ν = rangeFreeLaw β I from rfl, freeLaw_eq hn β I]
    apply Bg.CostSmooth.normalizedLaw_probability hn
    unfold FormCalc.pairPotential
    fun_prop
  have hle := (marginal_comparison hn hβ μ hμ o m).1
  let A := pullLp (E := ℂ) (Finset.measurable_restrict I) ENNReal.ofReal_ne_top hle
  let D := formLift I ENNReal.ofReal_ne_top hle d
  let u := A f
  let v := A h - (β : ℂ) • drift I ENNReal.ofReal_ne_top hle d
  let V (q : Config (Site t w) n) := h (I.restrict q) - (β : ℂ) * ∑ x : I, ∑ k : Fin n,
    (exteriorField I q x k : ℂ) * d (I.restrict q, x) k
  have hv : v =ᵐ[μ] V := by
    filter_upwards [Lp.coeFn_sub (A h) ((β : ℂ) • drift I ENNReal.ofReal_ne_top hle d),
      pullLp_ae _ ENNReal.ofReal_ne_top hle h,
      Lp.coeFn_smul (β : ℂ) (drift I ENNReal.ofReal_ne_top hle d),
      drift_ae I ENNReal.ofReal_ne_top hle d] with q h₁ h₂ h₃ h₄
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, V] at h₁ h₃ ⊢
    rw [h₁, h₂, h₃, h₄]
  refine ⟨u, v, pullLp_ae _ ENNReal.ofReal_ne_top hle f, hv,
    D, lift_graph I ENNReal.ofReal_ne_top hle hg, ?_⟩
  apply adjoint_of_local
  intro F a e hF hE
  obtain ⟨hsi, hs⟩ := scalar_pair_integral v a F V hv hF
  obtain ⟨hdi, hd⟩ := form_pair_integral I ENNReal.ofReal_ne_top hle d F e hE
  rw [hs, hd]
  let B (q : Config (Site t w) n) :=
    star (V q) * F.val q - ∑ x : I, ⟪d (I.restrict q, x), F.grad q x⟫_ℂ
  have hBi : Integrable B μ := hsi.sub hdi
  have hB (η : Config (Site t w) n) :
      (∫ q, B (glue I q η) ∂condLaw β I η) = 0 := by
    have hr (q : Config I n) : I.restrict (glue I q η) = q := by
      funext x
      simp [glue]
    have hw := conditional_weak β hn o m η (PointDual.restrictTest I η F) hg ha
    dsimp only at hw
    simp only [PointDual.restrictTest_val, PointDual.restrictTest_grad] at hw
    simpa only [B, V, hr, exteriorField_glue] using hw
  have hFub := CondLawFubini.proof n t w hn β μ I (hμ.2 I) ℂ B hBi
  have hz : (∫ q, B q ∂μ) = 0 := by rw [← hFub.2.2]; simp [hB]
  change (∫ q, star (V q) * F.val q -
    ∑ x : I, ⟪d (I.restrict q, x), F.grad q x⟫_ℂ ∂μ) = 0 at hz
  rw [integral_sub hsi hdi, sub_eq_zero] at hz
  exact hz

end FreeHeat

theorem PointFreeGenerator.proof : PointFreeGenerator.Stmt := by
  intro n t w hn _ _ β hβ μ _ hμ o m
  dsimp only
  intro f h d hg ha
  exact FreeHeat.lift_generator (by omega) hβ.le hμ o m f h d hg ha

end SigmaModel
