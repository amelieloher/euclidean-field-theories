module

public import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Defs.Gradient
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Exterior polynomial tests and conditional integrals (L7407–L7412)

Polynomial density on the exterior and the resampling identity imply that a
square-integrable function whose exterior polynomial moments vanish has zero
conditional mean.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal

namespace SigmaModel.FormCalc.PartialFibre

open Bg

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
  (Q : Finset (Site t w))

local notation "Ω" => Config (Site t w) n
local notation "X" => Config {x : Site t w // x ∉ Q} n

private theorem measurable_exterior : Measurable (exterior Q : Ω → X) :=
  Measurable.of_eval fun x => measurable_pi_apply x.val

private theorem dense_polynomial {ι : Type} [Countable ι]
    (m : Measure (Config ι n)) [IsFiniteMeasure m] :
    Dense {f : FunL2 m | ∃ (S : Finset ι) (p : MvPolynomial (S × Fin n) ℂ),
      f =ᵐ[m] spinPolynomial S p} := by
  intro f
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨S, p, hp⟩ := PolyDense.proof ι ℂ n m f (Lp.memLp f) ε hε
  have hLp := (PolyDense.continuous_spinPolynomial S p).memLp_of_hasCompactSupport
    (μ := m) (p := 2) (HasCompactSupport.of_compactSpace _)
  let g := hLp.toLp (spinPolynomial S p)
  refine ⟨g, ⟨S, p, hLp.coeFn_toLp⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, Lp.norm_def]
  apply ENNReal.toReal_lt_of_lt_ofReal
  exact hp.trans_eq' (eLpNorm_congr_ae (by
    filter_upwards [Lp.coeFn_sub g f, hLp.coeFn_toLp] with q hq hg
    rw [hq, Pi.sub_apply, hg]))

/-- Exterior polynomial moments determine the pairing against every exterior L² test. -/
theorem integral_exterior_test_zero (G : Ω → ℂ) (hG : MemLp G 2 μ)
    (hpoly : ∀ (S : Finset {x : Site t w // x ∉ Q}) (p : MvPolynomial (S × Fin n) ℂ),
      (∫ q, star (spinPolynomial S p (exterior Q q)) * G q ∂μ) = 0)
    (f : X → ℂ) (hf : MemLp f 2 (μ.map (exterior Q))) :
    (∫ q, star (f (exterior Q q)) * G q ∂μ) = 0 := by
  let m := μ.map (exterior Q)
  have hm : MeasurePreserving (exterior Q : Ω → X) μ m := ⟨measurable_exterior Q, rfl⟩
  let A : FunL2 m →ₗᵢ[ℂ] FunL2 μ := Lp.compMeasurePreservingₗᵢ ℂ _ hm
  let g := hG.toLp G
  have hclosed : IsClosed {u : FunL2 m | ⟪A u, g⟫_ℂ = 0} :=
    isClosed_eq (A.continuous.inner continuous_const) continuous_const
  have hzero (u : FunL2 m) : ⟪A u, g⟫_ℂ = 0 := by
    refine closure_minimal ?_ hclosed (dense_polynomial m u)
    rintro u ⟨S, p, hu⟩
    have ha : A u =ᵐ[μ] fun q => spinPolynomial S p (exterior Q q) :=
      (Lp.coeFn_compMeasurePreserving u hm).trans (hm.quasiMeasurePreserving.ae_eq_comp hu)
    change ⟪A u, g⟫_ℂ = 0
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (hpoly S p)
    filter_upwards [ha, hG.coeFn_toLp] with q hq hg
    rw [hq, hg, RCLike.inner_apply']
    rfl
  have ha : A (hf.toLp f) =ᵐ[μ] fun q => f (exterior Q q) :=
    (Lp.coeFn_compMeasurePreserving _ hm).trans
      (hm.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have h := hzero (hf.toLp f)
  rw [L2.inner_def] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [ha, hG.coeFn_toLp] with q hq hg
  rw [hq, hg, RCLike.inner_apply']
  rfl

private noncomputable def join (ξ : X) (q : Config Q n) : Ω :=
  fun x => if hx : x ∈ Q then q ⟨x, hx⟩ else ξ ⟨x, hx⟩

private theorem join_measurable :
    Measurable (fun z : X × Config Q n => join Q z.1 z.2) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ Q
  · simp only [join, dite_eq_left hx]
    exact (measurable_pi_apply (⟨x, hx⟩ : Q)).comp
      (measurable_snd : Measurable (Prod.snd : X × Config Q n → Config Q n))
  · simp only [join, dite_eq_right hx]
    exact (measurable_pi_apply (⟨x, hx⟩ : {x : Site t w // x ∉ Q})).comp
      (measurable_fst : Measurable (Prod.fst : X × Config Q n → X))

private theorem join_glue (η : Ω) (q : Config Q n) :
    join Q (exterior Q η) q = glue Q q η := by
  funext x
  by_cases hx : x ∈ Q <;> simp [join, exterior, glue, hx]

private theorem exterior_glue (η : Ω) (q : Config Q n) :
    exterior Q (glue Q q η) = exterior Q η := by
  funext x
  exact glue_of_notMem q η x.property

/-- Vanishing square-integrable exterior polynomial moments implies vanishing conditional mean
under any finite-region invariant Gibbs update. -/
theorem conditional_integral_zero_of_exterior_polynomials (hn : 0 < n) (β : ℝ)
    (hμ : μ.bind (condUpdate β Q) = μ) (G : Ω → ℂ) (hGm : Measurable G) (hG : MemLp G 2 μ)
    (hpoly : ∀ (S : Finset {x : Site t w // x ∉ Q}) (p : MvPolynomial (S × Fin n) ℂ),
      (∫ q, star (spinPolynomial S p (exterior Q q)) * G q ∂μ) = 0) :
    ∀ᵐ η ∂μ, (∫ q, G (glue Q q η) ∂condLaw β Q η) = 0 := by
  classical
  obtain ⟨κ, hκ, hκe⟩ := CondLawKernel.proof n t w hn β Q
  let := hκ
  let m := μ.map (exterior Q)
  let H (ξ : X) : ℂ := ∫ q, G (join Q ξ q) ∂κ ξ
  have hHm : StronglyMeasurable H :=
    (hGm.comp (join_measurable Q)).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hHe (η : Ω) : H (exterior Q η) = ∫ q, G (glue Q q η) ∂condLaw β Q η := by
    simp only [H, hκe, join_glue]
  have hGi := hG.integrable (by norm_num)
  have hH : Integrable H m := by
    apply (integrable_map_measure hHm.aestronglyMeasurable (measurable_exterior Q).aemeasurable).mpr
    simpa only [Function.comp_def, hHe] using
      (CondLawFubini.proof n t w hn β μ Q hμ ℂ G hGi).2.1
  have hz : H =ᵐ[m] 0 := by
    apply hH.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro P hP _
    let f : X → ℂ := P.indicator (fun _ => 1)
    have hf : MemLp f 2 m := (memLp_const (1 : ℂ)).indicator hP
    have hzero := integral_exterior_test_zero Q G hG hpoly f hf
    let K (q : Ω) := f (exterior Q q) * G q
    have hK : Integrable K μ := by
      refine hGi.norm.mono' ?_ (.of_forall fun q => ?_)
      · exact (((measurable_const.indicator hP).comp (measurable_exterior Q)).mul
          hGm).aestronglyMeasurable
      · by_cases hq : exterior Q q ∈ P <;> simp [K, f, hq]
    have hKzero : (∫ q, K q ∂μ) = 0 := by
      refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) hzero
      by_cases hq : exterior Q q ∈ P <;> simp [K, f, hq]
    have hF := (CondLawFubini.proof n t w hn β μ Q hμ ℂ K hK).2.2
    have hKe (η : Ω) : (∫ q, K (glue Q q η) ∂condLaw β Q η) =
        f (exterior Q η) * H (exterior Q η) := by
      simp only [K, exterior_glue, hHe, integral_const_mul]
    rw [hKzero] at hF
    simp_rw [hKe] at hF
    rw [← integral_indicator hP]
    have hI : P.indicator H = fun ξ => f ξ * H ξ := by
      funext ξ
      by_cases hξ : ξ ∈ P <;> simp [f, hξ]
    rw [hI, integral_map (measurable_exterior Q).aemeasurable]
    · exact hF
    · exact ((measurable_const.indicator hP).mul hHm.measurable).aestronglyMeasurable
  filter_upwards [ae_of_ae_map (measurable_exterior Q).aemeasurable hz] with η hη
  rw [← hHe]
  exact hη

end SigmaModel.FormCalc.PartialFibre
