module

public import KPZ.Defs.PathFunctionals
import KPZ.Proofs.Foundations.Flow.InterpolationMain.Covariances
import KPZ.Proofs.Foundations.Flow.Adapted.AdaptedPathFunctionals
import KPZ.Proofs.Foundations.Flow.Adapted.PathFunctionalMoments
import KPZ.Proofs.Foundations.Flow.Interpolation.Mass

/-!
# Adaptedness of the killing factor

On each deterministic past interval, the time integral of the normalized
pair covariance has a version measured by the noise on that interval.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {k : ℕ}

private def singlePath (X : Path) : Fin 1 → Path := fun _ => X

private theorem measurable_singlePath : Measurable singlePath :=
  Measurable.of_eval fun _ => measurable_id

omit [IsProbabilityMeasure P] in
private theorem mass_pathTest (μ : Measure Path) (r : ℝ) (ω : Ω)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2)) :
    testAt η d v ξ r (μ.map singlePath) (fun _ => 1) ω = massAt η d v ξ r μ ω := by
  let f (X : Path) : (ℝ × Path) × Ω := ((r, X), ω)
  have hf : Measurable f := (measurable_const.prodMk measurable_id).prodMk measurable_const
  let W (p : (ℝ × Path) × Ω) := weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2
  have hW : Measurable W := hw
  have hm := hW.comp hf
  unfold testAt massAt
  simp only [one_mul, Fin.prod_univ_one]
  let V : (Fin 1 → Path) → ℝ := (W ∘ f) ∘ fun X => X 0
  have hV : Measurable V := hm.comp (measurable_pi_apply 0)
  change (∫ X, V X ∂μ.map singlePath) = _
  exact integral_map measurable_singlePath.aemeasurable hV.aestronglyMeasurable

private theorem adapted_normalized_pair (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Measure Path) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 ≤ s)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) {K : ℝ}
    (hK : ∀ x, ‖torusPotential η d v l x‖ ≤ K) :
    ∃ V : Ω → ℝ, Measurable[noiseSigma ξ (Icc 0 s ×ˢ univ)] V ∧
      (fun ω => ∫ r in (0 : ℝ)..s,
        pairAt η d v ξ r μ μ ω / massAt η d v ξ r μ ω ^ 2) =ᵐ[P] V := by
  let R : Measure ℝ := volume.restrict (Icc 0 s)
  let Q : Measure ℝ := volume.restrict (Ioc 0 s)
  let G (r : ℝ) (X : Fin 2 → Path) := torusPotential η d v l (X 0 r - X 1 r)
  have hG : Measurable (Function.uncurry G) := by
    let H (i : Fin 2) (p : ℝ × (Fin 2 → Path)) := (p.2 i, p.1)
    have hH (i : Fin 2) : Measurable (H i) :=
      ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst
    have hh (i : Fin 2) : Measurable ((fun p : Path × ℝ => p.1 p.2) ∘ H i) :=
      continuous_eval.measurable.comp (hH i)
    exact hc.comp ((hh 0).sub (hh 1))
  have : IsFiniteMeasure (μ.map singlePath) := Measure.isFiniteMeasure_map _ _
  obtain ⟨_, V₁, hm₁, h₁⟩ := adaptedPathFunctionals η d v l hd hv hdl Ω P ξ hξ 1
    (μ.map singlePath) (fun _ _ => 1) measurable_const ⟨1, fun _ _ => abs_one.le⟩ s hs
  obtain ⟨_, V₂, hm₂, h₂⟩ := adaptedPathFunctionals η d v l hd hv hdl Ω P ξ hξ 2
    (pairLaw μ μ) G hG ⟨K, fun _ _ => hK _⟩ s hs
  let M (p : ℝ × Ω) := massAt η d v ξ p.1 μ p.2
  let L (p : ℝ × Ω) := pairAt η d v ξ p.1 μ μ p.2
  let F (p : ℝ × Ω) := L p / M p ^ 2
  let U (p : ℝ × Ω) := V₂ p / V₁ p ^ 2
  have hmM : Measurable M := InterpolationProof.measurable_mass μ hw
  have hmL : Measurable L := InterpolationProof.measurable_pair μ μ hw hc
  have hmF : Measurable F := hmL.div (hmM.pow_const 2)
  have he₁ : M =ᵐ[R.prod P] V₁ := by
    let A (p : ℝ × Ω) := testAt η d v ξ p.1 (μ.map singlePath) (fun _ => 1) p.2
    have e (p : ℝ × Ω) : M p = A p := (mass_pathTest μ p.1 p.2 hw).symm
    have he : M =ᵐ[R.prod P] A := ae_of_all (R.prod P) e
    exact he.trans h₁
  have he₂ : (fun p : ℝ × Ω => pairAt η d v ξ p.1 μ μ p.2) =ᵐ[R.prod P] V₂ := by
    let A (p : ℝ × Ω) := testAt η d v ξ p.1 (pairLaw μ μ) (G p.1) p.2
    let g (p : (ℝ × Ω) × (Fin 2 → Path)) := (p.1.1, p.2)
    have hg : Measurable g := measurable_fst.fst.prodMk measurable_snd
    let G' (p : ℝ × Ω) := G p.1
    have hG' : Measurable (Function.uncurry G') := by
      change Measurable (Function.uncurry G ∘ g)
      exact hG.comp hg
    have htest : Measurable A :=
      measurable_pathTest hw (pairLaw μ μ) measurable_fst measurable_snd hG'
    suffices he : L =ᵐ[R.prod P] A from he.trans h₂
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmL htest)).2
    obtain ⟨_, hC⟩ := pathFunctionalMoments η d v l hd hv hdl 0 1 s le_rfl hs
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 s) measurableSet_Icc] with r hr
    filter_upwards [((hC Ω P ξ hξ 0 r le_rfl hr.1 hr.2).2 μ inferInstance).1] with ω hp
    have hi : Integrable (fun X => weight η d v ξ (Icc 0 r) X ω) μ := by
      by_contra hn
      exact hp.ne' (integral_undef hn)
    exact (pair_as_pathTest μ μ hc hK hi hi).symm
  have heR : F =ᵐ[R.prod P] U := by
    filter_upwards [he₁, he₂] with p e₁ e₂
    change L p / M p ^ 2 = V₂ p / V₁ p ^ 2
    change L p = V₂ p at e₂
    rw [e₁, e₂]
  have he : F =ᵐ[Q.prod P] U :=
    heR.filter_mono
      (ae_mono (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl))
  have hmU : Measurable[(inferInstance : MeasurableSpace ℝ).prod (noiseSigma ξ (Icc 0 s ×ˢ univ))] U := hm₂.div (hm₁.pow_const 2)
  have hmV : Measurable[noiseSigma ξ (Icc 0 s ×ˢ univ)] (fun ω => ∫ r, U (r, ω) ∂Q) := by
    let : MeasurableSpace Ω := noiseSigma ξ (Icc 0 s ×ˢ univ)
    exact (hmU.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨_, hmV, ?_⟩
  have hle : noiseSigma ξ (Icc 0 s ×ˢ univ) ≤ (inferInstance : MeasurableSpace Ω) :=
    iSup₂_le fun _ _ => hξ.measurable_uncurry.of_uncurry_left.comap_le
  have hmU' : Measurable U := hmU.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono hle)) le_rfl
  have hset : MeasurableSet {p : ℝ × Ω | F p = U p} := measurableSet_eq_fun hmF hmU'
  have he_swapped : ∀ᵐ ω ∂P, ∀ᵐ r ∂Q, F (r, ω) = U (r, ω) :=
    (Measure.ae_ae_comm (p := fun r ω => F (r, ω) = U (r, ω)) hset).1
      (Measure.ae_ae_of_ae_prod he)
  filter_upwards [he_swapped] with ω hω
  rw [intervalIntegral.integral_of_le hs]
  exact integral_congr_ae hω

public theorem adapted_killing (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Fin k → Measure Path) [∀ a, IsProbabilityMeasure (μ a)] (θ : Fin k → ℝ)
    {s : ℝ} (hs : 0 ≤ s)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) {K : ℝ}
    (hK : ∀ x, ‖torusPotential η d v l x‖ ≤ K) :
    ∃ Z : Ω → ℝ, Measurable[noiseSigma ξ (Icc 0 s ×ˢ univ)] Z ∧
      killing η d v ξ μ θ s =ᵐ[P] Z := by
  choose V hmV heV using fun a : Fin k => adapted_normalized_pair hξ hd hv hdl (μ a) hs hw hc hK
  refine ⟨fun ω => Real.exp (-∑ a, θ a * V a ω), ?_, ?_⟩
  · let : MeasurableSpace Ω := noiseSigma ξ (Icc 0 s ×ˢ univ)
    exact (Finset.measurable_sum _ fun a _ => (hmV a).const_mul (θ a)).neg.exp
  filter_upwards [ae_all_iff.2 heV] with ω hω
  simp only [killing, hω]

end KPZ.Foundations.InterpolationMain
