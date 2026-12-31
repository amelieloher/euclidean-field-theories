module

public import SigmaModel.Proofs.Point.WaveLayer.FibreBound
public import SigmaModel.Proofs.Point.WaveLayer.Collar
public import SigmaModel.Proofs.Point.ConditionalWave.ConditionalWave
public import SigmaModel.Proofs.Tools.SphereBasics.Box

/-! RangeWaveLayer (L7423–L7427): disintegrate the finite wave bound and integrate its square. -/

public section

open MeasureTheory Filter
open scoped ENNReal ENat
namespace SigmaModel.WaveLayer

open Bg FormCalc ConditionalWave CostAdjoint

open Classical in
private theorem mask_energy {ι : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] {n : ℕ} {ν : Measure (Config ι n)} [SFinite ν]
    (J : Finset ι) (B : Set ι) (hB : B ⊆ J) (d : FormL2 ν) :
    ENNReal.ofReal (‖siteMask B d‖ ^ 2) =
      ∫⁻ q, ∑ x : J, ENNReal.ofReal (‖if x.val ∈ B then d (q,x.val) else 0‖ ^ 2) ∂ν := by
  let F (z : Config ι n × ι) := if z.2 ∈ B then d z else 0
  have hF : Measurable F := (Lp.stronglyMeasurable d).measurable.indicator
    (measurable_snd (Set.to_countable B).measurableSet)
  rw [lp_lintegral_sq]
  have he : (∫⁻ z, ENNReal.ofReal (‖siteMask B d z‖ ^ 2) ∂ν.prod Measure.count) =
      ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂ν.prod Measure.count :=
    lintegral_congr_ae ((siteMask_ae B d).mono fun z hz => congrArg
      (fun v => ENNReal.ofReal (‖v‖ ^ 2)) hz)
  rw [he, lintegral_prod _ (hF.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro q
  rw [lintegral_count]
  have hsub : Function.support (fun x => ENNReal.ofReal (‖F (q,x)‖ ^ 2)) ⊆ (J : Set ι) := by
    intro x hx
    by_contra hn
    exact hx (by simp [F, show x ∉ B from fun h => hn (hB h)])
  rw [← tsum_subtype_eq_of_support_subset hsub, tsum_fintype]
  rfl

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n
local notation "fibreLaw" => condLaw β

private theorem supported_fibre (A I : Finset (Site t w)) (hAI : A ⊆ I)
    (F : Config A n → ℂ) (hF : Measurable F) (η : Ω) (fI : FunL2 (fibreLaw I η))
    (hfI : fI =ᵐ[fibreLaw I η] fun q => F (A.restrict (glue I q η))) :
    RangeSupported (I.attach.filter fun x => x.val ∈ A) fI := by
  let S := I.attach.filter fun x => x.val ∈ A
  let e : A → S := fun a => ⟨⟨a, hAI a.property⟩, by simp [S]⟩
  refine ⟨fun q => F (fun a => q (e a)), hF.comp (Measurable.of_eval fun _ =>
    measurable_pi_apply _), ?_⟩
  filter_upwards [hfI] with q hq
  rw [hq]
  congr 1
  funext a
  exact glue_of_mem q η (hAI a.property)

open Classical in
private def boundary (I : Finset (Site t w)) : Set (Site t w) :=
  {y | y ∈ I ∧ ∃ z ∉ I, siteDist y z = 1}

private theorem boundary_subset (I : Finset (Site t w)) : boundary I ⊆ (I : Set (Site t w)) :=
  fun _ h => h.1

open Classical in
private theorem boundary_weight (I : Finset (Site t w)) :
    rangeInner I = fun x => if x ∈ boundary I then 1 else 0 := by
  funext x
  by_cases hx : x ∈ boundary I <;> simp [rangeInner, boundary] at hx ⊢

private theorem fibre_bound (hn : 3 ≤ n) (hβ : 0 < β)
    (A I : Finset (Site t w)) (b : ℝ) (hb : 1 ≤ b) (hcol : RangeCollar A I b)
    (η : Ω) (fI : FunL2 (fibreLaw I η))
    (hfI : RangeSupported (I.attach.filter fun x => x.val ∈ A) fI)
    (WI : ℝ → RangeState (fibreLaw I η) →L[ℂ] RangeState (fibreLaw I η))
    (hWI : IsWaveGroup (gradGraph (fibreLaw I η)) WI)
    (s : ℝ) (hs : |s| ≤ b/4) :
    ‖siteMask {x : I | x.val ∈ boundary I}
      (WI (s/√β) (WithLp.toLp 2 (fI,0))).snd‖ ≤
      (Real.exp 1 / 4) ^ (2 * ⌈b⌉₊) * ‖fI‖ := by
  let : IsProbabilityMeasure (fibreLaw I η) := isProbabilityMeasure_condLaw (by omega) β I η
  let ρ (x : I) : ℕ∞ := if A.Nonempty then rangeRadius A x.val else ⊤
  have hρ (x y : I) (h : bondCount Subtype.val x y ≠ 0) : ρ x ≤ ρ y + 1 := by
    by_cases hA : A.Nonempty
    · simpa [ρ, hA] using radius_bond hA x y h
    · simp [ρ, hA]
  have hS (x : I) (hx : x ∈ I.attach.filter fun x => x.val ∈ A) : ρ x = 0 := by
    have hxA := (Finset.mem_filter.mp hx).2
    simp [ρ, show A.Nonempty from ⟨x.val, hxA⟩, radius_zero hxA]
  have hB (x : I) (hx : x.val ∈ boundary I) : (⌈b⌉₊ : ℕ∞) ≤ ρ x := by
    by_cases hA : A.Nonempty
    · simp only [ρ, hA, ite_eq_left, ENat.natCast_le_natCast]
      exact radius_boundary hA hcol x hx.2
    · simp [ρ, hA]
  obtain ⟨k, hk⟩ := (LawInstances.proof n t w (by omega) β).1 I η
  have hν : fibreLaw I η = expLaw (fun u => pairPotential β
      (bondCount (Subtype.val : I → Site t w)) (exteriorField I η) u + k) := by
    simpa [withDensity_one] using hk (fun _ => 0) continuous_const
  have he := finite_layer (ν := fibreLaw I η) β k hβ hn
    (bondCount Subtype.val) (exteriorField I η)
    (fun x y => ⟨Tools.bondCount_symm _ _ _, Tools.bondCount_nonneg _ _ _⟩)
    (Tools.bondCount_row_le_four Subtype.val Subtype.val_injective)
    hν (conditional_closed (by omega) β I η) WI hWI ρ hρ _ hS _ _ hB fI hfI s
  exact he.trans (mul_le_mul_of_nonneg_right (factorial_collar hb hs) (norm_nonneg _))

open Classical in
private noncomputable def boundaryEnergy (I : Finset (Site t w)) (d : FormL2 μ)
    (q : Ω) : ℝ≥0∞ :=
  ∑ x : I, ENNReal.ofReal (‖if x.val ∈ boundary I then d (q,x.val) else 0‖ ^ 2)

omit [IsProbabilityMeasure μ] in
private theorem boundaryEnergy_measurable (I : Finset (Site t w)) (d : FormL2 μ) :
    Measurable (boundaryEnergy I d) := by
  classical
  unfold boundaryEnergy
  apply Finset.measurable_sum
  intro x _
  by_cases hx : x.val ∈ boundary I
  · simp only [hx, ite_eq_left]
    exact (((Lp.stronglyMeasurable d).measurable.comp
      (measurable_id.prodMk measurable_const)).norm.pow_const 2).ennreal_ofReal
  · simp [hx]

omit [IsProbabilityMeasure μ] in
private theorem fibre_energy (hn : 0 < n) (I : Finset (Site t w)) (d : FormL2 μ) (η : Ω)
    (dI : FormL2 (fibreLaw I η))
    (hrep : dI =ᵐ[(fibreLaw I η).prod Measure.count] fun z =>
      d (glue I z.1 η,z.2.val)) :
    (∫⁻ q, boundaryEnergy I d (glue I q η) ∂fibreLaw I η) =
      ENNReal.ofReal (‖siteMask {x : I | x.val ∈ boundary I} dI‖ ^ 2) := by
  classical
  let : IsProbabilityMeasure (fibreLaw I η) := isProbabilityMeasure_condLaw hn β I η
  rw [mask_energy Finset.univ _ (by simp) dI]
  apply lintegral_congr_ae
  filter_upwards [(Measure.ae_ae_of_ae_prod hrep).mono fun _ h => Measure.ae_count_iff.mp h]
    with q hq
  let e : (Finset.univ : Finset I) ≃ I := Equiv.subtypeUnivEquiv Finset.mem_univ
  unfold boundaryEnergy
  rw [← Equiv.sum_comp e (fun x : I =>
    ENNReal.ofReal (‖if x.val ∈ boundary I then d (glue I q η,x.val) else 0‖ ^ 2))]
  apply Finset.sum_congr rfl
  intro x _
  simp [e, hq x.val]
  rfl

private theorem ambient_energy (hc : RangeConditionalWave.Stmt)
    (hn : 3 ≤ n) (hβ : 0 < β) (hμ : Bg.IsGibbsLaw β μ)
    (A I : Finset (Site t w)) (b : ℝ) (hb : 1 ≤ b) (hcol : RangeCollar A I b)
    (W : ℝ → RangeState μ →L[ℂ] RangeState μ)
    (hW : IsWaveGroup (partialGraph μ (I : Set _)) W)
    (f : FunL2 μ) (hf : RangeSupported A f) (s : ℝ) (hs : |s| ≤ b/4) :
    ‖siteMask (boundary I) (W (s/√β) (WithLp.toLp 2 (f,0))).snd‖ ≤
      (Real.exp 1 / 4) ^ (2 * ⌈b⌉₊) * ‖f‖ := by
  let K := (Real.exp 1 / 4) ^ (2 * ⌈b⌉₊)
  let d := (W (s/√β) (WithLp.toLp 2 (f,0))).snd
  have hK : 0 ≤ K := by positivity
  obtain ⟨F, hF, hfF⟩ := hf
  have hcond := hc n t w hn β μ hμ I W hW f (s/√β)
  have hfibre :
      ∀ᵐ η ∂μ, (∫⁻ q, boundaryEnergy I d (glue I q η) ∂fibreLaw I η) ≤
        ENNReal.ofReal (K^2) * ∫⁻ q, ENNReal.ofReal (‖f (glue I q η)‖^2) ∂fibreLaw I η := by
    filter_upwards [hcond, ae_glue (by omega) I (hμ.2 I) hfF] with η hη hfη
    let : IsProbabilityMeasure (fibreLaw I η) :=
      isProbabilityMeasure_condLaw (by omega) β I η
    obtain ⟨fI, hfI, hWI⟩ := hη
    obtain ⟨WI, hWIgroup, _⟩ := WaveGroup.proof (FunL2 (fibreLaw I η))
      (FormL2 (fibreLaw I η)) _ (conditional_closed (by omega) β I η)
    have hsupp := supported_fibre A I hcol.1 F hF η fI (hfI.trans hfη)
    have hbnd := fibre_bound hn hβ A I b hb hcol η fI hsupp WI hWIgroup s hs
    have hrep := (hWI WI hWIgroup).2
    rw [fibre_energy (by omega) I d η _ hrep]
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hbnd 2)).trans_eq ?_
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), lp_lintegral_sq]
    congr 1
    exact lintegral_congr_ae (hfI.mono fun q h => congrArg
      (fun z => ENNReal.ofReal (‖z‖^2)) h)
  have hsq : ENNReal.ofReal (‖siteMask (boundary I) d‖^2) ≤
      ENNReal.ofReal ((K*‖f‖)^2) := by
    rw [mask_energy I _ (boundary_subset I)]
    change (∫⁻ q, boundaryEnergy I d q ∂μ) ≤ _
    rw [← lintegral_cond I (by omega) (hμ.2 I)
      (boundaryEnergy I d) (boundaryEnergy_measurable I d)]
    refine (lintegral_mono_ae hfibre).trans_eq ?_
    rw [lintegral_const_mul _ (by
      have hm := ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal
      obtain ⟨κ, _, hκ⟩ := CondUpdateKernel.proof n t w (by omega) β I
      have he (η : Ω) := lintegral_map (μ := fibreLaw I η) hm
        (continuous_glue I η).measurable
      have he' : (fun η => ∫⁻ q, ENNReal.ofReal (‖f (glue I q η)‖^2) ∂fibreLaw I η) =
          fun η => ∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂κ η := by
        funext η
        rw [hκ, condUpdate, he η]
      rw [he']
      exact hm.lintegral_kernel (κ := κ))]
    rw [lintegral_cond I (by omega) (hμ.2 I) _
      ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal,
      ← lp_lintegral_sq, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsq)

/-- L7423–L7427, the boundary layer for a scalar L² input. -/
theorem layer_of (hc : RangeConditionalWave.Stmt) : RangeWaveLayer.Stmt := by
  intro n t w hn _ _ β hβ μ _ hμ A I b hb hcol W hW f hf s hs
  rw [boundary_weight, weighted_indicator]
  exact ENNReal.ofReal_le_ofReal (ambient_energy hc hn hβ hμ A I b hb hcol W hW f hf s hs)

end SigmaModel.WaveLayer

namespace SigmaModel

theorem RangeWaveLayer.proof_of (hPF : FormCalc.PartialFibre.Stmt)
    (hPC : FormCalc.PartialGraphClosed.Stmt) : RangeWaveLayer.Stmt :=
  WaveLayer.layer_of (RangeConditionalWave.proof_of hPF hPC)

end SigmaModel


