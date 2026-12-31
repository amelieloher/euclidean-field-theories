module

public import KPZ.Statements.Foundations.StationaryShift
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import KPZ.Proofs.Common.Noise

/-! # Recovering the full noise law from future restrictions -/

open Filter MeasurableSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.Foundations.StationaryShift

public theorem cutoff_tendsto : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
  tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop

private theorem truncate_tendsto {l : ℝ≥0∞} (f : NoiseSpace l) :
    Tendsto (fun n : ℕ => restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) atTop (𝓝 f) := by
  let A (n : ℕ) := Ici (-(n : ℝ)) ×ˢ (univ : Set Plane)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_Ici.prod MeasurableSet.univ
  let G (n : ℕ) (p : ℝ × Plane) := ‖(A n).indicator f p - f p‖ₑ ^ (2 : ℝ)
  let g (p : ℝ × Plane) := ‖f p‖ₑ ^ (2 : ℝ)
  have hGmeas (n : ℕ) : AEMeasurable (G n) (spaceTimeMeasure l) :=
    (((Lp.memLp f).indicator (hA n)).aemeasurable.sub (Lp.memLp f).aemeasurable).enorm.pow_const _
  have hGle (n : ℕ) : G n ≤ᵐ[spaceTimeMeasure l] g := by
    refine ae_of_all _ fun p => ?_
    by_cases hp : p ∈ A n <;> simp [G, g, hp]
  have hgfin : ∫⁻ p, g p ∂spaceTimeMeasure l ≠ ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (μ := spaceTimeMeasure l) (f := (f : ℝ × Plane → ℝ)) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ∞) (Lp.aestronglyMeasurable f)).1 (Lp.memLp f).eLpNorm_lt_top
    simpa [g] using h.ne
  have hGlim : Tendsto (fun n => ∫⁻ p, G n p ∂spaceTimeMeasure l) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0) g hGmeas hGle hgfin
      (ae_of_all _ fun p => ?_)
    · simpa only [lintegral_zero] using h
    · apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_tendsto.eventually (eventually_le_atBot p.1)] with n hn
      have hp : p ∈ A n := ⟨hn, trivial⟩
      simp [G, hp]
  have he (n : ℕ) :
      ‖restrictTest (A n) f - f‖ₑ = (∫⁻ p, G n p ∂spaceTimeMeasure l) ^ (1 / 2 : ℝ) := by
    rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (restrictTest (A n) f) f, KPZ.restrictTest_ae (hA n) f] with p
      hp hq
    rw [hp]
    change ‖restrictTest (A n) f p - f p‖ₑ ^ (2 : ℝ) = G n p
    rw [hq]
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  change Tendsto (fun n => ‖restrictTest (A n) f - f‖ₑ) atTop (𝓝 0)
  simp_rw [he]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hGlim

private theorem noise_tendsto {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (f : NoiseSpace l) :
    TendstoInMeasure P (fun n : ℕ => ξ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f)) atTop (ξ f) := by
  have h := tendstoInMeasure_of_tendsto_Lp
    ((Noise.whiteNoiseToL2 hξ).continuous.tendsto f |>.comp (truncate_tendsto f))
  exact h.congr (fun _ => Noise.whiteNoiseToL2_ae_eval hξ _) (Noise.whiteNoiseToL2_ae_eval hξ _)

private theorem finite_noise_tendsto {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (Q : Finset (NoiseSpace l)) :
    TendstoInMeasure P (fun (n : ℕ) ω (f : Q) => ξ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) ω)
      atTop (fun ω (f : Q) => ξ f ω) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  classical
  let E (n : ℕ) (f : Q) := {ω | ε ≤ dist
    (ξ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) ω) (ξ f ω)}
  have hsum : Tendsto (fun n => ∑ f : Q, P (E n f)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun (f : Q) _ =>
        tendstoInMeasure_iff_dist.1 (noise_tendsto hξ (f : NoiseSpace l)) ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono (t := ⋃ f : Q, E n f) ?_).trans (measure_iUnion_fintype_le P _)
  intro ω hω
  by_contra hn
  have hall (f : Q) : dist (ξ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) ω) (ξ f ω) < ε :=
    lt_of_not_ge fun hf => hn (mem_iUnion.2 ⟨f, hf⟩)
  exact (not_lt_of_ge hω) ((dist_pi_lt_iff hε).2 hall)

private theorem joint_tendsto {Ω B : Type} [MeasurableSpace Ω] [TopologicalSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (Q : Finset (NoiseSpace l)) {X : Ω → B} (hX : Measurable X) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (X ω, fun f : Q => ξ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) ω))
      atTop (fun ω => (X ω, fun f : Q => ξ f ω)) (fun _ => P) P := by
  have hm (n : ℕ) : Measurable (fun ω =>
      (X ω, fun f : Q => ξ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) ω)) :=
    hX.prodMk (measurable_pi_iff.2 fun _ => Noise.measurable_eval hξ _)
  have hm' : Measurable (fun ω => (X ω, fun f : Q => ξ f ω)) :=
    hX.prodMk (measurable_pi_iff.2 fun _ => Noise.measurable_eval hξ _)
  refine ⟨fun n => (hm n).aemeasurable, hm'.aemeasurable, ?_⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hlim⟩ := ((finite_noise_tendsto hξ Q).comp hns).exists_seq_tendsto_ae
  refine ⟨ms, (tendstoInDistribution_of_ae_tendsto (fun n => (hm (ns (ms n))).aemeasurable)
    hm'.aemeasurable ?_).tendsto⟩
  filter_upwards [hlim] with ω hω
  exact tendsto_const_nhds.prodMk_nhds hω

/-- Equality of every sufficiently early future restriction implies equality for all noise tests. -/
public theorem full_joint_of_truncated {Ω B : Type} [MeasurableSpace Ω] [TopologicalSpace B]
    [MeasurableSpace B] [BorelSpace B] [PseudoMetrizableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞}
    {ξ ζ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (hζ : IsWhiteNoise l ζ P)
    {X Y : Ω → B} (hX : Measurable X) (hY : Measurable Y)
    (hcut : ∀ᶠ n : ℕ in atTop,
      P.map (fun ω => (X ω, fun f : NoiseSpace l => ξ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) ω)) =
      P.map (fun ω => (Y ω, fun f : NoiseSpace l => ζ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) ω))) :
    P.map (fun ω => (X ω, fun f : NoiseSpace l => ξ f ω)) =
      P.map (fun ω => (Y ω, fun f : NoiseSpace l => ζ f ω)) := by
  classical
  have hm (W : Ω → B) (hW : Measurable W) (χ : NoiseSpace l → Ω → ℝ)
      (hχ : IsWhiteNoise l χ P) (g : NoiseSpace l → NoiseSpace l) :
      Measurable (fun ω => (W ω, fun f : NoiseSpace l => χ (g f) ω)) :=
    hW.prodMk (measurable_pi_iff.2 fun _ => Noise.measurable_eval hχ _)
  have hleft : Measurable (fun ω => (X ω, fun f => ξ f ω)) := hm X hX ξ hξ id
  have hright : Measurable (fun ω => (Y ω, fun f => ζ f ω)) := hm Y hY ζ hζ id
  have : IsProbabilityMeasure (P.map (fun ω => (X ω, fun f => ξ f ω))) :=
    (Measure.isProbabilityMeasure_map_iff hleft.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (fun ω => (Y ω, fun f => ζ f ω))) :=
    (Measure.isProbabilityMeasure_map_iff hright.aemeasurable).2 inferInstance
  let C : Set (Set B) := {s | MeasurableSet s}
  let D := measurableCylinders (fun _ : NoiseSpace l => ℝ)
  have hD : IsCountablySpanning D :=
    ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, iUnion_const _⟩
  refine ext_of_generate_finite (image2 (· ×ˢ ·) C D)
    (generateFrom_eq_prod generateFrom_measurableSet generateFrom_measurableCylinders
      isCountablySpanning_measurableSet hD).symm
    (isPiSystem_measurableSet.prod (isPiSystem_measurableCylinders (α := fun _ : NoiseSpace l => ℝ))) ?_ (by simp)
  rintro _ ⟨S, hS, _, hD', rfl⟩
  obtain ⟨Q, R, hR, rfl⟩ := (mem_measurableCylinders _).1 hD'
  let read (p : B × (NoiseSpace l → ℝ)) : B × (Q → ℝ) :=
    (p.1, fun f => p.2 f)
  have hread : Measurable read :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_snd)
  have h₁ := joint_tendsto hξ Q hX
  have h₂ := joint_tendsto hζ Q hY
  have hsame : ∀ᶠ n : ℕ in atTop,
      P.map (fun ω => (X ω, fun f : Q => ξ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) ω)) =
      P.map (fun ω => (Y ω, fun f : Q => ζ (restrictTest (Ici (-(n : ℝ)) ×ˢ univ) f) ω)) := by
    filter_upwards [hcut] with n hn
    have he := congrArg (Measure.map read) hn
    rw [Measure.map_map hread (hm X hX ξ hξ _), Measure.map_map hread (hm Y hY ζ hζ _)] at he
    exact he
  have hchange : ∀ᶠ n : ℕ in atTop,
      (⟨_, Measure.isProbabilityMeasure_map_iff (h₁.forall_aemeasurable n) |>.2 inferInstance⟩ :
        ProbabilityMeasure (B × (Q → ℝ))) =
      ⟨_, Measure.isProbabilityMeasure_map_iff (h₂.forall_aemeasurable n) |>.2 inferInstance⟩ :=
    hsame.mono fun _ hn => Subtype.ext hn
  have hp := tendsto_nhds_unique (X := ProbabilityMeasure (B × (Q → ℝ)))
    (h₁.tendsto.congr' hchange) h₂.tendsto
  have he := congrArg (fun p : ProbabilityMeasure (B × (Q → ℝ)) =>
    (p : Measure (B × (Q → ℝ))) (S ×ˢ R)) hp
  simp only [ProbabilityMeasure.coe_mk] at he
  change (P.map (read ∘ fun ω => (X ω, fun f => ξ f ω))) (S ×ˢ R) =
    (P.map (read ∘ fun ω => (Y ω, fun f => ζ f ω))) (S ×ˢ R) at he
  rw [Measure.map_apply (hread.comp hleft) (hS.prod hR),
      Measure.map_apply (hread.comp hright) (hS.prod hR)] at he
  change (P.map (fun ω => (X ω, fun f => ξ f ω))) (S ×ˢ cylinder Q R) =
    (P.map (fun ω => (Y ω, fun f => ζ f ω))) (S ×ˢ cylinder Q R)
  rw [Measure.map_apply hleft (hS.prod hR.cylinder), Measure.map_apply hright (hS.prod hR.cylinder)]
  exact he

end KPZ.Foundations.StationaryShift
