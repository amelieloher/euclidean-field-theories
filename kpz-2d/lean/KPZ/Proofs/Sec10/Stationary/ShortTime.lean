module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.Growth
public import KPZ.Statements.Window
import KPZ.Proofs.Sec08.StationaryRemoval
import KPZ.Proofs.Sec08.BoundedInput.ProductMass
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The all-free comparison for the short-time branch of Proposition 10.4,
Step 3 of its proof. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.StationaryProof

open Foundations

public theorem short_time_exp_moment (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ≥0∞}, 8 ≤ l → l < ⊤ →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
      ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ →
      ∀ {H : Ω → Height}, Measurable H → P.map H = μ →
        Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P →
      ∀ {t : ℝ}, 0 < t → t ≤ 2 → ∀ y : Plane,
      let R := fun ω => smoothedHeight 1 (flow η d v ξ 0 t (H ω) ω) y -
        smoothedHeight (t + 1) (H ω) y
      AEMeasurable R P ∧ (∫⁻ ω, ENNReal.ofReal (Real.exp |R ω|) ∂P) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hrem⟩ := removal_partStationary η Cw hw₁ 1 one_pos
  refine ⟨C, hC, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ d v hw μ hμ H hH hmap hind t ht ht₂ y
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hT : 0 < t + 1 := by positivity
  have hsupp := StationaryProof.start_support hl hlt hμ hH hmap
  have hper := hsupp.mono fun _ h => h.1
  have hc : P.map (center l ∘ H) = μ := by
    rw [← hmap]
    apply Measure.map_congr
    filter_upwards [hsupp] with ω hω
    simp [center, hω.2]
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 (t + 1) hT l hl hlt y
  let ν := (κ ×ₖ Kernel.const Height (Measure.dirac y)).comap H hH
  have hν : ∀ᵐ ω ∂P, ν ω = (maximiser (t + 1) (H ω) y).prod (Measure.dirac y) := by
    filter_upwards [hper] with ω hω
    simp only [ν, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply, hκeq _ hω]
  let I := Icc (0 : ℝ) t
  let M := pathMass η d v ξ I 0 (t + 1) ν 1
  let R (ω : Ω) := smoothedHeight 1 (flow η d v ξ 0 t (H ω) ω) y -
    smoothedHeight (t + 1) (H ω) y
  have hsmooth (s : ℝ) : Measurable (fun h : Height => smoothedHeight s h y) :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hV := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξ ht.le hH
  refine ⟨(((hsmooth 1).comp hV).sub ((hsmooth (t + 1)).comp hH)).aemeasurable, ?_⟩
  obtain ⟨_, hmom⟩ := hrem d v hw.toWindow l hl₈ hdl hlt Ω P ξ hξ μ hμ H hH hper hc
    hind t 1 t ht le_rfl ht₂ le_rfl y I measurableSet_Icc Subset.rfl ν inferInstance hν 1 (Or.inl rfl)
  have hfree := BoundedInputProof.null_path_mass (η := η) (d := d) (v := v)
    hξ.toIsWhiteNoise (J := I \ Icc 0 t) (S := t + 1) (by simp [I]) ν
  have hflow := flowMass η d v l hd hv hdl hlt Ω P ξ hξ 0 t 1 ht one_pos y
  have hperiodic := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).2.2.1
  have hmass : ∀ᵐ ω ∂P, M ω = ENNReal.ofReal (Real.exp (R ω)) := by
    filter_upwards [hflow, hper, hperiodic, hν] with ω hω hpω hvω hνω
    let V := flow η d v ξ 0 t (H ω) ω
    have hVp : IsPeriodic l V := (hvω _ hpω).1
    have hprob := (smoothedHeightCalculus V (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h
      := V) hVp)
      1 one_pos).1 y
    have he := hω (H ω) hpω (fun _ => 1) measurable_const
    simp only [sub_zero, lintegral_one, measure_univ, mul_one, one_mul] at he
    change M ω = ENNReal.ofReal (Real.exp (R ω))
    have hsubset : Icc (0 : ℝ) t ⊆ Icc 0 (t + 1) := Icc_subset_Icc_right (by linarith)
    unfold M pathMass
    rw [hνω, lintegral_prod _ ?_, inter_eq_left.mpr hsubset]
    · simp only [lintegral_dirac, Pi.one_apply, one_mul, R, he]
    · have hJ : MeasurableSet (Icc (0 : ℝ) t ∩ Icc 0 (t + 1)) :=
        measurableSet_Icc.inter measurableSet_Icc
      have hh := Measurability.measurable_inner η hd hv hl hξ.measurable_uncurry hJ
        0 (t + 1) (measurable_const (a := (1 : ℝ≥0∞)))
      have hh' := hh.comp (measurable_id.prodMk (measurable_const (a := ω)))
      change Measurable (fun z : Plane × Plane => ∫⁻ X, (1 : ℝ≥0∞) *
        ENNReal.ofReal (weight η d v ξ ((Icc 0 t ∩ Icc 0 (t + 1)) ∩ Icc 0 (t + 1)) X ω)
        ∂bridge 0 (t + 1) z.1 z.2) at hh'
      simpa only [I, inter_assoc, inter_self, Pi.one_apply, one_mul] using hh'.aemeasurable
  refine (lintegral_mono_ae ?_).trans hmom
  filter_upwards [hfree, hmass] with ω hfr hm
  change ENNReal.ofReal (Real.exp |R ω|) ≤
    (M ω / pathMass η d v ξ (I \ Icc 0 t) 0 (t + 1) ν 1 ω) ^ (2 : ℝ) +
    (M ω / pathMass η d v ξ (I \ Icc 0 t) 0 (t + 1) ν 1 ω) ^ (-1 : ℝ)
  rw [hfr, div_one, hm, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_mul]
  by_cases h : 0 ≤ R ω
  · rw [abs_of_nonneg h]
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))).trans (le_self_add)
  · rw [abs_of_neg (lt_of_not_ge h)]
    simp only [mul_neg, mul_one]
    exact le_add_self

end KPZ.StationaryProof
