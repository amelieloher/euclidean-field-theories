module

public import Phi44.Proofs.P1.OU.OrderedObservations
public import Phi44.Proofs.P1.OU.PathLimit
public import Phi44.Proofs.P1.OU.InitialVariance
public import Phi44.Proofs.P1.OU.TestedPaths
public import Phi44.Statements.Foundations.P1b.Dynamics

/-!
# From scalar observations to convergence of continuous paths

Group every finite linear combination of time-coordinate observations
into a chronological list of Schwartz tests. The initial and increment
moments then give the path-space conclusion using Step 1.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal ENNReal

namespace Phi44.Proofs

/-- A tested linear path agrees at every time with the corresponding
distribution evaluation outside one null set. -/
public theorem ou_linear_testedPath_eval_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {Φ : ℝ → Ω → RealDistribution} {η ν : ℝ}
    (h : IsLinearSolution η ν ξ Φ P) {n : ℕ} (f : Fin n → SchwartzTestFn) :
    ∀ᵐ w ∂P, ∀ (s : ℝ≥0) (j : Fin n), (show C(ℝ≥0, Fin n → ℝ) from testedPath Φ f w) s j = Φ s w (f j) := by
  filter_upwards [h.continuous] with w hw s j
  have hc : Continuous (fun t : ℝ≥0 => fun i => Φ t w (f i)) :=
    continuous_pi fun i => (hw (f i)).comp_continuous continuous_subtype_val (fun _ => NNReal.coe_nonneg _)
  unfold testedPath toPath
  erw [dite_eq_left hc]
  rfl

/-- A one-time linear test is a.e.-measurable by evaluation of its
tested path. -/
public theorem ou_linear_marginal_aestronglyMeasurable
    (hLaw : LinearDynamicsUniqueLaw.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {Φ : ℝ → Ω → RealDistribution} {η ν : ℝ}
    (h : IsLinearSolution η ν ξ Φ P) (s : ℝ≥0) (f : SchwartzTestFn) :
    AEStronglyMeasurable (fun w => Φ s w f) P := by
  have hp := (hLaw.2 η ν h.mobility_pos h.stiffness_pos Ω P ξ Φ h Ω P ξ Φ h 1 (fun _ => f)).1
  have he := ((measurable_pi_apply (0 : Fin 1)).comp (ContinuousMap.measurable_eval s)).comp_aemeasurable hp
  exact he.aestronglyMeasurable.congr ((ou_linear_testedPath_eval_ae h (fun _ : Fin 1 => f)).mono
    fun w hw => hw s 0)

private theorem ou_rescaledTested_sum_smul
    {Ω : Type*} {φ : ℝ → Ω → Field} (R : ℝ) (s : ℝ) (w : Ω)
    {n : ℕ} (f : Fin n → SchwartzTestFn) (c : Fin n → ℝ)
    (hi : ∀ j, Integrable (fun y => f j y * (R * φ (R ^ 2 * s) w (floorSite R y)))) :
    rescaledTested φ R (∑ j, c j • f j) s w = ∑ j, c j * rescaledTested φ R (f j) s w := by
  unfold rescaledTested
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  simp only [integral_const_mul]

private theorem ou_tendsto_coe_pos_atTop : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let r : Ioi (0 : ℝ) := ⟨max 1 b, zero_lt_one.trans_le (le_max_left _ _)⟩
  filter_upwards [eventually_ge_atTop r] with u hu
  exact (le_max_right _ _).trans hu

/-- The finite-observation characteristic limit and the moment bounds
imply convergence of the rescaled tested paths. -/
public theorem ou_observation_paths_limit
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (φ : ℝ → Ω → Field) {ξ' : (ℝ × Space → ℝ) → Ω' → ℝ} {Φ : ℝ → Ω' → RealDistribution}
    {η ν : ℝ} (hΦ : IsLinearSolution η ν ξ' Φ P') (hLaw : LinearDynamicsUniqueLaw.Stmt)
    {n : ℕ} (f : Fin n → SchwartzTestFn)
    (hReg : ∀ R > (0 : ℝ), ∀ j, ∀ᵐ w ∂P,
      (∀ s : ℝ, 0 ≤ s → Integrable (fun y : Space => f j y * (R * φ (R ^ 2 * s) w (floorSite R y)))) ∧
        Continuous fun s : ℝ≥0 => rescaledTested φ R (f j) s w)
    (hm : ∀ R : Ioi (0 : ℝ), AEMeasurable (rescaledPath φ R f) P)
    (h0 : ∃ C : ℝ≥0, ∀ R : Ioi (0 : ℝ), ∫⁻ w, ‖(show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f w) 0‖ₑ ^ 2 ∂P ≤ C)
    (h4 : ∀ T : ℕ, ∃ C : ℝ≥0, ∀ R : Ioi (0 : ℝ), ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      ∫⁻ w, ‖(show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f w) t - (show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f w) s‖ₑ ^ 4 ∂P ≤ C * edist s t ^ 2)
    (hChar : ∀ (K : ℕ) (t : ℕ → ℝ≥0), Monotone t → ∀ g : ℕ → SchwartzTestFn,
      Tendsto (ouCriticalObservationChar φ P K t g) atTop (𝓝 (ouLinearObservationChar Φ P' K t g))) :
    TendstoInDistribution (fun R : Ioi (0 : ℝ) => rescaledPath φ R f) atTop (testedPath Φ f) (fun _ => P) P' := by
  have hΦm := (hLaw.2 η ν hΦ.mobility_pos hΦ.stiffness_pos Ω' P' ξ' Φ hΦ Ω' P' ξ' Φ hΦ n f).1
  apply ou_tendstoInDistribution_of_moments_charFun _ _ hm hΦm univ univ_mem
  · obtain ⟨C, hC⟩ := h0
    exact ⟨C, fun R _ => hC R⟩
  · intro T
    obtain ⟨C, hC⟩ := h4 T
    exact ⟨C, fun R _ => hC R⟩
  · intro I a
    let t := ouOrderedTimes I
    let c := ouOrderedWeights I a
    let g := fun k => ∑ j : Fin n, c k j • f j
    have hh := (hChar I.card t (ou_ordered_times_mono I) g).comp ou_tendsto_coe_pos_atTop
    have hZ : (fun w => ∑ k : I × Fin n, a k * (show C(ℝ≥0, Fin n → ℝ) from testedPath Φ f w) k.1 k.2) =ᵐ[P']
        fun w => ∑ k ∈ range I.card, Φ (t (k + 1)) w (g k) := by
      filter_upwards [ou_linear_testedPath_eval_ae hΦ f] with w hw
      rw [ou_ordered_observation_sum I a]
      refine sum_congr rfl fun k _ => ?_
      simp only [g, t, c, hw, map_sum, map_smul, smul_eq_mul]
    have hX (R : Ioi (0 : ℝ)) :
        (fun w => ∑ k : I × Fin n, a k * (show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f w) k.1 k.2) =ᵐ[P]
          fun w => ∑ k ∈ range I.card, rescaledTested φ R (g k) (t (k + 1)) w := by
      filter_upwards [eventually_all.mpr (hReg R R.2)] with w hw
      have hcon : Continuous (fun s : ℝ≥0 => fun j => rescaledTested φ R (f j) s w) :=
        continuous_pi fun j => (hw j).2
      rw [ou_ordered_observation_sum I a]
      refine sum_congr rfl fun k _ => ?_
      rw [ou_rescaledTested_sum_smul _ _ _ f _ (fun j => (hw j).1 _ (NNReal.coe_nonneg _))]
      simp only [t, c, ou_rescaledPath_apply hcon]
    let E := fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)
    have hZE := integral_congr_ae (hZ.mono fun _ hw => congrArg E hw)
    change _ = ouLinearObservationChar Φ P' I.card t g at hZE
    rw [← hZE] at hh
    refine hh.congr fun R => ?_
    exact (integral_congr_ae ((hX R).mono fun _ hw => congrArg E hw)).symm

end Phi44.Proofs
