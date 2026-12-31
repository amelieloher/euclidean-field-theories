module

public import Phi44.Statements.P1b.MobilityLimit
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.Foundations.P1b.Dynamics

/-!
# Parameters of the equilibrium dynamics

The mobility and stiffness estimates used in the proof of Theorem D
(`paper/phi44.tex`, lines 210–212 and 4932).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Phi44.Proofs

private theorem tunedEventually_and {A B : TunedSetup → Prop}
    (hA : TunedSetup.Eventually A) (hB : TunedSetup.Eventually B) :
    TunedSetup.Eventually (fun D => A D ∧ B D) := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hA, hB] with k hkA hkB
  filter_upwards [hkA, hkB] with b hbA hbB
  intro hb ho
  filter_upwards [hbA hb ho, hbB hb ho] with θ hθA hθB
  intro Q hQ hr
  filter_upwards [hθA Q hQ hr, hθB Q hQ hr] with C hCA hCB
  exact hCA.and hCB

private theorem eventuallyPositive :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g := self_mem_nhdsWithin

private theorem existsTunedSetup {A : TunedSetup → Prop} (h : TunedSetup.Eventually A) :
    ∃ D, A D := by
  unfold TunedSetup.Eventually at h
  obtain ⟨k, hk⟩ := h.exists
  obtain ⟨n, hn⟩ := eventually_atTop.mp hk
  let b := 2 * n + 1
  have hb : 0 < b := by dsimp [b]; omega
  have hodd : Odd b := ⟨n, rfl⟩
  obtain ⟨θ, hθ, hθA⟩ := (eventuallyPositive.and (hn b (by dsimp [b]; omega) hb hodd)).exists
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 ((b : ℝ) ^ 2 / θ))
  let Q := 2 * q
  have hq1 : (1 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have hQ : 0 < Q := by
    have : 0 < q := by exact_mod_cast ((zero_lt_one : (0 : ℝ) < 1).trans hq1)
    dsimp [Q]
    omega
  have hs : (q : ℝ) ≤ (Q : ℝ) ^ 2 := by
    push_cast [Q]
    nlinarith
  have hr : IsDepthRatio b θ Q :=
    ⟨hθ, hQ, ⟨q, two_mul q⟩, ((le_max_right _ _).trans_lt hq).le.trans hs⟩
  obtain ⟨C, hC⟩ := (hθA Q hQ hr).exists
  obtain ⟨K, hK⟩ := hC.exists
  exact ⟨⟨k, b, θ, Q, C, K, hb, hQ⟩, hK⟩

/-- Existence of the stationary equation's solution on some probability space,
with the critical law as its initial law. -/
private theorem ou_criticalSolution_exists
    (hNoise : LatticeNoiseWithInitialField.Stmt)
    {g : ℝ} (hLaw : IsProbabilityMeasure (criticalLaw g))
    (hsmall : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ₀ : Ω → Field),
      IsWhiteNoise latticeNoiseIntensity ξ P → HasLaw φ₀ (criticalLaw g) P →
      IndepFun φ₀ (noiseLpCoordinates latticeNoiseIntensity ξ) P →
      ∃ φ : ℝ → Ω → Field, φ 0 = φ₀ ∧ IsCriticalLangevin g ξ φ P) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : (ℝ × Site → ℝ) → Ω → ℝ)
      (φ : ℝ → Ω → Field), IsProbabilityMeasure P ∧ IsCriticalLangevin g ξ φ P := by
  obtain ⟨Ω, mΩ, P, ξ, φ₀, hP, hξ, hφ₀, hi⟩ := hNoise (criticalLaw g) hLaw
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := hP
  obtain ⟨φ, _, hφ⟩ := hsmall Ω P ξ φ₀ hξ hφ₀ hi
  exact ⟨Ω, mΩ, P, ξ, φ, hP, hφ⟩

private theorem ou_inverseMobility_eq
    {g : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {φ : ℝ → Ω → Field} {P : Measure Ω}
    (hZero : symbolAtInfinity φ P 0 = 0)
    (hLimit : Tendsto (fun R : ℝ => (R : ℂ) ^ 2 * dynSymbol φ P R 0)
      atTop (𝓝 ((criticalMobility g)⁻¹ : ℂ)))
    (hDyn : Tendsto (fun R : ℝ => alphaSymbol φ P R 0) atTop (𝓝 (dynInverseMobility φ P))) :
    dynInverseMobility φ P = (criticalMobility g)⁻¹ := by
  apply tendsto_nhds_unique hDyn
  have h := (Complex.continuous_re.tendsto ((criticalMobility g)⁻¹ : ℂ)).comp hLimit
  simpa [Function.comp_def, alphaSymbol, hZero, pow_two, Complex.mul_re] using h

private theorem eventuallyBelow {d : ℝ} (hd : 0 < d) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, g < d :=
  mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨d, hd, fun _ hg => hg.2⟩

private theorem eventuallyFromSmall {A : ℝ → Prop}
    (h : ∃ d > (0 : ℝ), ∀ g ∈ Set.Ioo 0 d, A g) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, A g := by
  obtain ⟨d, hd, hA⟩ := h
  filter_upwards [eventuallyPositive, eventuallyBelow hd] with g hg hgd
  exact hA g ⟨hg, hgd⟩

private noncomputable def mobilitySlope : ℝ := Real.log (4 / 3) / (8 * Real.pi ^ 2)
private noncomputable def stiffnessSlope : ℝ := 1 / (48 * Real.pi ^ 2)

private theorem stiffnessSlope_lt_mobilitySlope : stiffnessSlope < mobilitySlope := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  norm_num at h
  have hπ : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos _
  unfold stiffnessSlope mobilitySlope
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right h hπ.le, hπ]

private theorem inverseAndStiffnessEstimates
    (hLimit : MobilityEqLimit.Stmt) (hMob : Mobility.Stmt) (hVol : InfiniteVolume.Stmt)
    (hFlow : CriticalFlow.Stmt) (hStiff : FlowStiffnessEq.Stmt) (hData : TunedFlowExists.Stmt)
    (hExists : CriticalLangevinExists.Stmt) (hNoise : LatticeNoiseWithInitialField.Stmt)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < criticalMobility g ∧ StiffnessDefined g ∧
      |(criticalMobility g)⁻¹ - (1 + mobilitySlope * g)| ≤ ε * g ∧
      |stiffness g - (1 + stiffnessSlope * g)| ≤ ε * g := by
  obtain ⟨D, ⟨CB, _, bound⟩, expand, limits, ⟨CV, hCV, vol⟩,
      ⟨c, _, CF, hCF, flow⟩, stiff, data⟩ :=
    existsTunedSetup (tunedEventually_and hMob.1
      (tunedEventually_and hMob.2 (tunedEventually_and hVol.1
      (tunedEventually_and hVol.2
      (tunedEventually_and hFlow (tunedEventually_and hStiff hData))))))
  let K := 1 + CV + CF + |mobilitySlope| * CF
  have hK : 0 < K := by dsimp [K]; positivity
  have hd : 0 < min (1 / CF) (ε / (2 * K)) := lt_min (by positivity) (by positivity)
  have he := expand (ε / 4) (by positivity)
  filter_upwards [bound, he, limits, vol, flow, stiff, data, eventuallyFromSmall hLimit,
    eventuallyFromSmall hExists, eventuallyPositive, eventuallyBelow hd] with
    g hb he hl hv hf hs ht hm hx hg hgd
  obtain ⟨T⟩ := ht
  obtain ⟨Ω, mΩ, P, ξ, φ, hP, hφ⟩ :=
    ou_criticalSolution_exists hNoise hm.1.isProbabilityMeasure_criticalLaw hx.2
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := hP
  have hzero := (hl T Ω P ξ φ hφ).2.2.2.2.2.2
  have hη := ou_inverseMobility_eq hzero (hm.2.2 Ω P ξ φ hφ).2 (hb T Ω P ξ φ hφ).2.1
  have hband : (1 : ℝ) ∈ Set.Icc (D.ell 0) (D.ell (0 + 1)) := by
    have hb' : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
    simpa [TunedSetup.ell] using hb'
  have hExp : |(criticalMobility g)⁻¹ - alphaSymbol φ P 1 0 -
      mobilitySlope * T.critG 0| ≤ (ε / 4) * T.critG 0 := by
    rw [← hη]
    exact he T Ω P ξ φ hφ 0 1 hband
  have hz : (0 : Fin 4 → ℝ) ∈ brillouinZone := by
    exact ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le, fun _ => Real.pi_pos.le⟩
  have hh := (hv T Ω P ξ φ hφ 0 hz).1 1 1 zero_lt_one le_rfl
  have hα : |alphaSymbol φ P 1 0 - 1| ≤ CV * g ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hh.2.2.2.2.1)]
    simpa using hh.2.2.2.2.2
  obtain ⟨_, hCoup, _, _, _, _, _, ν, hν, _, hνerr⟩ := hf.2 T
  have hνeq : ν = stiffness g := tendsto_nhds_unique hν (hs.2.2 T)
  have hsmallF : CF * g < 1 := by
    have hh := hgd.trans_le (min_le_left _ _)
    exact (lt_div_iff₀' hCF).mp hh
  have hsmallK : K * g < ε / 2 := by
    have hh : g < ε / (2 * K) := hgd.trans_le (min_le_right _ _)
    rw [← div_div] at hh
    exact (lt_div_iff₀' hK).mp hh
  have hcoupUpper : T.critG 0 ≤ 2 * g := by
    have h := (abs_le.mp hCoup).2
    nlinarith only [h, mul_lt_mul_of_pos_right hsmallF hg]
  have hνle : |stiffness g - (1 + stiffnessSlope * g)| ≤ CF * g ^ 2 := by
    rw [← hνeq, stiffnessSlope]
    convert hνerr using 2; ring
  have hFle : CF ≤ K := by
    dsimp [K]
    linarith only [hCV, mul_nonneg (abs_nonneg mobilitySlope) hCF.le]
  have hνeps : CF * g ^ 2 ≤ ε * g := by
    have h := mul_le_mul_of_nonneg_right hFle hg.le
    nlinarith only [mul_lt_mul_of_pos_right (h.trans_lt hsmallK) hg,
      mul_pos hε hg]
  refine ⟨hm.2.1, hs.2.1, ?_, hνle.trans hνeps⟩
  calc
    |(criticalMobility g)⁻¹ - (1 + mobilitySlope * g)| =
        |((criticalMobility g)⁻¹ - alphaSymbol φ P 1 0 - mobilitySlope * T.critG 0) +
          ((alphaSymbol φ P 1 0 - 1) + mobilitySlope * (T.critG 0 - g))| := by ring_nf
    _ ≤ |(criticalMobility g)⁻¹ - alphaSymbol φ P 1 0 - mobilitySlope * T.critG 0| +
          (|alphaSymbol φ P 1 0 - 1| + |mobilitySlope * (T.critG 0 - g)|) :=
        (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ ≤ ε * g := by
      rw [abs_mul]
      have hprod := mul_le_mul_of_nonneg_left hCoup (abs_nonneg mobilitySlope)
      have hExp' := hExp.trans (mul_le_mul_of_nonneg_left hcoupUpper (by positivity))
      have hK' := mul_lt_mul_of_pos_right hsmallK hg
      calc
        _ ≤ (ε / 4) * (2 * g) + (CV * g ^ 2 + |mobilitySlope| * (CF * g ^ 2)) :=
          add_le_add hExp' (add_le_add hα hprod)
        _ ≤ ε / 2 * g + K * g * g := by
          dsimp [K]
          nlinarith only [sq_nonneg g, mul_nonneg hCF.le (sq_nonneg g)]
        _ ≤ ε * g := by linarith only [hK']

private theorem inverseExpansion {a ε g y : ℝ} (ha : 0 ≤ a)
    (hε : 0 < ε) (hg : 0 < g) (hy : 0 < y)
    (hgsmall : g < min (1 / ε) (ε / (4 * (1 + a ^ 2))))
    (he : |y⁻¹ - (1 + a * g)| ≤ ε / 4 * g) :
    |y - (1 - a * g)| ≤ ε * g := by
  have hn := (abs_le.mp he).1
  have hgε := (lt_div_iff₀ hε).mp (hgsmall.trans_le (min_le_left _ _))
  have hyinv : 1 / 2 ≤ y⁻¹ := by
    linarith only [hn, hgε, mul_nonneg ha hg.le]
  have hyBound : y ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right hyinv hy.le
    rw [inv_mul_cancel₀ hy.ne'] at hh
    linarith
  have hd : 0 < 4 * (1 + a ^ 2) := by positivity
  have hgQuad := (lt_div_iff₀ hd).mp (hgsmall.trans_le (min_le_right _ _))
  have hquad : (a * g) ^ 2 ≤ ε / 4 * g := by
    nlinarith only [mul_lt_mul_of_pos_right hgQuad hg, sq_nonneg g]
  have hga : a * g < 1 := by
    have hεg : ε * g < 1 := by linarith only [hgε]
    nlinarith only [hquad, hεg, sq_nonneg (a * g - 1)]
  have heq : y - (1 - a * g) =
      y * ((a * g) ^ 2 - (1 - a * g) * (y⁻¹ - (1 + a * g))) := by
    field_simp [hy.ne']
    ring
  have hk : |1 - a * g| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hga.le)]
    exact sub_le_self _ (mul_nonneg ha hg.le)
  rw [heq, abs_mul, abs_of_nonneg hy.le]
  calc
    _ ≤ y * (|(a * g) ^ 2| + |(1 - a * g) * (y⁻¹ - (1 + a * g))|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hy.le
    _ ≤ y * (ε / 4 * g + ε / 4 * g) := by
      rw [abs_of_nonneg (sq_nonneg _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hquad ((mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans
          (by simpa only [one_mul] using he))) hy.le
    _ ≤ ε * g := by
      have hh := mul_le_mul_of_nonneg_right hyBound
        (show 0 ≤ ε / 4 * g + ε / 4 * g by positivity)
      linarith only [hh]

/-- The mobility expansion and the strict diffusivity bound in Theorem D. -/
public theorem ou_parameter_estimates
    (hLimit : MobilityEqLimit.Stmt) (hMob : Mobility.Stmt) (hVol : InfiniteVolume.Stmt)
    (hFlow : CriticalFlow.Stmt) (hStiff : FlowStiffnessEq.Stmt) (hData : TunedFlowExists.Stmt)
    (hExists : CriticalLangevinExists.Stmt) (hNoise : LatticeNoiseWithInitialField.Stmt) :
    ∃ g₀ > (0 : ℝ),
      (∀ g ∈ Set.Ioo 0 g₀, 0 < criticalMobility g ∧ StiffnessDefined g ∧
        criticalMobility g * stiffness g < 1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ g₀ ∧ ∀ g ∈ Set.Ioo 0 δ,
        |criticalMobility g - (1 - Real.log (4 / 3) / (8 * Real.pi ^ 2) * g)| ≤ ε * g := by
  have hEst := fun (e : ℝ) (he : 0 < e) =>
    inverseAndStiffnessEstimates hLimit hMob hVol hFlow hStiff hData hExists hNoise he
  let e := (mobilitySlope - stiffnessSlope) / 4
  have he : 0 < e := by dsimp [e]; linarith only [stiffnessSlope_lt_mobilitySlope]
  obtain ⟨g₀, hg₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hEst e he)
  refine ⟨g₀, hg₀, ?_, ?_⟩
  · intro g hg
    obtain ⟨hη, hν, hInv, hSt⟩ := hsmall hg
    have hgap := mul_pos (show 0 < mobilitySlope - stiffnessSlope - 2 * e by
      dsimp [e]; linarith only [stiffnessSlope_lt_mobilitySlope]) hg.1
    have hc : stiffness g < (criticalMobility g)⁻¹ := by
      linarith only [hgap, (abs_le.mp hInv).1, (abs_le.mp hSt).2]
    have hp := mul_lt_mul_of_pos_left hc hη
    rw [mul_inv_cancel₀ hη.ne'] at hp
    exact ⟨hη, hν, hp⟩
  · intro ε hε
    have ha : 0 ≤ mobilitySlope :=
      (show 0 < stiffnessSlope by unfold stiffnessSlope; positivity).le.trans
        stiffnessSlope_lt_mobilitySlope.le
    have hεsmall : 0 < min (1 / ε) (ε / (4 * (1 + mobilitySlope ^ 2))) :=
      lt_min (by positivity) (by positivity)
    have h := (hEst (ε / 4) (by positivity)).and (eventuallyBelow hεsmall)
    obtain ⟨d, hd, hBound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    refine ⟨min d g₀, lt_min hd hg₀, min_le_right _ _, ?_⟩
    intro g hg
    obtain ⟨⟨hη, _, hErr, _⟩, hgs⟩ := hBound
      (show g ∈ Set.Ioo 0 d from ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩)
    exact inverseExpansion ha hε hg.1 hη hgs hErr

/-- The domain conditions and existence claims in Theorem D. -/
public theorem ou_solution_domains
    (hLimit : MobilityEqLimit.Stmt) (hExists : CriticalLangevinExists.Stmt)
    (hNoise : LatticeNoiseWithInitialField.Stmt) (hLinear : LinearDynamicsExists.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
      CriticalLawWellDefined g ∧ StiffnessDefined g ∧ 0 < criticalMobility g ∧
      FreeFieldCovarianceIntegrable.Stmt ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : (ℝ × Site → ℝ) → Ω → ℝ)
        (φ : ℝ → Ω → Field), IsProbabilityMeasure P ∧ IsCriticalLangevin g ξ φ P) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : (ℝ × Space → ℝ) → Ω → ℝ)
        (Φ : ℝ → Ω → RealDistribution),
        IsProbabilityMeasure P ∧ IsLinearSolution (criticalMobility g) (stiffness g) ξ Φ P) := by
  obtain ⟨d, hd, hSmall⟩ := hLimit
  obtain ⟨e, he, hExist⟩ := hExists
  refine ⟨min d e, lt_min hd he, fun g hg => ?_⟩
  have ⟨hD, hη, _⟩ := hSmall g ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩
  have ⟨hLaw, hSol⟩ := hExist g ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩
  exact ⟨hLaw, ⟨hD.stiffness_pos, hD.tendsto_stiffness⟩, hη, hLinear.1,
    ou_criticalSolution_exists hNoise hD.isProbabilityMeasure_criticalLaw hSol,
    hLinear.2 _ _ hη hD.stiffness_pos⟩

end Phi44.Proofs
