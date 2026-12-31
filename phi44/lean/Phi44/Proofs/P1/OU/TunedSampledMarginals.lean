module

public import Phi44.Proofs.P1.OU.SampledMarginalCoupling
public import Phi44.Proofs.P1.OU.TorusCoupling
public import Phi44.Proofs.P1.OU.CriticalMarginalMoments
import Phi44.Proofs.P1.DynExist.Tuned

/-!
# The volume limit for finitely many sampled lattice observations

Along the common-noise torus coupling, the sampled spin-wave tests
converge to the corresponding summable tests of the critical process.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped ENNReal NNReal

namespace Phi44.Proofs

open DynExist

/-- A tail of the coupled tori has the joint characteristic limit for
all fixed-scale sampled observations. -/
public theorem ou_tuned_sampled_marginals
    (hDyn : CriticalDynamicsTorusLimit.Stmt) (hEx : TorusLangevinExists.Stmt)
    (hRev : TorusLangevinStationaryReversible.Stmt) (hRest : RestrictNoiseIsWhite.Stmt)
    (hCrit : CriticalPoint.Stmt) (hPoisson : TorusPoissonSummation.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Ioo 0 g₀, ∀ {D : TunedSetup}, 1 < D.b →
      ∀ T : TunedFlow D g, Tendsto T.lam atTop (𝓝 (criticalMass g)) →
      ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
        IsStationaryProcess φ P →
      ∃ (I : ℕ → ℕ) (u : ∀ M, ℝ → Ω × Rnd → TorusField (D.side (I M))),
        Tendsto I atTop atTop ∧
        (∀ M, IsTorusLangevinSolution (D.side (I M)) (T.lam (I M)) g (T.gibbs (I M))
          (restrictNoise (D.side (I M)) (liftNoise ξ)) (u M) (P.prod rnd)) ∧
        ∀ {R B : ℝ}, 0 < R → B < Real.pi * R →
          ∀ (K : ℕ) (t : ℕ → ℝ≥0) (f : ℕ → SchwartzTestFn),
          (∀ j ∈ range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ≤ B) →
          Tendsto (fun M => ∫ w, Complex.exp (((∑ k ∈ range K, ∑ j,
            ouSampledCoeff (f k) R j * wave j (u M (R ^ 2 * t (k + 1)) w)).re : ℂ) * Complex.I) ∂P.prod rnd)
            atTop (𝓝 (∫ w, Complex.exp (((∑ k ∈ range K, ∑' x : Site,
              ouSampleWeight (f k) R x * φ (R ^ 2 * t (k + 1)) w x : ℝ) : ℂ) * Complex.I) ∂P)) := by
  obtain ⟨d, hd, hc⟩ := ou_tuned_dynamics_coupled hDyn hEx hRev hRest
  obtain ⟨e, he, hMom⟩ := ou_critical_spin_second_moment hCrit
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro g hg D hb T hMass hConv Ω _ P _ ξ φ hφ hstat
  have hg₁ : g ∈ Ioo 0 d := ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩
  have hg₂ : g ∈ Ioo 0 e := ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩
  obtain ⟨N, u, hu, hLim⟩ := hc g hg₁ hb T hMass hConv P ξ φ hφ
  obtain ⟨C, hC⟩ := gibbs_moment_bound D.side T.lam g hConv 1
  obtain ⟨N', hN'⟩ := eventually_atTop.mp (hC.and (eventually_ge_atTop (1 : ℕ)))
  let I := fun M => (M + N') + N
  let v := fun M => u (M + N')
  have hI : Tendsto I atTop atTop := (tendsto_add_atTop_nat N).comp (tendsto_add_atTop_nat N')
  refine ⟨I, v, hI, fun M => hu (M + N'), ?_⟩
  intro R B hR hBand K t f hSup
  let P' := P.prod rnd
  let r := fun k : Fin K => R ^ 2 * (t (k + 1) : ℝ)
  let X := fun M (k : Fin K) x w => v M (r k) w (toTorusSite (D.side (I M)) x)
  let Y := fun (k : Fin K) (x : Site) (w : Ω × Rnd) => φ (r k) w.1 x
  have hR₀ (k : Fin K) : 0 ≤ r k := by dsimp [r]; positivity
  have hXLaw (M : ℕ) (k : Fin K) :=
    (hRev (D.side (I M)) (T.lam (I M)) g hg.1 (Ω × Rnd) P'
      (restrictNoise (D.side (I M)) (liftNoise ξ)) (v M) (hu (M + N'))).1 (r k) (hR₀ k)
  have hYL (k : Fin K) := ou_stationary_critical_hasLaw hstat hφ.initial_law (hR₀ k)
  have hYLaw (k : Fin K) : HasLaw (fun w : Ω × Rnd => φ (r k) w.1) (criticalLaw g) P' := by
    refine ⟨(hYL k).aemeasurable.comp_fst, ?_⟩
    have hm : P'.map (Prod.fst : Ω × Rnd → Ω) = P := measurePreserving_fst.map_eq
    have ha := (hYL k).aemeasurable
    rw [← hm] at ha
    change P'.map (φ (r k) ∘ Prod.fst) = _
    rw [← AEMeasurable.map_map_of_aemeasurable ha measurable_fst.aemeasurable, hm, (hYL k).map_eq]
  have hXm M k x : AEStronglyMeasurable (X M k x) P' :=
    ((measurable_pi_apply _).comp_aemeasurable (hXLaw M k).aemeasurable).aestronglyMeasurable
  have hYm k x : AEStronglyMeasurable (Y k x) P' :=
    ((measurable_pi_apply _).comp_aemeasurable (hYLaw k).aemeasurable).aestronglyMeasurable
  let B' := ENNReal.ofReal (max C (latticeGreen 0))
  have hXB M k x : (∫⁻ w, ‖X M k x w‖ₑ ^ 2 ∂P') ≤ B' := by
    let j := toTorusSite (D.side (I M)) x
    have hC' := (hN' (I M) (by dsimp [I]; omega)).1 j
    have he := (hXLaw M k).lintegral_comp (f := fun z => ‖z j‖ₑ ^ 2)
      ((measurable_pi_apply j).enorm.pow_const 2).aemeasurable
    change (∫⁻ w, ‖v M (r k) w j‖ₑ ^ 2 ∂P') ≤ _
    rw [he]
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    exact (lintegral_pow_le _ j 1 hC'.1 hC'.2).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hYB k x : (∫⁻ w, ‖Y k x w‖ₑ ^ 2 ∂P') ≤ B' := by
    have he := (hYLaw k).lintegral_comp (f := fun z => ‖z x‖ₑ ^ 2)
      ((measurable_pi_apply x).enorm.pow_const 2).aemeasurable
    change (∫⁻ w, ‖φ (r k) w.1 x‖ₑ ^ 2 ∂P') ≤ _
    rw [he]
    exact (hMom g hg₂ x).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hDiff k x : Tendsto (fun M => ∫⁻ w, ‖X M k x w - Y k x w‖ₑ ^ 2 ∂P') atTop (𝓝 0) := by
    let H := r k
    have h := (hLim H (hR₀ k) x).comp (tendsto_add_atTop_nat N')
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun M => ?_)
    exact le_iSup_of_le H (le_iSup_of_le ⟨hR₀ k, le_rfl⟩ le_rfl)
  let a := fun k : Fin K => ouSampleWeight (f k) R
  have ha (k : Fin K) := ou_sample_weight_summable (f k) hR
  have h1X (M : ℕ) (k : Fin K) (x : Site) :=
    ou_first_moment_of_second (hXm M k x) ENNReal.ofReal_lt_top (hXB M k x)
  have h1Y (k : Fin K) (x : Site) :=
    ou_first_moment_of_second (hYm k x) ENNReal.ofReal_lt_top (hYB k x)
  have hAbsX (M : ℕ) : ∀ᵐ w ∂P', ∀ k, Summable (fun x => |a k x * X M k x w|) :=
    eventually_all.mpr fun k => ou_weighted_ae_abs_summable (a k) (ha k) (X M k)
      (fun x => (h1X M k x).1) (fun x => (h1X M k x).2)
  have hAbsY : ∀ᵐ w ∂P', ∀ k, Summable (fun x => |a k x * Y k x w|) :=
    eventually_all.mpr fun k => ou_weighted_ae_abs_summable (a k) (ha k) (Y k)
      (fun x => (h1Y k x).1) (fun x => (h1Y k x).2)
  have hTest := ou_sampled_sum_char_coupled K X Y hXm hYm B' ENNReal.ofReal_lt_top hXB hYB hDiff a ha hAbsX hAbsY
  let Z := fun w => ∑ k : Fin K, ∑' x : Site, a k x * φ (r k) w x
  have hZm : AEMeasurable Z P := Finset.aemeasurable_fun_sum _ fun k _ =>
    AEMeasurable.tsum fun x => ((measurable_pi_apply x).comp_aemeasurable (hYL k).aemeasurable).const_mul _
  have hMap : (∫ w : Ω × Rnd, Complex.exp ((Z w.1 : ℂ) * Complex.I) ∂P') =
      ∫ w, Complex.exp ((Z w : ℂ) * Complex.I) ∂P := by
    let G := fun w => Complex.exp ((Z w : ℂ) * Complex.I)
    have hGc : Continuous (fun z : ℝ => Complex.exp ((z : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul_const Complex.I)
    have hG : AEMeasurable G P := hGc.measurable.comp_aemeasurable hZm
    have hm : P'.map (Prod.fst : Ω × Rnd → Ω) = P := measurePreserving_fst.map_eq
    rw [← hm] at hG
    exact (integral_map measurable_fst.aemeasurable hG.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ w, G w ∂μ) hm)
  change Tendsto _ atTop (𝓝 (∫ w, Complex.exp (((∑ k ∈ range K, ∑' x : Site,
    ouSampleWeight (f k) R x * φ (R ^ 2 * t (k + 1)) w x : ℝ) : ℂ) * Complex.I) ∂P))
  have he (w : Ω) : Z w = ∑ k ∈ range K, ∑' x : Site,
      ouSampleWeight (f k) R x * φ (R ^ 2 * t (k + 1)) w x := by
    simp only [Z, a, r, sum_range]
  simp_rw [← he, ← hMap]
  refine hTest.congr fun M => ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun w => congrArg (fun z : ℝ => Complex.exp ((z : ℂ) * Complex.I)) ?_
  rw [Complex.re_sum, sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (ou_sampled_torus_test_real hPoisson (f k) hR hBand (hSup k (mem_range.mpr k.isLt))
    (v M (r k) w)).symm

end Phi44.Proofs
