module

public import YMFlow.M1.Proofs.CondLaw.Dens
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08

/-!
# CondLaw, helper: the marginal of the triple (Statement 6.7(a), energy identity)

`law (m+1) = λ.withDensity (c^{-n} ∫ condDensity V dν)` and, by Fact 2.5(b), the density is
`e^{-H_{m+1}}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.CondLaw

open MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The density `c^{-n} ∫ condDensity V dν` of `U_{m+1}`. -/
def pd (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) : ℝ≥0∞ :=
  _root_.YMFlow.CondLaw.normFactor F m *
    ∫⁻ p, F.condDensity m hm1 V p ∂((haarField (F.side m)).prod (omegaLaw (F.side (m + 1))))

theorem measurable_pd (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) : Measurable (pd F m hm1) := by
  have hc : Measurable fun x : F.Coarse m × (F.Fine m × Ω (F.side (m + 1))) =>
      F.condDensity m hm1 x.1 x.2 := (Lib.Misc.measurable_cd F m hm1).comp measurable_swap
  exact hc.lintegral_prod_right'.const_mul _

theorem law_succ_eq (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) :
    F.law (m + 1) hm1 = (haarField (F.side (m + 1))).withDensity (pd F m hm1) := by
  have h1 : F.law (m + 1) hm1 = (F.fullJoint m hm1).map Prod.snd := by
    rw [← F.jointLaw_snd m hm1, Flow.jointLaw, Flow.fullJoint,
      Measure.map_map measurable_snd (F.measurable_pairMap m hm1),
      Measure.map_map measurable_snd (Lib.Misc.measurable_phi F m hm1)]
    rfl
  rw [h1, fullJoint_eq hl hr]
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hf : Measurable fun p : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 p.2 p.1 :=
    (Lib.Misc.measurable_cd F m hm1).const_mul _
  have hgs : Measurable fun p : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => g p.2 :=
    hg.comp measurable_snd
  have e1 : ∫⁻ a, g a ∂(Measure.map Prod.snd (Measure.withDensity
      (((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))).prod
        (haarField (F.side (m + 1)))) fun p => _root_.YMFlow.CondLaw.normFactor F m *
          F.condDensity m hm1 p.2 p.1)) =
      ∫⁻ p, _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 p.2 p.1 * g p.2
        ∂(((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))).prod
          (haarField (F.side (m + 1)))) := by
    rw [lintegral_map hg measurable_snd]
    exact lintegral_withDensity_eq_lintegral_mul _ hf hgs
  have hfg : Measurable fun p : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 p.2 p.1 * g p.2 := hf.mul hgs
  rw [e1, lintegral_withDensity_eq_lintegral_mul _ (measurable_pd F m hm1) hg,
    lintegral_prod_symm _ hfg.aemeasurable]
  refine lintegral_congr fun V => ?_
  have hcV : Measurable fun x : F.Fine m × Ω (F.side (m + 1)) =>
      _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 V x :=
    ((Lib.Misc.measurable_cd F m hm1).comp (measurable_id.prodMk measurable_const)).const_mul _
  simp only [Pi.mul_apply, pd]
  rw [lintegral_mul_const _ hcV, lintegral_const_mul' _ _ (normFactor_ne F m).2]

theorem measurable_expo (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    Measurable fun x : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => Lib.Misc.expo F m hm1 x.2 x.1 := by
  have hH : Measurable (F.energyAt m hm1.prev) := (Lib.Misc.isEnergy_energyAt F m hm1.prev).1.measurable
  have hQ : Measurable fun x : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      K.Q (F.side_succ hm1) x.1.1 x.1.2 :=
    (K.Q_meas (F.side_succ hm1)).comp (measurable_fst.comp measurable_fst |>.prodMk
      (measurable_snd.comp measurable_fst))
  unfold Lib.Misc.expo
  refine ((hH.comp (measurable_fst.comp measurable_fst)).neg).sub
    (Measurable.const_mul (Finset.measurable_sum _ fun e _ => Lib.Misc.measurable_rho.comp ?_) _)
  exact ((measurable_pi_apply e).comp measurable_snd).mul
    (((measurable_pi_apply e).comp hQ).inv)

/-- The real density `c^{-n}` times `∫ e^{expo} dν`. -/
def pdR (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) : ℝ :=
  (_root_.YMFlow.CondLaw.normFactor F m).toReal *
    ∫ p, Real.exp (Lib.Misc.expo F m hm1 V p) ∂((haarField (F.side m)).prod (omegaLaw (F.side (m + 1))))

theorem pdR_nonneg (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    0 ≤ pdR F m hm1 V :=
  mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem integrable_expo (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    Integrable (fun p => Real.exp (Lib.Misc.expo F m hm1 V p))
      ((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))) := by
  obtain ⟨B, hB⟩ := Lib.Misc.exists_expo_bound F m hm1
  have hm : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) => Real.exp (Lib.Misc.expo F m hm1 V p) :=
    Real.measurable_exp.comp ((measurable_expo F m hm1).comp
      (measurable_id.prodMk measurable_const))
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp B) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (le_of_abs_le (hB V p))

theorem pd_eq (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    pd F m hm1 V = ENNReal.ofReal (pdR F m hm1 V) := by
  unfold pd pdR
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (normFactor_ne F m).2]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_expo F m hm1 V)
    (Filter.Eventually.of_forall fun p => (Real.exp_pos _).le)]
  rfl

theorem continuous_pdR (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    Continuous (pdR F m hm1) := by
  obtain ⟨B, hB⟩ := Lib.Misc.exists_expo_bound F m hm1
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ => Real.exp B) ?_ ?_ ?_ ?_)
  · intro V
    exact (integrable_expo F m hm1 V).aestronglyMeasurable
  · intro V
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (le_of_abs_le (hB V p))
  · exact integrable_const _
  · refine Filter.Eventually.of_forall fun p => ?_
    unfold Lib.Misc.expo
    exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
      (continuous_finsetSum _ fun e _ => (continuous_rho N).comp
        ((continuous_apply e).mul continuous_const))))

theorem energy_identity (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hP : _root_.YMFlow.Facts.Haar.PosStmt N)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    ENNReal.ofReal (Real.exp (-F.energyAt (m + 1) hm1 V)) = pd F m hm1 V := by
  have hE := Lib.Misc.isEnergy_energyAt F (m + 1) hm1
  have key := (hP (Link (Torus (F.side (m + 1))))).2 (pdR F m hm1)
    (fun V => Real.exp (-F.energyAt (m + 1) hm1 V)) (continuous_pdR F m hm1)
    (Real.continuous_exp.comp hE.1.neg) (pdR_nonneg F m hm1) (fun V => (Real.exp_pos _).le) ?_
  · have := congrFun key V
    rw [pd_eq, ← this]
  · have h1 := law_succ_eq hl hr F m hm1
    rw [hE.2] at h1
    rw [show pd F m hm1 = fun V => ENNReal.ofReal (pdR F m hm1 V) from funext (pd_eq F m hm1)] at h1
    exact h1.symm

end YMFlow.M1.CondLaw
