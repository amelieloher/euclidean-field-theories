module

public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Torus
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Proofs.CondLaw.PartC
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09

/-!
# CondLaw, helper: part (d) of Statement 6.7, the tree density
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.CondLaw

open MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem lintegral_wE_eq_Xi (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m)
    (W : F.Coarse m) :
    ∫⁻ ω, wE F m W (K.Q (F.side_succ hm1) U ω) ∂(omegaLaw (F.side (m + 1))) =
      ENNReal.ofReal (F.Xi m hm1 U W) := by
  have hm : Measurable fun ω => Real.exp (-(F.βs m * ∑ e,
      rho (W e * (K.Q (F.side_succ hm1) U ω e)⁻¹))) :=
    (continuous_phiW _ (F.βs m) W).measurable.comp (measurable_Qomega F m hm1 U)
  have hb : ∀ ω, ‖Real.exp (-(F.βs m * ∑ e, rho (W e * (K.Q (F.side_succ hm1) U ω e)⁻¹)))‖ ≤
      Real.exp (|F.βs m| * (2 * Fintype.card (Link (Torus (F.side (m + 1)))))) := fun ω => by
    have h2 : 0 ≤ ∑ e, rho (W e * (K.Q (F.side_succ hm1) U ω e)⁻¹) :=
      Finset.sum_nonneg fun e _ => (rho_mem_Icc _).1
    have h3 : ∑ e, rho (W e * (K.Q (F.side_succ hm1) U ω e)⁻¹) ≤
        2 * Fintype.card (Link (Torus (F.side (m + 1)))) := by
      calc _ ≤ ∑ _e : Link (Torus (F.side (m + 1))), (2 : ℝ) :=
            Finset.sum_le_sum fun e _ => (rho_mem_Icc _).2
        _ = _ := by simp [mul_comm]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    calc -(F.βs m * ∑ e, rho (W e * (K.Q (F.side_succ hm1) U ω e)⁻¹))
        ≤ |F.βs m * ∑ e, rho (W e * (K.Q (F.side_succ hm1) U ω e)⁻¹)| := neg_le_abs _
      _ = |F.βs m| * ∑ e, rho (W e * (K.Q (F.side_succ hm1) U ω e)⁻¹) := by
          rw [abs_mul, abs_of_nonneg h2]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  unfold Flow.Xi
  rw [ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hb))
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
  rfl

/-- The tree density `e^{-H_m(U')} Ξ(U', W)` as a function with values in `[0,∞]`. -/
def psiD (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (W : F.Coarse m) (U : F.Fine m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev U) * F.Xi m hm1 U W)

theorem measurable_psiD (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (W : F.Coarse m) :
    Measurable (psiD F m hm1 W) :=
  ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (Lib.Misc.isEnergy_energyAt F m hm1.prev).1.measurable.neg).mul
      ((@Lib.Misc.measurable_Xi' _ _ _ F m hm1 W)))

theorem lintegral_M_tree (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hH : _root_.YMFlow.Hinv.Stmt N ε K)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (γ : Gauge (Torus (F.side (m + 1))) N)
    (V : F.Coarse m) (ψ : F.Fine m → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ p, F.condDensity m hm1 V p * ψ (gaugeAct (Lib.Graphs.gP (F.side_succ hm1) γ p.1) p.1) ∂Lib.Misc.nu F m =
      ∫⁻ U, ψ U * psiD F m hm1 (gaugeAct γ V) U ∂(treeHaar K.b (F.side m)) := by
  have hGI : GaugeInv (F.energyAt m hm1.prev) := (hH.2 F m hm1.prev).2.2.1
  set h := F.side_succ hm1 with hh
  have hT := (Lib.Graphs.continuous_tgauge h γ).measurable
  have hΨ := measurable_psiD F m hm1 (gaugeAct γ V)
  have hmfst : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
      ψ (gaugeAct (Lib.Graphs.gP h γ p.1) p.1) := hψ.comp (hT.comp measurable_fst)
  have e := lintegral_map (μ := haarField (F.side m))
    (f := fun U : F.Fine m => ψ U * psiD F m hm1 (gaugeAct γ V) U) (hψ.mul hΨ) hT
  rw [Lib.Graphs.haar_map_tree hl hr h γ] at e
  rw [e]
  have hcm : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
      F.condDensity m hm1 V p * ψ (gaugeAct (Lib.Graphs.gP h γ p.1) p.1) :=
    (Lib.Misc.measurable_cdV F m hm1 V).mul hmfst
  rw [lintegral_prod _ hcm.aemeasurable]
  refine lintegral_congr fun U => ?_
  have hpt : ∀ ω : Ω (F.side (m + 1)), F.condDensity m hm1 V (U, ω) *
      ψ (gaugeAct (Lib.Graphs.gP h γ U) U) =
      (ENNReal.ofReal (Real.exp (-(F.energyAt m hm1.prev U))) * ψ (gaugeAct (Lib.Graphs.gP h γ U) U)) *
        wE F m V (K.Q h U ω) := fun ω => by
    rw [cd_split]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul (f := fun ω => wE F m V (K.Q h U ω)) _
    ((measurable_wE F m V).comp (measurable_Qomega F m hm1 U)), lintegral_wE_eq_Xi F m hm1 U V]
  have hX : F.Xi m hm1 (gaugeAct (Lib.Graphs.gP h γ U) U) (gaugeAct γ V) = F.Xi m hm1 U V := by
    have := partB F m hm1 (Lib.Graphs.gP h γ U) U V
    have hg : (fun y => Lib.Graphs.gP h γ U (coarsePt (F.side_succ hm1) y)) = γ :=
      funext fun y => Lib.Critical.gP_coarsePt h γ U y
    rw [hg] at this
    exact this
  unfold psiD
  rw [hGI (Lib.Graphs.gP h γ U) U, hX, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

theorem partD (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hH : _root_.YMFlow.Hinv.Stmt N ε K) :
    _root_.YMFlow.CondLaw.PartD N ε K := by
  intro F m hm1 c₁ χ₀ D S V ν
  set h := F.side_succ hm1 with hh
  set γ := S.g V with hγ
  have hT := (Lib.Graphs.continuous_tgauge h γ).measurable
  have hf : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) => gaugeAct (S.gPrime p.1 V) p.1 :=
    hT.comp measurable_fst
  have hmap : ((Lib.Misc.nu F m).withDensity (F.condDensity m hm1 V)).map
      (fun p : F.Fine m × Ω (F.side (m + 1)) => gaugeAct (S.gPrime p.1 V) p.1) = ν := by
    refine Measure.ext_of_lintegral _ fun ψ hψ => ?_
    have e1 : ∫⁻ a, ψ (gaugeAct (S.gPrime a.1 V) a.1)
        ∂((Lib.Misc.nu F m).withDensity (F.condDensity m hm1 V)) =
        ∫⁻ a, F.condDensity m hm1 V a * ψ (gaugeAct (Lib.Graphs.gP h γ a.1) a.1) ∂(Lib.Misc.nu F m) :=
      lintegral_withDensity_eq_lintegral_mul _ (Lib.Misc.measurable_cdV F m hm1 V) (hψ.comp hf)
    rw [lintegral_map hψ hf, e1]
    have e := lintegral_M_tree hl hr hH F m hm1 γ V ψ hψ
    have e2 : ∫⁻ a, ψ a ∂ν = ∫⁻ U, ψ U * psiD F m hm1 (gaugeAct γ V) U ∂(treeHaar K.b (F.side m)) := by
      change ∫⁻ a, ψ a ∂((treeHaar K.b (F.side m)).withDensity (psiD F m hm1 (gaugeAct γ V))) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_psiD F m hm1 _) hψ]
      exact lintegral_congr fun U => mul_comm _ _
    rw [e2]
    exact e
  have hmass : ((Lib.Misc.nu F m).withDensity (F.condDensity m hm1 V)) Set.univ = ν Set.univ := by
    rw [← hmap, Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
  unfold Flow.condLaw
  rw [Measure.map_smul, hmap, hmass]

end YMFlow.M1.CondLaw
