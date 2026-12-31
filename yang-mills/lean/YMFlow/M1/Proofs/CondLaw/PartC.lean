module

public import YMFlow.M1.Proofs.CondLaw.Gauge
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Defs.Event
import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10

/-!
# CondLaw, helper: part (c) of Statement 6.7, gauge covariance of `P̃_V`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.CondLaw

open MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The weight `e^{-ℓ(q,V)}`. -/
def wE (F : Flow K) (m : ℕ) (V q : F.Coarse m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(F.βs m * ∑ e, rho (V e * (q e)⁻¹))))

theorem measurable_wE (F : Flow K) (m : ℕ) (V : F.Coarse m) : Measurable (wE F m V) :=
  ENNReal.measurable_ofReal.comp (continuous_phiW _ _ V).measurable

theorem cd_split (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m)
    (p : F.Fine m × Ω (F.side (m + 1))) :
    F.condDensity m hm1 V p = ENNReal.ofReal (Real.exp (-(F.energyAt m hm1.prev p.1))) *
      wE F m V (K.Q (F.side_succ hm1) p.1 p.2) := by
  rw [Lib.Misc.cd_expo, wE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  unfold Lib.Misc.expo
  rw [sub_eq_add_neg]

theorem wE_gauge (F : Flow K) (m : ℕ) (g : Gauge (Torus (F.side (m + 1))) N) (V q : F.Coarse m) :
    wE F m (gaugeAct g V) (gaugeAct g q) = wE F m V q := by
  unfold wE
  rw [sum_rho_gauge]

theorem haarField_map_gaugeAct (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) {L : ℕ+} (g : Gauge (Torus L) N) :
    (haarField L).map (gaugeAct g : Field (Torus L) (SU N) → Field (Torus L) (SU N)) =
      haarField L :=
  Lib.Haar.haarField_map_lr hl hr (fun e : Link (Torus L) => g e.1) (fun e => (g e.tgt)⁻¹)

/-- The gauge transformation of the fine torus which is `g` on the coarse points. -/
theorem exists_fine_gauge {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (g : Gauge (Torus Lc) N) :
    ∃ h0 : Gauge (Torus Lf) N, ∀ y, h0 (coarsePt h y) = g y := by
  haveI : Nonempty (Pt (Torus Lc)) := ⟨fun _ => 0⟩
  exact ⟨fun x => g (Function.invFun (coarsePt h) x), fun y => by
    show g (Function.invFun (coarsePt h) (coarsePt h y)) = g y
    rw [Function.leftInverse_invFun (Lib.Critical.coarsePt_injective h) y]⟩

theorem lintegral_cd_gauge (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (hGI : GaugeInv (F.energyAt m hm1.prev))
    (g : Gauge (Torus (F.side (m + 1))) N) (V : F.Coarse m) (ψ : F.Coarse m → ℝ≥0∞)
    (hψ : Measurable ψ) :
    ∫⁻ p, F.condDensity m hm1 (gaugeAct g V) p * ψ (K.Q (F.side_succ hm1) p.1 p.2) ∂Lib.Misc.nu F m =
      ∫⁻ p, F.condDensity m hm1 V p * ψ (gaugeAct g (K.Q (F.side_succ hm1) p.1 p.2)) ∂Lib.Misc.nu F m := by
  obtain ⟨h0, hh0⟩ := exists_fine_gauge (F.side_succ hm1) g
  have hQp : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) => K.Q (F.side_succ hm1) p.1 p.2 :=
    K.Q_meas (F.side_succ hm1)
  have hmg : Measurable (gaugeAct g : F.Coarse m → F.Coarse m) := (Lib.Misc.continuous_gaugeAct g).measurable
  have m1 : ∀ W : F.Coarse m, Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
      F.condDensity m hm1 W p * ψ (K.Q (F.side_succ hm1) p.1 p.2) := fun W =>
    (Lib.Misc.measurable_cdV F m hm1 W).mul (hψ.comp hQp)
  have m2 : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
      F.condDensity m hm1 V p * ψ (gaugeAct g (K.Q (F.side_succ hm1) p.1 p.2)) :=
    (Lib.Misc.measurable_cdV F m hm1 V).mul (hψ.comp (hmg.comp hQp))
  rw [lintegral_prod _ (m1 _).aemeasurable, lintegral_prod _ m2.aemeasurable]
  have hA : Measurable fun U : F.Fine m => ∫⁻ ω, F.condDensity m hm1 (gaugeAct g V) (U, ω) *
      ψ (K.Q (F.side_succ hm1) U ω) ∂(omegaLaw (F.side (m + 1))) := (m1 _).lintegral_prod_right'
  have e1 := lintegral_map (μ := haarField (F.side m)) hA (Lib.Misc.continuous_gaugeAct h0).measurable
  rw [haarField_map_gaugeAct hl hr h0] at e1
  rw [e1]
  refine lintegral_congr fun U => ?_
  have hΨ : Measurable fun q : F.Coarse m => wE F m (gaugeAct g V) q * ψ q :=
    (measurable_wE F m _).mul hψ
  have hgc : (fun y => h0 (coarsePt (F.side_succ hm1) y)) = g := funext hh0
  have hQg := K.Q_gauge (F.side_succ hm1) h0 U
  rw [hgc] at hQg
  have hmg' : Measurable fun ω => gaugeAct g (K.Q (F.side_succ hm1) U ω) :=
    hmg.comp (measurable_Qomega F m hm1 U)
  have e2 : ∫⁻ ω, (wE F m (gaugeAct g V) (K.Q (F.side_succ hm1) (gaugeAct h0 U) ω) *
      ψ (K.Q (F.side_succ hm1) (gaugeAct h0 U) ω)) ∂(omegaLaw (F.side (m + 1))) =
      ∫⁻ ω, (wE F m (gaugeAct g V) (gaugeAct g (K.Q (F.side_succ hm1) U ω)) *
        ψ (gaugeAct g (K.Q (F.side_succ hm1) U ω))) ∂(omegaLaw (F.side (m + 1))) := by
    rw [← lintegral_map hΨ (measurable_Qomega F m hm1 _), hQg, lintegral_map hΨ hmg']
  have hpt : ∀ (W : F.Coarse m) (U' : F.Fine m) (ω : Ω (F.side (m + 1))),
      F.condDensity m hm1 W (U', ω) = ENNReal.ofReal (Real.exp (-(F.energyAt m hm1.prev U'))) *
        wE F m W (K.Q (F.side_succ hm1) U' ω) := fun W U' ω => cd_split F m hm1 W (U', ω)
  simp_rw [hpt, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    e2, hGI h0 U]
  simp_rw [wE_gauge]

theorem condLaw_gauge_map (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (hGI : GaugeInv (F.energyAt m hm1.prev))
    (g : Gauge (Torus (F.side (m + 1))) N) (V : F.Coarse m) :
    (F.condLaw m hm1 (gaugeAct g V)).map (fun p => K.Q (F.side_succ hm1) p.1 p.2) =
      (F.condLaw m hm1 V).map (fun p => gaugeAct g (K.Q (F.side_succ hm1) p.1 p.2)) := by
  have hQp : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) => K.Q (F.side_succ hm1) p.1 p.2 :=
    K.Q_meas (F.side_succ hm1)
  have hmg : Measurable (gaugeAct g : F.Coarse m → F.Coarse m) := (Lib.Misc.continuous_gaugeAct g).measurable
  have hI : ∫⁻ p, F.condDensity m hm1 (gaugeAct g V) p ∂Lib.Misc.nu F m =
      ∫⁻ p, F.condDensity m hm1 V p ∂Lib.Misc.nu F m := by
    have := lintegral_cd_gauge hl hr F m hm1 hGI g V (fun _ => 1) measurable_const
    simpa using this
  have hmq : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
      gaugeAct g (K.Q (F.side_succ hm1) p.1 p.2) := hmg.comp hQp
  refine Measure.ext_of_lintegral _ fun ψ hψ => ?_
  have l1 := Lib.Misc.lintegral_condLaw F m hm1 (gaugeAct g V)
    (fun p => ψ (K.Q (F.side_succ hm1) p.1 p.2)) (hψ.comp hQp)
  have l2 := Lib.Misc.lintegral_condLaw F m hm1 V
    (fun p => ψ (gaugeAct g (K.Q (F.side_succ hm1) p.1 p.2))) (hψ.comp hmq)
  rw [lintegral_map hψ hQp, lintegral_map hψ hmq, l1, l2, hI]
  congr 1
  exact lintegral_cd_gauge hl hr F m hm1 hGI g V ψ hψ

theorem partC (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hH : _root_.YMFlow.Hinv.Stmt N ε K) :
    _root_.YMFlow.CondLaw.PartC N ε K := by
  intro F m hm1 V g φ hφ _
  have hGI : GaugeInv (F.energyAt m hm1.prev) := (hH.2 F m hm1.prev).2.2.1
  have hQp : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) => K.Q (F.side_succ hm1) p.1 p.2 :=
    K.Q_meas (F.side_succ hm1)
  have hmg : Measurable (gaugeAct g : F.Coarse m → F.Coarse m) := (Lib.Misc.continuous_gaugeAct g).measurable
  have := condLaw_gauge_map hl hr F m hm1 hGI g V
  calc ∫ p, φ (K.Q (F.side_succ hm1) p.1 p.2) ∂(F.condLaw m hm1 (gaugeAct g V))
      = ∫ q, φ q ∂((F.condLaw m hm1 (gaugeAct g V)).map
          (fun p => K.Q (F.side_succ hm1) p.1 p.2)) :=
        (integral_map hQp.aemeasurable hφ.aestronglyMeasurable).symm
    _ = ∫ q, φ q ∂((F.condLaw m hm1 V).map
          (fun p => gaugeAct g (K.Q (F.side_succ hm1) p.1 p.2))) := by rw [this]
    _ = _ := integral_map (show Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
      gaugeAct g (K.Q (F.side_succ hm1) p.1 p.2) from hmg.comp hQp).aemeasurable
      hφ.aestronglyMeasurable

end YMFlow.M1.CondLaw
