module

public import YMFlow.M1.Proofs.Hessian.Cut
public import YMFlow.M1.Proofs.Hessian.Ys
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.M1.Proofs.Hessian.Setup
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Hessian.Bridge
public import YMFlow.Lib.Haar.PJ2
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.OneStep.OneStep04

/-!
# Hessian, helper: `E_{gV}[φ(Q)]` against `⟨f⟩(V)` for a coarse observable `φ`
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem condLaw_ac (V : Field (Torus (F.side (m + 1))) (SU N)) :
    F.condLaw m hm1 V ≪ Lib.Haar.muM F m :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem avg_cut (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hcont : Continuous χ₀)
    (hA : YMFlow.CondLaw.PartA N ε K) (hC : YMFlow.CondLaw.PartC N ε K)
    (hSU : YMFlow.Facts.SU.Stmt N) (hα : 0 < F.βs m)
    (hL : 0 < Real.log (F.βs m)) (hs : 0 < S.s)
    (hbig : 2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹)
    (hδ : 4 * (S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7))) ≤ K.δ₀)
    (es : Fin 2 → Link (Torus (F.side (m + 1)))) {Z : ℕ}
    (hZ : ∀ i, pdist (es i).1 S.o ≤ Z) (hR : Z + K.R₀ + 1 ≤ S.RY)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hV : V ∈ S.𝒰)
    (φ : Field (Torus (F.side (m + 1))) (SU N) → ℝ) (hφm : Measurable φ) {M : ℝ}
    (hφb : ∀ q, |φ q| ≤ M)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hf : ∀ (A : Field (Torus (F.side m)) (Lie N)) (q : Field (Torus (F.side (m + 1))) (SU N)),
      (∀ i, q (es i) = F.Qf m hm1 (expField (S.s • A)) (es i)) → φ q = f A (S.Bfld V)) :
    |∫ p, φ (K.Q (F.side_succ hm1) p.1 p.2) ∂(F.condLaw m hm1 (S.Vof (S.Bfld V) V)) - S.avg f V| ≤
      M * (F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V).toReal := by
  rw [Vof_Bfld hc S hα hV, hC F m hm1 V (S.g V) φ hφm ⟨M, hφb⟩]
  unfold EventSetting.avg
  haveI := ((hA F m hm1).2.1 V).1
  have hQm : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      K.Q (F.side_succ hm1) p.1 p.2) := K.Q_meas (F.side_succ hm1)
  have hae : (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V • f (S.Afld p.1 V) (S.Bfld V)) =ᵐ[F.condLaw m hm1 V]
      fun p => S.chi p.1 V * φ (gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2)) := by
    refine (condLaw_ac V).ae_le ?_
    filter_upwards [Lib.Haar.ae_gQ_prod S hc hχ hSU hL hs hbig hδ V es hZ hR hcont] with p hp
    by_cases h0 : S.chi p.1 V = 0
    · simp [h0]
    · rw [smul_eq_mul, hf _ _ (hp h0)]
  rw [integral_congr_ae hae]
  have hmeasχ : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.chi p.1 V) :=
    (Lib.Misc.measurable_chi hc hcont S V).comp measurable_fst
  have hb : ∫⁻ p, S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, V) ∂(F.condLaw m hm1 V) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _p, (1 : ℝ≥0∞) ∂(F.condLaw m hm1 V)) (by simp) ?_
    refine lintegral_mono fun p => ?_
    exact Set.indicator_le_self' (fun _ _ => zero_le) _
  exact cut_est (F.condLaw m hm1 V) (fun p => S.chi p.1 V)
    (fun p => φ (gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2))) hmeasχ
    (hφm.comp ((Lib.Haar.measurable_gaugeAct_right (S.g V)).comp hQm))
    (fun p => Lib.OneStep.chi_nonneg S hχ _ _) (fun p => Lib.OneStep.chi_le_one S hχ _ _) (fun p => hφb _)
    (fun p => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, V))
    (fun p => Lib.OneStep.one_sub_chi_le_bad S hχ hL p.1 V hV) hb

end YMFlow.M1.Hessian
