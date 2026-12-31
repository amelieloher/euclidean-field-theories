module

public import YMFlow.M1.Proofs.Jensen.Ident
public import YMFlow.M1.Proofs.Jensen.Major
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.GaussPoly
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.XU3
import YMFlow.Lib.Taylor.Taylor02

/-!
# Jensen: part (b), the gradient of `H_m - S_m`
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Jensen

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- Part (b) of Statement 6.9. -/
theorem partB (hS : SmoothEnergy.Stmt N ε K) (hC : CondLaw.Stmt N ε K) : Jensen.PartB N ε K := by
  intro D' hD'
  obtain ⟨C, hCb⟩ := hS.1 D' hD'
  refine ⟨(Fintype.card (LieIdx N) : ℝ) * max C 0, fun c₁ χ₀ D F m hm1 S e => ?_⟩
  have hm : F.Def m := hm1.prev
  haveI := Lib.Misc.isProbabilityMeasure_law F m hm
  have hmb : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ ∧ _ := hCb F m hm
  let b := lieBasis N
  have hf : ∀ a, AEStronglyMeasurable
        (fun U => mixedDeriv (SmoothEnergy.gap F m hm) (fun _ : Fin 1 => atLink e (b a)) U)
        (F.law m hm) ∧
      eLpNorm (fun U => mixedDeriv (SmoothEnergy.gap F m hm) (fun _ : Fin 1 => atLink e (b a)) U)
        (ENNReal.ofReal D') (F.law m hm) ≤ ENNReal.ofReal (SmoothEnergy.bound F m D' C) :=
    fun a => hmb.2.1 1 le_rfl (by norm_num) (fun _ => e) (fun _ => atLink e (b a))
      fun _ => ⟨fun f hf => by simp [atLink, hf], by simp [atLink, b.norm_eq_one]⟩
  have hB : ∀ a, ∫⁻ U, ‖mixedDeriv (SmoothEnergy.gap F m hm) (fun _ : Fin 1 => atLink e (b a)) U‖ₑ
      ∂(F.law m hm) ≤ ENNReal.ofReal (SmoothEnergy.bound F m D' C) := fun a =>
    (lintegral_enorm_le_eLpNorm _ (hf a).1 (ENNReal.one_le_ofReal.2 hD')).trans (hf a).2
  obtain ⟨X, hXm, hXle, hXint⟩ := exists_majorant (F.law m hm) (fun a => (hf a).1) hB
  let Xt : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞ := fun p => X p.1.1
  have hXt : Measurable Xt := hXm.comp (measurable_fst.comp measurable_fst)
  obtain ⟨-, hlaw⟩ := le_law_𝒰 S
  unfold EventSetting.mean1U
  have hZ : ∀ V, F.condAvgNN m hm1 (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U -
      F.S m hm1.prev U) q.1 e‖ₑ) V ≤ F.condAvgNN m hm1 (fun q => Xt (q, V)) V := fun V =>
    lintegral_mono fun q => (Lib.Taylor.enorm_lieGrad_le hmb.1 q.1 e b).trans (hXle q.1)
  have h1 : ∫⁻ V in S.𝒰, F.condAvgNN m hm1 (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U -
      F.S m hm1.prev U) q.1 e‖ₑ) V ∂(F.law (m + 1) hm1) ≤
        Fintype.card (LieIdx N) * ENNReal.ofReal (SmoothEnergy.bound F m D' C) := by
    calc _ ≤ ∫⁻ V in S.𝒰, F.condAvgNN m hm1 (fun q => Xt (q, V)) V ∂(F.law (m + 1) hm1) :=
          lintegral_mono hZ
      _ = ∫⁻ p in Prod.snd ⁻¹' S.𝒰, Xt p ∂(F.fullJoint m hm1) :=
          lintegral_cond_eq hC F m hm1 S.𝒰_meas Xt hXt
      _ ≤ ∫⁻ p, Xt p ∂(F.fullJoint m hm1) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ x, X x ∂(F.law m hm) := by
          rw [← Lib.Misc.fullJoint_map_fst F m hm1, lintegral_map hXm (by fun_prop)]
      _ ≤ _ := hXint
  have h3 : (Fintype.card (LieIdx N) : ℝ≥0∞) * ENNReal.ofReal (SmoothEnergy.bound F m D' C) ≤
      ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) *
        (max C 0 * Real.exp (-(Real.log (F.βs m) ^ D')))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have h2 := Lib.Misc.div_le_ofReal (Real.exp_pos (-(Real.log (F.βs m) ^ D))) (h1.trans h3) hlaw
  refine h2.trans (le_of_eq ?_)
  congr 1
  rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
  field_simp

end YMFlow.M1.Jensen
