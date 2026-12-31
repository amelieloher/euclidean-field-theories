module

public import YMFlow.M1.Proofs.Jensen.Ident
import YMFlow.Lib.Misc.XU3

/-!
# Jensen: part (a), the bad event
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Jensen

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- Part (a) of Statement 6.9. -/
theorem partA (hC : CondLaw.Stmt N ε K) (hS : SmallFine.Stmt N ε K) : Jensen.PartA N ε K := by
  intro c₁ hc χ₀ D hD
  obtain ⟨A₀, hA₀, hA⟩ := hS c₁ hc χ₀ D hD
  refine ⟨A₀, hA₀, fun F m hm1 S hα => ?_⟩
  obtain ⟨hbad, hjoint⟩ := hA F m hm1 S
  have hjoint := hjoint hα
  obtain ⟨-, hlaw⟩ := le_law_𝒰 S
  set L := Real.log (F.βs m)
  let φ : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → F.Fine m × F.Coarse m :=
    fun p => (p.1.1, p.2)
  have hφ : Measurable φ := by fun_prop
  have hX : Measurable fun p => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (φ p) :=
    (measurable_const.indicator hbad).comp hφ
  unfold EventSetting.mean1U
  have key := lintegral_cond_eq hC F m hm1 S.𝒰_meas _ hX
  have key' : ∫⁻ V in S.𝒰, F.condAvgNN m hm1
      (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V ∂(F.law (m + 1) hm1) =
      ∫⁻ p in Prod.snd ⁻¹' S.𝒰, S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (φ p) ∂(F.fullJoint m hm1) :=
    key
  rw [key']
  have h1 : ∫⁻ p in Prod.snd ⁻¹' S.𝒰, S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (φ p)
      ∂(F.fullJoint m hm1) ≤ F.jointLaw m hm1 S.bad := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (le_of_eq ?_)
    rw [← fullJoint_map_pair F m hm1,
      ← lintegral_map (measurable_const.indicator hbad) hφ, lintegral_indicator_const hbad, one_mul]
  have := Lib.Misc.div_le_ofReal (Real.exp_pos (-(L ^ D))) (h1.trans hjoint) hlaw
  refine this.trans (le_of_eq ?_)
  rw [← Real.exp_sub]
  congr 2
  generalize L ^ (D + 1) = a
  generalize L ^ D = b
  ring

end YMFlow.M1.Jensen
