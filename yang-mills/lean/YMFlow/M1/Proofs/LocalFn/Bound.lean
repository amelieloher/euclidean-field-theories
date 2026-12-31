module

public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07

/-!
# LocalFn, helper: a smooth function of the links of a finite set is continuous and bounded

(Adapted from the proof of Byparts, `continuous_of_isCk`.)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow

variable {N : ℕ}

theorem continuous_of_isCk (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) {k : WithTop ℕ∞}
    {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} (hG : IsCk k G X)
    (hD : DependsOn G (X : Set (Link ℤ))) : Continuous G := by
  refine continuous_iff_continuousAt.2 fun U => ?_
  set a : Field ℤ (SU N) → (↥X → Lie N) :=
    fun V f => logSU (V f.1 * (U f.1)⁻¹) with ha_def
  have h1 : ContinuousAt (logSU : SU N → Lie N) 1 :=
    (Lib.SUChart.continuousOn_logSU hc).continuousAt ((isOpen_lt Lib.Misc.continuous_absSU continuous_const).mem_nhds
      (by simp [Lib.SUChart.absSU_one' hN, hc.1]))
  have hm : ∀ f : Link ℤ, Continuous fun V : Field ℤ (SU N) => V f * (U f)⁻¹ := fun f =>
    (continuous_apply f).mul continuous_const
  have ha : ContinuousAt a U := by
    refine continuousAt_pi.2 fun f => ?_
    have h1' : ContinuousAt (logSU : SU N → Lie N) (U f.1 * (U f.1)⁻¹) := by
      rw [mul_inv_cancel]; exact h1
    exact ContinuousAt.comp (g := logSU) (f := fun V : Field ℤ (SU N) => V f.1 * (U f.1)⁻¹) h1'
      (hm f.1).continuousAt
  have ha0 : a U = 0 := by
    funext f; simp [a, Lib.SUChart.logSU_one_of hc]
  have hch : ContinuousAt (chart G X U) (a U) := by
    rw [ha0]; exact (hG U).continuousAt
  have hev : ∀ᶠ V in nhds U, ∀ f ∈ X, absSU (V f * (U f)⁻¹) < c₁ := by
    refine (Filter.eventually_all_finset X).2 fun f _ => ?_
    have hcont : ContinuousAt (fun V : Field ℤ (SU N) => absSU (V f * (U f)⁻¹)) U :=
      (Lib.Misc.continuous_absSU.comp (hm f)).continuousAt
    refine hcont.eventually (gt_mem_nhds ?_)
    simp [Lib.SUChart.absSU_one' hN, hc.1]
  refine (hch.comp ha).congr ?_
  filter_upwards [hev] with V hV
  simp only [Function.comp, chart]
  refine (hD _ _ fun e he => ?_).symm
  have he' : e ∈ X := he
  simp only [expMul, extendZero, he', dif_pos]
  simp only [a]
  rw [(hc.2.2.1 _ (hV e he)).2.1, inv_mul_cancel_right]

theorem bounded_of_isCk (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) {k : WithTop ℕ∞}
    {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} (hG : IsCk k G X)
    (hD : DependsOn G (X : Set (Link ℤ))) : ∃ C : ℝ, ∀ U, |G U| ≤ C := by
  classical
  have hcont := continuous_of_isCk hN hc hG hD
  set S : Set (Field ℤ (SU N)) := Set.pi Set.univ (fun e => if e ∈ X then Set.univ else {1}) with hS
  have hcomp : IsCompact S := isCompact_univ_pi fun e => by
    by_cases h : e ∈ X
    · simp only [h, if_true]; exact isCompact_univ
    · simp only [h, if_false]; exact isCompact_singleton
  obtain ⟨C, hC⟩ := (hcomp.image hcont).isBounded.exists_norm_le
  refine ⟨C, fun U => ?_⟩
  set U' : Field ℤ (SU N) := fun e => if e ∈ X then U e else 1 with hU'
  have hmem : U' ∈ S := by
    intro e _
    by_cases h : e ∈ X <;> simp [hU', h]
  have h1 : G U = G U' := hD _ _ fun e he => by simp [hU', Finset.mem_coe.1 he]
  rw [h1]
  have := hC (G U') ⟨U', hmem, rfl⟩
  simpa using this

end YMFlow.M1.LocalFn
