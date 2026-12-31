module

public import YMFlow.M2.Proofs.HeatOps.Lifts
public import YMFlow.M2.Proofs.HeatOps.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Torus.Torus03
import YMFlow.Lib.Torus.Torus04

/-!
# x.heatops: common tools of the periodisation identities
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem per_summable {Γ : Link ℤ → Link ℤ → ℝ} {c₀ C₀ : ℝ} (hc : 0 < c₀)
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) (L : ℕ+) (e e' : Link ℤ) :
    Summable fun v : Pt ℤ => Γ e (e'.1 + (L : ℤ) • v, e'.2) :=
  Lib.Series.summable_of_enorm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Lib.Torus.per_tsum_le hc hΓ L e e'))

theorem enorm_per_le {Γ : Link ℤ → Link ℤ → ℝ} {c₀ C₀ : ℝ} (hc : 0 < c₀)
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) (L : ℕ+) (e e' : Link ℤ) :
    ‖∑' v : Pt ℤ, Γ e (e'.1 + (L : ℤ) • v, e'.2)‖ₑ ≤ ENNReal.ofReal (C₀ * Lib.Misc.Sp c₀) :=
  enorm_tsum_le_tsum_enorm.trans (Lib.Torus.per_tsum_le hc hΓ L e e')

/-- `FineZ b ≃ FreeT b L_f × ℤ⁴`. -/
def fzEquiv {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) : FreeT b Lf × Pt ℤ ≃ FineZ b :=
  Equiv.ofBijective (fun p => fz hL p.1 p.2) (by
    refine ⟨fun p q h => ?_, fun y => ?_⟩
    · have h' := lk_inj (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext h'.1) h'.2
    · obtain ⟨v, hv⟩ := Lib.Torus.exists_lk (L := Lf) y.1
      have hfree : ¬ inTreeT b (projLink Lf y.1) := fun ht =>
        y.2 (by rw [hv]; exact (inTree_lk hL _ v).2 ht)
      exact ⟨(⟨projLink Lf y.1, hfree⟩, v), Subtype.ext hv.symm⟩)

theorem projLink_fz {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (x : FreeT b Lf) (v : Pt ℤ) :
    projLink Lf (fz hL x v).1 = x.1 := projLink_lk x.1 v

theorem enorm_le_exp {Γ : Link ℤ → Link ℤ → ℝ} {c₀ C₀ : ℝ}
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) (e e' : Link ℤ) :
    ‖Γ e e'‖ₑ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) := by
  have hC : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hΓ e e)) (Real.exp_pos _)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hΓ _ _)

/-- The line norm at rate `0` of a covariance with exponential decay is finite. -/
theorem lineNorm_gam_ne_top {b : ℕ} {Γ : Link ℤ → Link ℤ → ℝ} {c₀ C₀ : ℝ} (hc : 0 < c₀)
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) :
    lineNorm (posZ b ∘ Sum.inl) (posZ b ∘ Sum.inl) 0 (fun x y : FineZ b => Γ x.1 y.1) ≠ ⊤ := by
  have hB : ∀ p : Pt ℤ, ∑' e : Link ℤ, ENNReal.ofReal C₀ * ENNReal.ofReal (Real.exp (-(c₀ * (pdist p e.1 : ℝ)))) =
      ENNReal.ofReal C₀ * (4 * ENNReal.ofReal (Lib.Misc.Sp c₀)) := fun p => by
    rw [ENNReal.tsum_mul_left, Lib.Series.tsum_ofReal_exp_link hc]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal C₀ * (4 * ENNReal.ofReal (Lib.Misc.Sp c₀)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)) ?_
  simp only [lineNorm, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  refine max_le (iSup_le fun x => ?_) (iSup_le fun y => ?_)
  · refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun e => ‖Γ x.1 e‖ₑ)).trans ?_
    rw [← hB x.1.1]
    exact ENNReal.tsum_le_tsum fun e => enorm_le_exp hΓ x.1 e
  · refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun e => ‖Γ e y.1‖ₑ)).trans ?_
    rw [← hB y.1.1]
    refine ENNReal.tsum_le_tsum fun e => (enorm_le_exp hΓ e y.1).trans (le_of_eq ?_)
    rw [Lib.LatticeSym.pdist_comm'_HeatOps]

end YMFlow.M2.Proofs.HeatOps
