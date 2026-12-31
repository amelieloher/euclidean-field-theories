module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.Gibbs.IntegrationByParts
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The scalar diffusion part of the transfer equation at paper lines 1283 and 3861. -/

public section

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.TransferRegularity

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The nonnegative-sign scalar diffusion operator associated to the Gibbs density. -/
@[expose] noncomputable def scalarGenerator (W f : (X → ℝ) → ℝ) (z : X → ℝ) : ℝ :=
  ∑ x, (sitePartial x W z * sitePartial x f z - sitePartial x (sitePartial x f) z)

theorem scalarGenerator_continuous {W f : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W)
    (hf : ContDiff ℝ ∞ f) : Continuous (scalarGenerator W f) :=
  continuous_finsetSum _ fun x _ =>
    ((contDiff_sitePartial x hW).continuous.mul (contDiff_sitePartial x hf).continuous).sub
      (contDiff_sitePartial x (contDiff_sitePartial x hf)).continuous

theorem scalarGenerator_neg (W f : (X → ℝ) → ℝ) (z : X → ℝ) :
    scalarGenerator W (fun t => -f t) z = -scalarGenerator W f z := by
  have hn (x : X) (g : (X → ℝ) → ℝ) :
      sitePartial x (fun t => -g t) = fun t => -sitePartial x g t := by
    funext t
    simp only [sitePartial, fderiv_fun_neg, neg_apply]
  simp only [scalarGenerator, hn]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem scalarGenerator_sub_const (W f : (X → ℝ) → ℝ) (b : ℝ) (z : X → ℝ) :
    scalarGenerator W (fun t => f t - b) z = scalarGenerator W f z := by
  have he (x : X) : sitePartial x (fun t => f t - b) = sitePartial x f := by
    funext t
    simp only [sitePartial, fderiv_sub_const]
  simp only [scalarGenerator, he]

/-- The scalar energy identity against a smooth compact test. -/
theorem scalarGenerator_pair {W f g : (X → ℝ) → ℝ}
    (hP : IsProbabilityMeasure (gibbsLaw W)) (hW : ContDiff ℝ ∞ W)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ z, g z * scalarGenerator W f z ∂gibbsLaw W) =
      ∫ z, ∑ x, sitePartial x f z * sitePartial x g z ∂gibbsLaw W := by
  let := hP
  let L (f : (X → ℝ) → ℝ) (x : X) (z : X → ℝ) :=
    sitePartial x W z * sitePartial x f z - sitePartial x (sitePartial x f) z
  have hL {a : (X → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (x : X) : Continuous (L a x) :=
    ((contDiff_sitePartial x hW).continuous.mul (contDiff_sitePartial x ha).continuous).sub
      (contDiff_sitePartial x (contDiff_sitePartial x ha)).continuous
  have hcL (x : X) : HasCompactSupport (L g x) :=
    (compact_sitePartial x hc).mul_left.sub (compact_sitePartial x (compact_sitePartial x hc))
  have hi (x : X) : Integrable (fun z => g z * L f x z) (gibbsLaw W) :=
    (hg.continuous.mul (hL hf x)).integrable_of_hasCompactSupport hc.mul_right
  have hj (x : X) : Integrable (fun z => f z * L g x z) (gibbsLaw W) :=
    (hf.continuous.mul (hL hg x)).integrable_of_hasCompactSupport (hcL x).mul_left
  let F : (X → ℝ) → (Fin 0 → X) → ℝ := fun z _ => f z
  let G : (X → ℝ) → (Fin 0 → X) → ℝ := fun z _ => g z
  have hG : ContDiff ℝ ∞ G := contDiff_pi.2 fun _ => hg
  have hcG : HasCompactSupport G := hc.comp_left (g := fun r _ => r) rfl
  have hpair := hs_pair_eq hP hW (u := F) (v := G) (contDiff_pi.2 fun _ => hf) hG hcG
  have he (z : X → ℝ) (I : Fin 0 → X) : hsOperator W G z I = scalarGenerator W g z := by
    simp [hsOperator, scalarGenerator, G]
  let : Unique (Fin 0 → X) := ⟨⟨Fin.elim0⟩, fun I => funext fun i => Fin.elim0 i⟩
  simp only [he, F, G, Fintype.sum_unique, Finset.univ_eq_empty, Finset.sum_empty,
    mul_zero, integral_zero, add_zero] at hpair
  refine Eq.trans ?_ hpair
  change (∫ z, g z * ∑ x, L f x z ∂gibbsLaw W) =
    ∫ z, f z * ∑ x, L g x z ∂gibbsLaw W
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun x _ => hi x), integral_finsetSum _ (fun x _ => hj x)]
  exact Finset.sum_congr rfl fun x _ =>
    (gibbs_scalarSymmetry (hW.of_le (by simp)) (hf.of_le (by simp))
      (hg.of_le (by simp)) hc x).symm

end Phi44.Proofs.TransferRegularity
