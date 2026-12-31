module

public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The scalar part of the Helffer–Sjöstrand operator tested against compactly
supported functions (paper, lines 1236–1240). -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem gibbs_contDiff_direction {f : (X → ℝ) → ℝ} {m n : ℕ∞ω}
    (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) (d : X → ℝ) :
    ContDiff ℝ m (fun z => fderiv ℝ f z d) :=
  (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp (hf.fderiv_right hm)

private theorem gibbs_ibp {f g : (X → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport f ∨ HasCompactSupport g) (x : X) :
    ∫ z, f z * sitePartial x g z = -(∫ z, sitePartial x f z * g z) := by
  have hdf := gibbs_contDiff_direction hf (m := 0) (by norm_num) (Pi.single x 1)
  have hdg := gibbs_contDiff_direction hg (m := 0) (by norm_num) (Pi.single x 1)
  have hfg : HasCompactSupport (f * g) := hs.elim HasCompactSupport.mul_right HasCompactSupport.mul_left
  have hf'g : HasCompactSupport (sitePartial x f * g) :=
    hs.elim (fun h => (HasCompactSupport.fderiv_apply ℝ h (Pi.single x 1)).mul_right) HasCompactSupport.mul_left
  have hfg' : HasCompactSupport (f * sitePartial x g) :=
    hs.elim HasCompactSupport.mul_right (fun h => (HasCompactSupport.fderiv_apply ℝ h (Pi.single x 1)).mul_left)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hf'g)
    ((hf.continuous.mul hdg.continuous).integrable_of_hasCompactSupport hfg')
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfg)
    (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hg.differentiable one_ne_zero z)

private theorem gibbs_partial_weightedPartial {W f : (X → ℝ) → ℝ}
    (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 2 f) (x : X) (z : X → ℝ) :
    sitePartial x (fun y => Real.exp (-W y) * sitePartial x f y) z =
      -(Real.exp (-W z) *
        (sitePartial x W z * sitePartial x f z - sitePartial x (sitePartial x f) z)) := by
  have hρ := ((hW.differentiable (by norm_num) z).hasFDerivAt.neg).exp
  have hd := (gibbs_contDiff_direction hf (m := 1) (by norm_num) (Pi.single x 1)).differentiable
    one_ne_zero z
  have h := (hρ.mul hd.hasFDerivAt).fderiv
  unfold sitePartial
  change fderiv ℝ (fun y => Real.exp (-W y) * (fderiv ℝ f y) (Pi.single x 1)) z = _ at h
  rw [h]
  simp only [smul_apply, smul_eq_mul, add_apply, neg_apply, Pi.neg_apply]
  ring

/-- The weighted scalar differential expression is symmetric on a pair with one compactly
supported entry. -/
public theorem gibbs_scalarSymmetry {W f g : (X → ℝ) → ℝ}
    (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hs : HasCompactSupport g) (x : X) :
    (∫ z, f z * (sitePartial x W z * sitePartial x g z - sitePartial x (sitePartial x g) z)
      ∂gibbsLaw W) =
    ∫ z, g z * (sitePartial x W z * sitePartial x f z - sitePartial x (sitePartial x f) z)
      ∂gibbsLaw W := by
  let ρ := fun z => Real.exp (-W z)
  have hρ : ContDiff ℝ 1 ρ := (hW.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).neg.exp
  have hdf := gibbs_contDiff_direction hf (m := 1) (by norm_num) (Pi.single x 1)
  have hdg := gibbs_contDiff_direction hg (m := 1) (by norm_num) (Pi.single x 1)
  have h₁ := gibbs_ibp (hf.of_le (by norm_num)) (hρ.mul hdg)
    (Or.inr (HasCompactSupport.fderiv_apply ℝ hs (Pi.single x 1)).mul_left) x
  have h₂ := gibbs_ibp (hg.of_le (by norm_num)) (hρ.mul hdf) (Or.inl hs) x
  change (∫ z, f z * sitePartial x (fun y => Real.exp (-W y) * sitePartial x g y) z) = _ at h₁
  change (∫ z, g z * sitePartial x (fun y => Real.exp (-W y) * sitePartial x f y) z) = _ at h₂
  simp_rw [gibbs_partial_weightedPartial hW hg, mul_neg, integral_neg] at h₁
  simp_rw [gibbs_partial_weightedPartial hW hf, mul_neg, integral_neg] at h₂
  have h₃ := (neg_inj.mp h₁).trans (Eq.trans (integral_congr_ae (ae_of_all _ fun z => by
    change sitePartial x f z * (ρ z * sitePartial x g z) = sitePartial x g z * (ρ z * sitePartial x f z)
    ring)) (neg_inj.mp h₂).symm)
  simp only [gibbsLaw, integral_tilted, smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    (h₃.trans (integral_congr_ae (ae_of_all _ fun z => ?_)))
  · change ρ z * (f z * _) = f z * (ρ z * _)
    ring
  · change g z * (ρ z * _) = ρ z * (g z * _)
    ring

end Phi44.Proofs
