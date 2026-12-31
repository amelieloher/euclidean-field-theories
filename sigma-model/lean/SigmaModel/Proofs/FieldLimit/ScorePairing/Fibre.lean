module

public import SigmaModel.Statements.FieldLimit.Lift
public import SigmaModel.Proofs.Point.Return.Pairing
public import SigmaModel.Proofs.Cost.FixedRotation.Norm
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
public import SigmaModel.Proofs.Field.Dual.Conditional

/-! # FieldScorePairing: projected pairing of the difference of two fields (L8056–L8059). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldScorePairingAux

open FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

local instance : CompleteSpace (pointGradientSpan ν) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem diff_memLp (A B : Config ι n → Idx ι n 1 → ℝ)
    (hA : MemLp (fun q => arr (A q)) 2 ν) (hB : MemLp (fun q => arr (B q)) 2 ν)
    (a b : ℝ) :
    MemLp (fun q => arr ((a • A - b • B) q)) 2 ν := by
  apply MemLp.of_eval_piLp
  intro I
  have ha : MemLp (fun q => A q I) 2 ν := by
    simpa [arr] using (memLp_piLp_iff.mp hA) I
  have hb : MemLp (fun q => B q I) 2 ν := by
    simpa [arr] using (memLp_piLp_iff.mp hB) I
  simpa [arr] using (show MemLp (fun q => a * A q I - b * B q I) 2 ν from
    (ha.const_smul a).sub (hb.const_smul b))

private theorem scaled_cls (A B : Config ι n → Idx ι n 1 → ℝ)
    (hA : MemLp (fun q => arr (A q)) 2 ν) (hB : MemLp (fun q => arr (B q)) 2 ν)
    (a b : ℝ) : cls ν (a • A - b • B) = a • cls ν A - b • cls ν B := by
  have hm (c : ℝ) (W : Config ι n → Idx ι n 1 → ℝ)
      (hW : MemLp (fun q => arr (W q)) 2 ν) : MemLp (fun q => arr ((c • W) q)) 2 ν := by
    apply MemLp.of_eval_piLp
    intro I
    have h : MemLp (fun q => W q I) 2 ν := by
      simpa [arr] using (memLp_piLp_iff.mp hW) I
    simpa [arr] using (show MemLp (fun q => c * W q I) 2 ν from h.const_smul c)
  rw [sub_eq_add_neg, ← neg_smul]
  change cls ν (fun q => (a • A) q + ((-b) • B) q) = _
  rw [CostTraceLow.cls_add (hm a A hA) (hm (-b) B hB),
    CostFixedRotation.cls_smul a A hA, CostFixedRotation.cls_smul (-b) B hB]
  rw [sub_eq_add_neg]
  congr 1
  exact neg_smul b (cls ν B)

private theorem gradient_pair_integrable [IsFiniteMeasure ν]
    (W : Config ι n → Idx ι n 1 → ℝ) (hW : MemLp (fun q => arr (W q)) 2 ν)
    (G : LocalFun ι n) :
    Integrable (fun q => ∑ x, ∑ j, (W q (fun _ => (x,j)) : ℂ) * G.grad q x j) ν := by
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro j _
  have h : MemLp (fun q => W q (fun _ => (x,j))) 2 ν := by
    simpa [arr] using (memLp_piLp_iff.mp hW) (fun _ => (x,j))
  have hg : MemLp (fun q => G.grad q x j) 2 ν :=
    ((PiLp.continuous_apply 2 _ j).comp (PointDual.continuous_grad G x)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact h.ofReal.integrable_mul hg

/-- A difference of gradient pairings is controlled by the difference of form classes
with the second class projected onto the closed gradient span. -/
theorem scaled_gradient_pairing [IsFiniteMeasure ν]
    (A B : Config ι n → Idx ι n 1 → ℝ)
    (hA : MemLp (fun q => arr (A q)) 2 ν) (hB : MemLp (fun q => arr (B q)) 2 ν)
    (a b : ℝ) (G : LocalFun ι n) :
    ‖(a : ℂ) * (∫ q, ∑ x, ∑ j, (A q (fun _ => (x,j)) : ℂ) * G.grad q x j ∂ν) -
      (b : ℂ) * (∫ q, ∑ x, ∑ j, (B q (fun _ => (x,j)) : ℂ) * G.grad q x j ∂ν)‖ ≤
      ‖a • cls ν A - b • (pointGradientSpan ν).starProjection (cls ν B)‖ *
        (∫ q, ∑ x, ‖G.grad q x‖ ^ 2 ∂ν).sqrt := by
  let W := a • A - b • B
  have hW := diff_memLp A B hA hB a b
  have hp := PointReturn.projectedGradient_pairing W hW G
  have hi : (∫ q, ∑ x, ∑ j, (W q (fun _ => (x,j)) : ℂ) * G.grad q x j ∂ν) =
      (a : ℂ) * (∫ q, ∑ x, ∑ j, (A q (fun _ => (x,j)) : ℂ) * G.grad q x j ∂ν) -
      (b : ℂ) * (∫ q, ∑ x, ∑ j, (B q (fun _ => (x,j)) : ℂ) * G.grad q x j ∂ν) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((gradient_pair_integrable A hA G).const_mul _)
        ((gradient_pair_integrable B hB G).const_mul _)]
    apply integral_congr_ae
    filter_upwards [] with q
    simp only [W, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hi] at hp
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  change ‖(pointGradientSpan ν).starProjection (cls ν (a • A - b • B))‖ ≤ _
  rw [scaled_cls A B hA hB]
  let P := pointGradientSpan ν
  have he : P.starProjection (a • cls ν A - b • cls ν B) =
      P.starProjection (a • cls ν A - b • P.starProjection (cls ν B)) := by
    simp only [map_sub, map_smul, Submodule.starProjection_eq_self_iff.mpr
      (P.starProjection_apply_mem (cls ν B))]
  rw [he]
  exact P.norm_starProjection_apply_le _

/-- Scalar L² pairing against a test with unit value energy. -/
theorem scalar_pairing [IsFiniteMeasure ν]
    (E : Config ι n → ℝ) (hE : MemLp E 2 ν)
    (G : LocalFun ι n) (hG : ∫ q, ‖G.val q‖ ^ 2 ∂ν ≤ 1) :
    ‖∫ q, (E q : ℂ) * G.val q ∂ν‖ ≤ (eLpNorm E 2 ν).toReal := by
  let v (q : Config ι n) : EuclideanSpace ℂ Unit := WithLp.toLp 2 fun _ => (E q : ℂ)
  have hv : MemLp v 2 ν := MemLp.of_eval_piLp fun _ => hE.ofReal
  have h := PointDual.pairing_le ν 1 0 (by norm_num) hv (fun _ : Unit => G)
  have heq : eLpNorm v 2 ν = eLpNorm E 2 ν := by
    apply eLpNorm_congr_norm_ae hv.aestronglyMeasurable hE.aestronglyMeasurable
    filter_upwards [] with q
    simp [v, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]
  rw [heq] at h
  have henergy : pointTestEnergy ν 1 0 (fun _ : Unit => G) ≤ 1 := by
    simpa [pointTestEnergy] using hG
  have h' : pointTestPairing ν v (fun _ : Unit => G) ≤ eLpNorm E 2 ν :=
    h.trans (mul_le_of_le_one_right' (by
      simpa only [← ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr henergy)))
  have h'' : ENNReal.ofReal ‖∫ q, (E q : ℂ) * G.val q ∂ν‖ ≤ eLpNorm E 2 ν := by
    simpa [pointTestPairing, v, Complex.star_def] using h'
  have ht := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hE.eLpNorm_ne_top).mpr h''
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ht

end SigmaModel.FieldScorePairingAux
