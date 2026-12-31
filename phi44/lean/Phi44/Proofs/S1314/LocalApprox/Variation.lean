module

public import Phi44.Proofs.S1314.LocalApprox.Conditional
public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.Variational

/-! The pathwise torus first variation in paper lines 4474 and 4981. -/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Gradient Matrix

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra

variable {L : ℕ} [NeZero L]

private def torusLapRow (x : TorusSite L) : TorusE L →L[ℝ] ℝ :=
  ∑ y, laplacian L x y • PiLp.proj 2 (fun _ : TorusSite L => ℝ) y

private theorem torusLapRow_apply (x : TorusSite L) (v : TorusE L) :
    torusLapRow x v = (laplacian L *ᵥ WithLp.ofLp v) x := by
  simp [torusLapRow, Matrix.mulVec, dotProduct, smul_eq_mul]

private theorem hess_torusPot_apply (m g : ℝ) (a v : TorusE L) (x : TorusSite L) :
    (HelfferSjostrand.hess (torusPot L m g) a v) x =
      -(laplacian L *ᵥ WithLp.ofLp v) x + (m + 3 * g * a x ^ 2) * v x := by
  have hp := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : TorusSite L => ℝ) 2 a x
  have hf := ((torusLapRow x).hasFDerivAt (x := a)).neg.add (hp.const_mul m) |>.add
    ((hp.pow 3).const_mul g)
  have he : (fun b => (torusForce L m g b) x) =
      fun b : TorusE L => -torusLapRow x b + m * b x + g * b x ^ 3 := by
    funext b
    change -torusLangevinDrift L m g (WithLp.ofLp b) x = _
    rw [torusLapRow_apply, torusLangevinDrift]
    ring
  have hfc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : TorusSite L => ℝ) x).hasFDerivAt.comp a
    (((contDiff_torusForce m g).differentiable one_ne_zero a).hasFDerivAt)
  change HasFDerivAt (fun b => (torusForce L m g b) x) _ a at hfc
  rw [HelfferSjostrand.hess, gradient_torusPot]
  rw [he] at hfc
  have hD := congrArg (fun D : TorusE L →L[ℝ] ℝ => D v) (hfc.fderiv.symm.trans hf.fderiv)
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, add_apply, neg_apply, smul_apply,
    smul_eq_mul, nsmul_eq_mul, torusLapRow_apply] at hD
  rw [hD]
  ring

/-- The torus derivative in the initial spin at zero, at all sites. -/
@[expose] def torusVariation (m g : ℝ) (hg : 0 ≤ g) (a : TorusE L)
    (w : Wiener.WienerPath (TorusSite L)) (t : ℝ) : TorusField L :=
  WithLp.ofLp (fderiv ℝ (fun b => torusPath m g hg t.toNNReal b w) a torusOriginDir)

theorem isTorusWalkSolution_torusVariation (m g : ℝ) (hg : 0 ≤ g)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) :
    IsTorusWalkSolution L (fun t x => m + 3 * g * (torusPath m g hg t.toNNReal a w) x ^ 2)
      (torusVariation m g hg a w) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA, _, hf⟩ := conditionalDerivativeFlow_path_variational (torusPot L m g)
      (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) a (Real.sqrt 2 • w) (T := 0) le_rfl
    simp only [torusVariation, torusPath, (hf 0 (by simp)).fderiv, hA, ContinuousLinearMap.id_apply,
      torusOriginDir, PiLp.ofLp_single]
  · intro x t ht
    obtain ⟨A, _, hA, hf⟩ := conditionalDerivativeFlow_path_variational (torusPot L m g)
      (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) a (Real.sqrt 2 • w)
      (T := t + 1) (by linarith)
    have htI : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    let j (s : ℝ) := fderiv ℝ (fun b => torusPath m g hg s.toNNReal b w) a torusOriginDir
    have hd := (hA t htI).clm_apply (hasDerivWithinAt_const t (Icc 0 (t + 1)) (torusOriginDir (L := L)))
    simp only [map_zero, add_zero] at hd
    rw [← (hf t htI).fderiv] at hd
    have hj : HasDerivWithinAt j
        (-(HelfferSjostrand.hess (torusPot L m g) (torusPath m g hg t.toNNReal a w)) (j t))
        (Ici 0) t := by
      refine hd.congr_of_mem ?_ htI |>.mono_of_mem_nhdsWithin ?_
      · intro s hs
        exact congrArg (fun D : TorusE L →L[ℝ] TorusE L => D torusOriginDir) (hf s hs).fderiv
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (Iic_mem_nhds (show t < t + 1 by linarith)))
    have hh := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : TorusSite L => ℝ) x).hasFDerivAt.comp_hasDerivWithinAt t hj
    simp only [PiLp.proj_apply, PiLp.neg_apply, hess_torusPot_apply, neg_add_rev,
      neg_neg] at hh
    rw [add_comm, ← sub_eq_add_neg] at hh
    exact hh

theorem torusWalkMass_eq_sum (m g : ℝ) (hg : 0 ≤ g) (a : TorusE L)
    (w : Wiener.WienerPath (TorusSite L)) (t : ℝ≥0) :
    torusWalkMass m g hg t a w = ∑ x, torusVariation m g hg a w t x := by
  simp only [torusWalkMass, torusVariation, spinSum, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, Real.toNNReal_coe]

theorem torusWalkMass_nonneg_le (hwalk : WalkBounds.Stmt)
    (m g : ℝ) (hg : 0 ≤ g) (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) (t : ℝ≥0) :
    0 ≤ torusWalkMass m g hg t a w ∧ torusWalkMass m g hg t a w ≤ Real.exp (|m| * t) := by
  have hc : Continuous (fun s : ℝ => torusPath m g hg s.toNNReal a w) :=
    (gradientDiffusionPath (torusPot L m g) (contDiff_torusPot m g) (-m)
      (torusPot_hess m g hg) a (Real.sqrt 2 • w)).continuous.comp continuous_real_toNNReal
  have h := hwalk.2.1 L m (fun s x => m + 3 * g * (torusPath m g hg s.toNNReal a w) x ^ 2)
    (torusVariation m g hg a w) (fun x => continuous_const.add (continuous_const.mul
      (((PiLp.continuous_apply 2 (fun _ : TorusSite L => ℝ) x).comp hc).pow 2)))
    (fun s x => le_add_of_nonneg_right (by positivity))
    (isTorusWalkSolution_torusVariation m g hg a w) t t.2
  rw [torusWalkMass_eq_sum]
  exact ⟨Finset.sum_nonneg fun x _ => h.1 x, h.2⟩

end Phi44.Proofs.LocalApprox
