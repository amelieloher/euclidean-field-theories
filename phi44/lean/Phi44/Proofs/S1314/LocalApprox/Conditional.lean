module

public import Phi44.Proofs.S1314.TorusRev.Potential
public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.BrownianAverage
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.Invariance
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.Variational
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.PathContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The conditional derivative of the torus transition mean

The scalar transition mean of the sum of spins (paper line 4981) is
differentiable in its initial spin at zero. Its derivative is the
noise average of the sum of the corresponding pathwise derivatives.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra

variable {L : ℕ} [NeZero L]

/-- The linear observation `∑_y φ(y)` of line 4981. -/
@[expose] def spinSum : TorusE L →L[ℝ] ℝ :=
  ∑ y : TorusSite L, PiLp.proj 2 (fun _ : TorusSite L => ℝ) y

/-- The torus trajectory from a deterministic initial field and a standard Wiener driver. -/
@[expose] def torusPath (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) : TorusE L :=
  gradientDiffusionPath (torusPot L m g) (contDiff_torusPot m g)
    (-m) (torusPot_hess m g hg) a (Real.sqrt 2 • w) t

theorem continuous_torusPath (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) :
    Continuous (torusPath (L := L) m g hg t).uncurry := by
  let W := Wiener.WienerPath (TorusSite L)
  let A := TorusE L
  have hw : Continuous (fun p : A × W => (p.1, Real.sqrt 2 • p.2)) :=
    continuous_fst.prodMk (continuous_snd.const_smul (Real.sqrt 2))
  exact (continuous_gradientDiffusionPath_eval (torusPot L m g) (contDiff_torusPot m g)
    (-m) (torusPot_hess m g hg) t).comp
      (f := fun p : A × W => (p.1, Real.sqrt 2 • p.2)) hw

private theorem torusPath_hasFDerivAt (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) :
    HasFDerivAt (fun b => torusPath m g hg t b w)
      (fderiv ℝ (fun b => torusPath m g hg t b w) a) a := by
  obtain ⟨A, _, _, hA⟩ := conditionalDerivativeFlow_path_variational (torusPot L m g)
    (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) a (Real.sqrt 2 • w)
    (T := t) t.2
  have hh := hA t (right_mem_Icc.mpr t.2)
  rw [Real.toNNReal_coe] at hh
  exact hh.fderiv ▸ hh

private theorem torusPath_integrable_observation (m g : ℝ) (hg : 0 < g) (t : ℝ≥0)
    (f : TorusE L →L[ℝ] ℝ) (hf : Integrable f (HelfferSjostrand.gibbs (torusPot L m g)))
    (a : TorusE L) :
    Integrable (fun w => f (torusPath m g hg.le t a w)) (Wiener.wienerMeasure (TorusSite L)) := by
  let Ψ := torusPot L m g
  let κ := gradientBrownianKernel Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le) t
  let μ := HelfferSjostrand.gibbs Ψ
  have hZ := integrable_exp_neg_torusPot (L := L) m g hg
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let : IsMarkovKernel κ := gradientBrownianKernel_isMarkov _ _ _ _ _
  have hinv : κ ∘ₘ μ = μ :=
    (semigroupBrownian_invariant Ψ (contDiff_torusPot m g) (-m)
      (torusPot_hess m g hg.le) hZ t).def
  obtain ⟨b, hb⟩ := (Measure.ae_integrable_of_integrable_comp (by rwa [hinv] :
    Integrable f (κ ∘ₘ μ))).exists
  have hkb : κ b = (Wiener.wienerMeasure (TorusSite L)).map (torusPath m g hg.le t b) :=
    gradientBrownianKernel_apply Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le) t b
  rw [hkb] at hb
  have hme (c : TorusE L) : Continuous (fun w => f (torusPath m g hg.le t c w)) :=
    f.continuous.comp ((continuous_torusPath m g hg.le t).comp
      (continuous_const.prodMk continuous_id))
  have hb' := hb.comp_measurable ((continuous_torusPath m g hg.le t).comp
    (continuous_const.prodMk continuous_id)).measurable
  have hdiff : Integrable (fun w => f (torusPath m g hg.le t a w) -
      f (torusPath m g hg.le t b w)) (Wiener.wienerMeasure (TorusSite L)) := by
    refine (integrable_const (‖f‖ * (Real.exp (-m * (t : ℝ)) * ‖a - b‖))).mono'
      ((hme a).sub (hme b)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [← map_sub]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (gradientDiffusionPath_sub_le Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le)
        a b (Real.sqrt 2 • w) t) (norm_nonneg _))
  exact (hdiff.add hb').congr (ae_of_all _ fun w => sub_add_cancel _ _)

/-- The initial zero-spin direction. -/
@[expose] def torusOriginDir : TorusE L := PiLp.single 2 0 1

/-- The mass of the pathwise torus first variation from line 4981. -/
@[expose] def torusWalkMass (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) : ℝ :=
  spinSum (fderiv ℝ (fun b => torusPath m g hg t b w) a torusOriginDir)

/-- The conditional first-variation identity for the scalar transition average.
Both the observation and its derivative are integrable over the Wiener law. -/
theorem torusSpinSum_hasDerivAt (m g : ℝ) (hg : 0 < g) (t : ℝ≥0)
    (a : TorusE L) (hS : Integrable (spinSum (L := L)) (HelfferSjostrand.gibbs (torusPot L m g))) :
    Integrable (torusWalkMass m g hg.le t a) (Wiener.wienerMeasure (TorusSite L)) ∧
    HasDerivAt (fun s : ℝ => ∫ w, spinSum (torusPath m g hg.le t (a + s • torusOriginDir) w)
        ∂Wiener.wienerMeasure (TorusSite L))
      (∫ w, torusWalkMass m g hg.le t a w ∂Wiener.wienerMeasure (TorusSite L)) 0 := by
  let arg (p : Wiener.WienerPath (TorusSite L) × ℝ) : TorusE L × Wiener.WienerPath (TorusSite L) :=
    (a + p.2 • torusOriginDir (L := L), p.1)
  have harg : Continuous arg :=
    (continuous_const.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
  let eval := (torusPath (L := L) m g hg.le t).uncurry
  have heval : Continuous eval := continuous_torusPath m g hg.le t
  let ff := (spinSum (L := L)) ∘ (eval ∘ arg)
  have hff : Continuous ff := (spinSum (L := L)).continuous.comp (heval.comp harg)
  let F : Wiener.WienerPath (TorusSite L) → ℝ → ℝ := Function.curry ff
  have hc : Continuous F.uncurry := by rwa [Function.uncurry_curry]
  have hd (w : Wiener.WienerPath (TorusSite L)) :
      HasDerivAt (F w) (torusWalkMass m g hg.le t a w) 0 := by
    have hl : HasDerivAt (fun s : ℝ => a + s • torusOriginDir) torusOriginDir 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (torusOriginDir (L := L))).const_add a
    have ha := ((spinSum (L := L)).hasFDerivAt.comp a (torusPath_hasFDerivAt m g hg.le t a w))
    have ha' : HasFDerivAt (fun b : TorusE L => spinSum (torusPath m g hg.le t b w))
        ((spinSum (L := L)).comp (fderiv ℝ (fun b => torusPath m g hg.le t b w) a))
        (a + (0 : ℝ) • torusOriginDir) := by
      rw [zero_smul, add_zero]
      exact ha
    exact ha'.comp_hasDerivAt 0 hl
  have hcont (s : ℝ) : Continuous (F · s) := Continuous.uncurry_right (f := F) s hc
  have hm : Measurable (torusWalkMass m g hg.le t a) := by
    let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    refine measurable_of_tendsto_metrizable
      (f := fun n w => (δ n)⁻¹ * (F w (δ n) - F w 0))
      (fun n => ((hcont (δ n)).sub (hcont 0)).const_mul ((δ n)⁻¹) |>.measurable)
      (tendsto_pi_nhds.mpr fun w => ?_)
    have hδ : Tendsto δ atTop (𝓝[Set.Ioi 0] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
        Eventually.of_forall fun n => by simp only [mem_Ioi, δ]; positivity⟩
    simpa [slope, Function.comp_def] using (hd w).tendsto_slope_zero_right.comp hδ
  let B := ‖spinSum (L := L)‖ * Real.exp (-m * (t : ℝ)) * ‖torusOriginDir (L := L)‖
  change Integrable (torusWalkMass m g hg.le t a) (Wiener.wienerMeasure (TorusSite L)) ∧
    HasDerivAt (fun s : ℝ => ∫ w, F w s ∂Wiener.wienerMeasure (TorusSite L)) _ 0
  refine hasDerivAt_integral_of_dominated_loc_of_lip (F := fun s w => F w s) (s := univ)
    (bound := fun _ => B) univ_mem ?_ ?_ hm.aestronglyMeasurable ?_ (integrable_const _) (ae_of_all _ hd)
  · exact Eventually.of_forall fun s =>
      (hcont s).aestronglyMeasurable
  · simpa only [F, ff, eval, arg, Function.curry, Function.uncurry, Function.comp_apply, zero_smul, add_zero] using torusPath_integrable_observation m g hg t spinSum hS a
  · refine ae_of_all _ fun w => ?_
    have hB : 0 ≤ B := by dsimp [B]; positivity
    apply LipschitzWith.lipschitzOnWith
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_nnabs, abs_of_nonneg hB, dist_eq_norm, dist_eq_norm]
    have h := gradientDiffusionPath_sub_le (torusPot L m g) (contDiff_torusPot m g)
      (-m) (torusPot_hess m g hg.le) (a + x • torusOriginDir) (a + y • torusOriginDir) (Real.sqrt 2 • w) t
    change ‖spinSum (torusPath m g hg.le t (a + x • torusOriginDir) w) -
      spinSum (torusPath m g hg.le t (a + y • torusOriginDir) w)‖ ≤ _
    rw [← map_sub]
    refine ((spinSum (L := L)).le_opNorm _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_)
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
    dsimp [B]
    ring

end Phi44.Proofs.LocalApprox
