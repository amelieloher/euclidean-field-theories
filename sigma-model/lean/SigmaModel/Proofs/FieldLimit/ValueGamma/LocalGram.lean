module

public import SigmaModel.Proofs.Mob.DirectionGram.Projection
public import SigmaModel.Proofs.Mob.TrialGradient.Matrix
public import SigmaModel.Proofs.Mob.TrialGradient.Direction
public import SigmaModel.Proofs.Mass.LocalDirection.Read
public import SigmaModel.Proofs.Mob.TrialGradient.Scales

/-! The single-cell Gram comparison for FieldValueGamma (L7959–L7962). -/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.FieldValueGamma

noncomputable section

/-- Projection comparison in Lp for reads with values in the unit ball. -/
theorem projection_moment {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (p : ℝ≥0∞) (u v : Ω → Amb n)
    (hu : Measurable u) (hv : Measurable v)
    (hun : ∀ q, ‖u q‖ ≤ 1) (hvn : ∀ q, ‖v q‖ ≤ 1) :
    eLpNorm (fun q => mobProjection (u q) - mobProjection (v q)) p μ ≤
      2 * eLpNorm (u - v) p μ := by
  have hc : Continuous (mobProjection : Amb n → Matrix (Fin n) (Fin n) ℝ) := by
    unfold mobProjection
    fun_prop
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := μ) (c := 2)
    (g := u - v) ((hc.measurable.comp hu).sub (hc.measurable.comp hv)).aestronglyMeasurable
    (ae_of_all _ fun q => MobDirectionGram.projection_diff_norm _ _ (hun q) (hvn q)) p
  simpa only [ENNReal.ofReal_ofNat, Pi.sub_def, Function.comp_def] using h

/-- Replacing the adjacent mean direction by the cell direction gives an
observable on the lifted cell alone, so it can be transferred to any period. -/
theorem local_gram_transfer {n R P s : ℕ} [NeZero R] [NeZero P]
    {β p t Cg Cm Cy K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (hg : 0 ≤ Cg) (hm : 0 ≤ Cm) (hc : 0 ≤ Cy)
    (y : (MobOffset s → Amb n) → Amb n) (hy : ContDiff ℝ (⊤ : ℕ∞) y)
    (hyn : ∀ q : Config (MobOffset s) n, ‖y (ambient q)‖ ≤ 1)
    (transfer : ∀ (a : Site 0 0) (F : Config (square a s) n → ℝ), Measurable F →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal K *
      eLpNorm (massRead (t := P) (w := P) Subtype.val F) (ENNReal.ofReal (4 * p))
        (torusLaw β P P n))
    (hGram : ∀ a : Site P P,
      eLpNorm (fun q => mobGram t y (mobCellSpins a q) - mobProjection (mobRightDir a s q))
        (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ≤ ENNReal.ofReal Cg)
    (hMean : ∀ a : Site P P,
      eLpNorm (fun q => meanDir q (square a s) - mobRightDir a s q)
        (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ≤ ENNReal.ofReal Cm)
    (hClose : ∀ a : Site P P,
      eLpNorm (fun q => y (ambient (mobCellSpins a q)) - meanDir q (square a s))
        (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ≤ ENNReal.ofReal Cy)
    (a : Site R R) :
    eLpNorm (fun q => mobGram t y (mobCellSpins a q) -
      mobProjection (y (ambient (mobCellSpins a q))))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (K * (Cg + 2 * Cm + 2 * Cy)) := by
  let F (q : Config (MobOffset s) n) :=
    mobGram t y q - mobProjection (y (ambient q))
  have hproj : Continuous (mobProjection : Amb n → Matrix (Fin n) (Fin n) ℝ) := by
    unfold mobProjection
    fun_prop
  have hF : Continuous F := (MobTrialGradientProof.continuous_mobGram t y hy).sub
    (hproj.comp (hy.continuous.comp (continuous_pi fun i =>
      continuous_subtype_val.comp (continuous_apply i))))
  have hP (a : Site P P) : eLpNorm (fun q => F (mobCellSpins a q))
      (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ≤ ENNReal.ofReal (Cg + 2 * Cm + 2 * Cy) := by
    let μ := torusLaw β P P n
    let u (q : Config (Site P P) n) := y (ambient (mobCellSpins a q))
    let v (q : Config (Site P P) n) := meanDir q (square a s)
    let w (q : Config (Site P P) n) := mobRightDir a s q
    let G (q : Config (Site P P) n) := mobGram t y (mobCellSpins a q)
    have hu : Measurable u := (hy.continuous.comp (continuous_pi fun i =>
      continuous_subtype_val.comp (continuous_apply (mobSite a i)))).measurable
    have hv : Measurable v := MassLocalDirection.measurable_mean _
    have hw : Measurable w := MassLocalDirection.measurable_mean _
    have hvn (q : Config (Site P P) n) : ‖v q‖ ≤ 1 :=
      MobTrialGradientProof.meanDir_norm_le _ _
    have hwn (q : Config (Site P P) n) : ‖w q‖ ≤ 1 :=
      MobTrialGradientProof.meanDir_norm_le _ _
    have h1 := (projection_moment μ (ENNReal.ofReal (4 * p)) v w hv hw hvn hwn).trans
      (mul_le_mul' le_rfl (hMean a))
    have h2 := (projection_moment μ (ENNReal.ofReal (4 * p)) u v hu hv (fun _ => hyn _) hvn).trans
      (mul_le_mul' le_rfl (hClose a))
    have hp' : 1 ≤ ENNReal.ofReal (4 * p) := ENNReal.one_le_ofReal.mpr (by linarith)
    change eLpNorm (G - (fun q => mobProjection (u q))) _ μ ≤ _
    rw [show G - (fun q => mobProjection (u q)) =
      (G - (fun q => mobProjection (w q))) -
      ((fun q => mobProjection (v q) - mobProjection (w q)) +
        (fun q => mobProjection (u q) - mobProjection (v q))) by
          funext q; simp]
    refine (eLpNorm_sub_le hp').trans (add_le_add (hGram a)
      ((eLpNorm_add_le hp').trans (add_le_add h1 h2)) |>.trans ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add hg (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  have h := MassLocalDirection.cell_transfer transfer (fun q => ‖F q‖) hF.measurable.norm a
  have hmeas {T : ℕ} (a : Site T T) :
      Measurable (fun q => F (mobCellSpins a q)) :=
    hF.measurable.comp (MassLocalDirection.continuous_cell a).measurable
  rw [eLpNorm_norm _ (hmeas a).aestronglyMeasurable,
    eLpNorm_norm _ (hmeas ((a.1.val : ZMod P), (a.2.val : ZMod P))).aestronglyMeasurable] at h
  rw [ENNReal.ofReal_mul hK]
  exact h.trans (mul_le_mul' le_rfl (hP _))

end

end SigmaModel.FieldValueGamma
