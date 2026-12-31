module

public import SigmaModel.Proofs.Spin.ErrorFields.ProjectionData
public import SigmaModel.Proofs.Spin.Grouped.Projection

/-!
# Projected gradient moments on the actual spin configuration (L3572).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal RealInnerProductSpace

theorem gradient_moment {S : Finset Lattice} {G G' : Type} [AddCommGroup G]
    [Fintype G] [DecidableEq G] [Fintype G'] {n l : ℕ} {g : ℝ}
    (D : SourceData S n l g) (T : Periods G) (o : Lattice) (e : Config G' n → Sph n)
    (he : Continuous e) (hn : 3 ≤ n) (hl : 1 ≤ l) (hg : 0 ≤ g)
    (μ : Measure (Config G n × Config G' n)) [IsProbabilityMeasure μ] (p : ℝ≥0) (hp : 1 ≤ p)
    (hinj : Set.InjOn T.proj S) (hw : ∀ y : S, D.weight y ≤ spinDecay (euclNorm (y.1-o)))
    (C H M : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hproj : ∀ (e : Sph n) (v u : Amb n), ‖v‖ ≤ D.rowMass →
      |inner ℝ (fderiv ℝ (SpinLinearBounds.selectedHarmonic l) v u) (harmonic l e)| ≤
        C * ‖v-e‖ * ‖u‖)
    (hmass : ∑ y : S, |D.row y| * (1+euclNorm (y.1-o))^2 ≤ M)
    (hch : ∀ y : S, SpinLpLe μ p (fun q => (q.1 (T.proj y.1) : Amb n)-e q.2)
      (H*g*(1+euclNorm (y.1-o))^2))
    (x : G) :
    SpinLpLe μ p (fun q => (spinSiteDeriv (fun v =>
      inner ℝ (D.test (fun y => v (T.proj y.1))) (harmonic l (e q.2))) q.1 x).toReal)
      ((1+C*D.rowBound*H*M)*g*spinDecay (T.dist x (T.proj o))) := by
  let ι : S → G := fun y => T.proj y.1
  let w := fun x => spinDecay (T.dist x (T.proj o))
  have hi : Function.Injective ι := fun y z h => Subtype.ext (hinj y.2 z.2 h)
  have hw' (y : S) : D.weight y ≤ w (ι y) :=
    (hw y).trans (decay_anti (Tools.dist_nonneg T _ _) (ObsTorus.dist_sub_le T y.1 o))
  let F := fun v : G → Amb n => D.test (fun y => v (ι y))
  have hF : SpinCOne F := restrict_cOne ι D.test D.smooth
  let E := fun v : Config G' n => harmonic l (e v : Amb n)
  have hE : Continuous E := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (SpinContraction.harmonic_contDiffAt_nonzero (l := l) (by omega : 2 ≤ n)
      (norm_ne_zero_iff.mp (by simp))).continuousAt.comp
        (continuous_subtype_val.comp he).continuousAt
  have hm := siteDeriv_measurable (fun v t => inner ℝ (F v) (E t))
    (by simpa using project_continuous_derivative F hF (fun _ : Config G' n => 0) E hE) x
  let A := fun q : Config G n × Config G' n =>
    ∑ y : S, |D.row y| * ‖(q.1 (ι y) : Amb n)-e q.2‖
  have hA : SpinLpLe μ p A (H*g*M) := by
    have ht := lp_finsetSum (s := Finset.univ) hp
      (fun y _ => mul_nonneg (abs_nonneg (D.row y)) (by positivity :
        0 ≤ H*g*(1+euclNorm (y.1-o))^2))
      (fun y _ => lp_scale (abs_nonneg (D.row y)) (lp_norm (hch y)))
    refine ⟨ht.1,ht.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    calc
      _ = H*g * ∑ y : S, |D.row y| * (1+euclNorm (y.1-o))^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (mul_nonneg hH hg)
  have hD := lp_scale (mul_nonneg hC D.rowBound_nonneg) hA
  have hc : SpinLpLe μ p (fun _ => g) g := lp_bound stronglyMeasurable_const hg hp
    (fun _ => by simp [Real.norm_of_nonneg hg])
  have hsum := lp_sub_triangle hp hg
    (mul_nonneg (mul_nonneg hC D.rowBound_nonneg) (by positivity)) hc hD
  have hsum' := lp_scale (decay_nonneg (Tools.dist_nonneg T x (T.proj o))) hsum
  refine ⟨hm.stronglyMeasurable, (eLpNorm_mono_real
    (g := fun q => w x * (g + C*D.rowBound*A q))
    hm.stronglyMeasurable.aestronglyMeasurable ?_).trans ?_⟩
  · intro q
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact D.gradient_projection_le hn hl hg ι hi q.1 (e q.2) x C hC hproj w
      (fun x => decay_nonneg (Tools.dist_nonneg T x (T.proj o))) hw'
  · refine hsum'.2.trans (ENNReal.ofReal_le_ofReal ?_)
    ring_nf
    exact le_rfl

end SigmaModel.SpinErrorFieldsBounds


