module

public import SigmaModel.Proofs.Lift.MomentDerivative.Expansion
public import SigmaModel.Proofs.Lift.MomentDerivative.Centering
public import SigmaModel.Proofs.Lift.MomentDerivative.Paths
public import SigmaModel.Proofs.Lift.MomentDerivative.Contraction
public import SigmaModel.Proofs.Loc.History.Restriction

/-! LiftMomentDerivative, L4117–L4128. The two centered chord factors are estimated
in square counting norm and the remaining tensor is summed in the weighted offset norm. -/

public section

open MeasureTheory
open scoped ENNReal NNReal
namespace SigmaModel

open Classical
open Bg LiftMomentDerivativeAux

noncomputable section

private theorem radius_nonneg (X : TorusChain) (i h : ℕ) (z : Fin h → X.Grp (i+1)) :
    0 ≤ X.liftOffsetRadius i z := NNReal.coe_nonneg _

private theorem dist_le_radius (X : TorusChain) (i h : ℕ)
    (z : Fin h → X.Grp (i+1)) (j : Fin h) :
    (X.per (i+1)).dist 0 (z j) ≤ X.liftOffsetRadius i z := by
  have hn := Tools.dist_nonneg (X.per (i+1)) 0 (z j)
  have hh := NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j => ((X.per (i+1)).dist 0 (z j)).toNNReal) (Finset.mem_univ j))
  rw [Real.coe_toNNReal _ hn] at hh
  exact hh

theorem LiftMomentDerivative.proof : LiftMomentDerivative.Stmt := by
  intro n h hn hh
  refine ⟨4, by norm_num, ?_⟩
  intro g A b β J X i U p _hcompat hr hp hU hcancel μ T τ a hT hoff ha hb da aτ F _hda
  let G := X.Grp (i.val + 1)
  let Ω := X.LocHistory J n
  let M (ω : Ω) (y : G) (z : Fin h → G) :=
    X.liftOffsetTensor g b β i U τ y z (ω i.castSucc) (ω i.succ)
  let N (z : Fin h → G) (y : G) (ω : Ω) := M ω y (fun j => y + z j)
  let r (z : Fin h → G) := X.liftOffsetRadius i z
  let D := MixedNorm.squareNorm μ (4 * p) da
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  let : IsFiniteMeasure μ :=
    LocHistoryProof.history_finite X g b β BlockKernel.proof A (by omega) hr
  have hR := reverse_smooth (n := n) (by omega : 2 ≤ n) X g A b β i
    (fun k hk => hr k (by have := i.isLt; omega))
  have hMs (y : G) (z : Fin h → G) :
      Smooth (X.liftOffsetTensor g b β i U τ y z) :=
    word_smooth hU _ (jointDiv_smooth hU _ hR)
  have hN (z : Fin h → G) (y : G) : MemLp (N z y) (ENNReal.ofReal (2 * p)) μ := by
    let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hc := (hMs y (fun j => y + z j)).continuous
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    have hm : Measurable (N z y) := by
      change Measurable (Function.uncurry (X.liftOffsetTensor g b β i U τ y
        (fun j => y + z j)) ∘ (fun ω : Ω => (ω i.castSucc, ω i.succ)))
      exact hc.measurable.comp
        ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ))
    exact MemLp.of_bound hm.aestronglyMeasurable B
      (ae_of_all _ fun ω => hB (ω i.castSucc, ω i.succ) trivial)
  have hc₀ (ω : Ω) (z : Fin h → G) : ∑ y, M ω y z = 0 :=
    (hcancel h τ (ω i.castSucc) (ω i.succ)).1 z
  have hc₁ (ω : Ω) (y : G) (z : Fin h → G) (j : Fin h) :
      ∑ x, M ω y (Function.update z j x) = 0 :=
    (hcancel h τ (ω i.castSucc) (ω i.succ)).2 y z j
  obtain ⟨j, k, c, hc, hcb, he⟩ := centered_representation hh a ha.1 hb M hc₀ hc₁
  let aa (x : G) (ω : Ω) := a ω x
  have ham (x : G) : MemLp (aa x) (ENNReal.ofReal (4 * p)) μ :=
    MemLp.of_bound ((measurable_pi_apply x).comp ha.1).aestronglyMeasurable 1
      (ae_of_all _ fun ω => hb ω x)
  let delta (z : Fin h → G) (l : Fin h) (y : G) (ω : Ω) :=
    aa (y + z l) ω - aa y ω
  have hdelta (z : Fin h → G) (l : Fin h) (y : G) :
      MemLp (delta z l y) (ENNReal.ofReal (4 * p)) μ := (ham _).sub (ham _)
  have hdb (z : Fin h → G) (l : Fin h) :
      MixedNorm.squareNorm μ (4 * p) (delta z l) ≤ 2 * r z * D := by
    calc
      _ ≤ ((X.per (i.val+1)).graphDist 0 (z l) : ℝ) * D :=
        translated_chord μ (4*p) (X.per (i.val+1)) aa (by linarith) ham (z l)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Tools.graphDist_le_two_dist _ _ _).trans
          (mul_le_mul_of_nonneg_left (dist_le_radius X i h z l) (by norm_num))) hD
  have hoff' : (∑ z : Fin h → G, ENNReal.ofReal ((1 + r z)^2) *
      ⨆ y, eLpNorm (N z y) (ENNReal.ofReal (2*p)) μ) ≤ ENNReal.ofReal T := by
    simpa only [N, M, r, μ, TorusChain.liftOffsetNorm, TorusChain.liftOffsetNormOn,
      Finset.filter_true] using hoff
  have hF : F = fun ω => ∑ z, ∑ y, N z y ω * c z y ω * delta z j y ω * delta z k y ω := by
    funext ω
    have hE := iterate_plane hU hR τ (a ω) h (ω i.castSucc) (ω i.succ)
    change F ω = _
    rw [show F ω = _ from hE]
    exact he ω
  rw [hF]
  exact weighted_contraction μ p T D hp hT hD r (radius_nonneg X i h) N c
    (fun z => delta z j) (fun z => delta z k) hN hc hcb
    (fun z => hdelta z j) (fun z => hdelta z k) (fun z => hdb z j) (fun z => hdb z k) hoff'

end
end SigmaModel
