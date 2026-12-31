module

public import SigmaModel.Proofs.Drift.FoldedJets.FiniteRealization
public import SigmaModel.Proofs.Drift.FiniteJoint.Phase
import SigmaModel.Proofs.Obs.Gaussian.Coordinates
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# Scaled coordinates of the conditional sample, L2219–2236.
The quotient by the noise scale is written by rationalizing the graph height.
This gives smooth paths at zero before taking the Gaussian derivatives.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput DriftFinite

noncomputable section

def pole (d : ℕ) : Amb (d+1) := EuclideanSpace.single 0 1

def liftTail {d : ℕ} (v : Amb d) : Amb (d+1) :=
  WithLp.toLp 2 (Fin.cons 0 (fun i => v i))

def readTail {d : ℕ} (u : Amb (d+1)) : Amb d :=
  WithLp.toLp 2 (fun i => u i.succ)

def outBase {d : ℕ} (v : Amb d) (g : ℝ) : Amb (d+1) :=
  (-g * ‖v‖^2 / (1+height (g^2*‖v‖^2))) • pole d + liftTail v

theorem out_base_smooth {d : ℕ} (v : Amb d) {r : ℕ∞} :
    ContDiff ℝ r (outBase v) := by
  have h := height_smooth.comp
    (show ContDiff ℝ r (fun g : ℝ => g^2*‖v‖^2) by fun_prop)
  have hd (g : ℝ) : 1+height (g^2*‖v‖^2) ≠ 0 := by
    unfold height
    positivity
  exact (((contDiff_id.neg.mul contDiff_const).div (contDiff_const.add h) hd).smul
    contDiff_const).add contDiff_const

theorem out_base_chart {d : ℕ} (v : Amb d) (g : ℝ) (hg : g^2*‖v‖^2 ≤ 1/4) :
    pole d + g • outBase v g = driftChart (g • v) := by
  have hclip : clipped (g^2*‖v‖^2) = g^2*‖v‖^2 := by
    unfold clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hs : height (g^2*‖v‖^2)^2 = 1-g^2*‖v‖^2 := by
    unfold height
    rw [hclip, Real.sq_sqrt (by linarith)]
  have hheight : 1+g*(-g*‖v‖^2/(1+height (g^2*‖v‖^2))) =
      height (g^2*‖v‖^2) := by
    have hpos : 1+height (g^2*‖v‖^2) ≠ 0 := by unfold height; positivity
    field_simp
    nlinarith
  ext i
  simp only [outBase, driftChart, pole, liftTail, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
    WithLp.ofLp_toLp]
  have hnorm : ‖g • v‖^2 = g^2*‖v‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [hnorm]
  cases i using Fin.cases with
  | zero =>
    simp only [ite_true, Fin.cons_zero, mul_one, add_zero]
    rw [hheight, height,hclip]
  | succ i => simp

/-- The fine graph chart with a parent direction, normalized by the noise
parameter after subtracting the common pole. -/
def parentBase {d : ℕ} (v : Amb d) (g : ℝ) (w : Amb (d+1)) : Amb (d+1) :=
  height (g^2*‖w‖^2) • outBase v g +
    (-g*‖w‖^2/(1+height (g^2*‖w‖^2))) • pole d + w

theorem parent_base_chart {d : ℕ} (v : Amb d) (g : ℝ) (w : Amb (d+1))
    (hv : g^2*‖v‖^2 ≤ 1/4) (hw : g^2*‖w‖^2 ≤ 1/4) :
    pole d + g • parentBase v g w =
      Real.sqrt (1-‖g • w‖^2) • driftChart (g • v) + g • w := by
  have hclip : clipped (g^2*‖w‖^2) = g^2*‖w‖^2 := by
    unfold clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hs : height (g^2*‖w‖^2)^2 = 1-g^2*‖w‖^2 := by
    unfold height
    rw [hclip, Real.sq_sqrt (by linarith)]
  have hheight : 1+g*(-g*‖w‖^2/(1+height (g^2*‖w‖^2))) =
      height (g^2*‖w‖^2) := by
    have hpos : 1+height (g^2*‖w‖^2) ≠ 0 := by unfold height; positivity
    field_simp
    nlinarith
  have hnorm : ‖g • w‖^2 = g^2*‖w‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [hnorm, ← hclip, ← height, ← out_base_chart v g hv]
  calc
    _ = (1+g*(-g*‖w‖^2/(1+height (g^2*‖w‖^2)))) • pole d +
        (height (g^2*‖w‖^2)*g) • outBase v g + g • w := by
      unfold parentBase
      module
    _ = _ := by rw [hheight]; module

theorem read_tail_smooth {d : ℕ} {r : ℕ∞} :
    ContDiff ℝ r (@readTail d) := by
  unfold readTail
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  change ContDiff ℝ r (fun u : Amb (d+1) => L (fun i => u i.succ))
  refine L.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff

theorem parent_base_smooth {d : ℕ} (v : Amb d) {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × Amb (d+1) => parentBase v p.1 p.2) := by
  let a (p : ℝ × Amb (d+1)) := p.1^2*‖p.2‖^2
  have ha : ContDiff ℝ r a := contDiff_fst.pow 2 |>.mul
    ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hh := height_smooth.comp ha
  have hd (p : ℝ × Amb (d+1)) : 1+height (a p) ≠ 0 := by unfold height; positivity
  unfold parentBase
  exact ((hh.smul ((out_base_smooth v).comp contDiff_fst)).add
    (((contDiff_fst.neg.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).div
      (contDiff_const.add hh) hd).smul contDiff_const)).add contDiff_snd

theorem lift_tail_inner {d : ℕ} (u v : Amb d) :
    inner ℝ (liftTail u) (liftTail v) = inner ℝ u v := by
  simp [liftTail, PiLp.inner_apply, Fin.sum_univ_succ]

theorem path_out_chart {X Y : Type} {d : ℕ} (v : Y → Amb d)
    (Z : X → Amb (d+1)) (g : ℝ) (y : Y) :
    pathOut (legValue (pole d) (fun y => liftTail (v y)) Z) y g = driftChart (g • v y) := by
  unfold pathOut
  simp only [legValue, lift_tail_inner]
  ext i
  have hh : ‖g • v y‖^2 = g^2*inner ℝ (v y) (v y) := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_self_eq_norm_sq]
  simp only [driftChart,pole,liftTail,WithLp.ofLp_add,WithLp.ofLp_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,PiLp.single_apply,WithLp.ofLp_toLp,hh]
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

def scaledRef (g : ℝ) (x : X) : Amb (d+1) :=
  pole d + g • outBase (v (I.parent x)) g

def scaledOffset (g : ℝ) (r : RowOf X ⊕ Y) : Amb (d+1) :=
  r.elim (fun r => ∑ x, I.rows r x • outBase (v (I.parent x)) g) (fun _ => 0) -
    ∑ s, I.ops.isoM r s • ∑ y, I.rows' s y • outBase (v y) g

def scaledMean (g : ℝ) (x : X) : Amb (d+1) :=
  -tang (scaledRef I v g x) (∑ y, I.ops.cov x y • tang (scaledRef I v g y)
    (∑ r, I.full r y • scaledOffset I v g r))

omit [Fintype X] [Fintype Y] in
theorem scaled_ref_smooth (x : X) {r : ℕ∞} :
    ContDiff ℝ r (fun g => scaledRef I v g x) :=
  contDiff_const.add (contDiff_id.smul (out_base_smooth _))

theorem scaled_offset_smooth (r : RowOf X ⊕ Y) {k : ℕ∞} :
    ContDiff ℝ k (fun g => scaledOffset I v g r) := by
  unfold scaledOffset
  apply ContDiff.sub
  · cases r with
    | inl r => exact ContDiff.sum fun x _ => (out_base_smooth _).const_smul _
    | inr y => exact contDiff_const
  · exact ContDiff.sum fun s _ =>
      (ContDiff.sum fun y _ => (out_base_smooth _).const_smul _).const_smul _

theorem scaled_mean_smooth (x : X) {r : ℕ∞} :
    ContDiff ℝ r (fun g => scaledMean I v g x) := by
  have htang {f h : ℝ → Amb (d+1)} (hf : ContDiff ℝ r f) (hh : ContDiff ℝ r h) :
      ContDiff ℝ r (fun g => tang (f g) (h g)) := by
    unfold tang
    exact hh.sub ((hf.inner ℝ hh).smul hf)
  unfold scaledMean
  apply ContDiff.neg
  apply htang (scaled_ref_smooth I v x)
  apply ContDiff.sum
  intro y _
  apply ContDiff.const_smul _
  apply htang (scaled_ref_smooth I v y)
  exact ContDiff.sum fun r _ => (scaled_offset_smooth I v r).const_smul _

private theorem row_scaled {A : Type} [Fintype A] (a : A → ℝ) (u : A → Amb (d+1))
    (g : ℝ) (ha : ∑ x, a x = 0) :
    (∑ x, a x • (pole d + g • u x)) = g • ∑ x, a x • u x := by
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, ha, zero_smul,
    zero_add, Finset.smul_sum, mul_comm]

theorem path_offset_scaled (Z : X → Amb (d+1)) (g : ℝ)
    (hg : ∀ y, g^2*‖v y‖^2 ≤ 1/4) (r : RowOf X ⊕ Y) :
    pathOffset I (legValue (pole d) (fun y => liftTail (v y)) Z) r g =
      g • scaledOffset I v g r := by
  let φ := legValue (pole d) (fun y => liftTail (v y)) Z
  have ho (y : Y) : pathOut φ y g = pole d + g • outBase (v y) g :=
    (path_out_chart v Z g y).trans (out_base_chart (v y) g (hg y)).symm
  have hdual (s : RowOf Y) : pathDual I φ s g =
      g • ∑ y, I.rows' s y • outBase (v y) g := by
    unfold pathDual pathApply
    rw [tsum_fintype]
    simp_rw [ho]
    exact row_scaled _ _ _ (by
      unfold SigmaModel.FormalInput.rows'
      simpa only [tsum_fintype] using finite_row_sum I.coarse.step I.c₀ I.ops.root' s)
  have hcarry : pathCarry I φ r g =
      g • ∑ s, I.ops.isoM r s • ∑ y, I.rows' s y • outBase (v y) g := by
    unfold pathCarry pathApply
    rw [tsum_fintype]
    simp_rw [hdual, smul_comm _ g, ← Finset.smul_sum]
  change pathOffset I φ r g = _
  rw [pathOffset,pathPhysicalAt,Pi.sub_apply,hcarry]
  cases r with
  | inl ρ =>
    simp only [Sum.elim_inl, pathApply, pathRef, tsum_fintype, ho, scaledOffset]
    rw [row_scaled _ _ _ (by
      unfold SigmaModel.FormalInput.rows
      simpa only [tsum_fintype] using finite_row_sum I.fine.step I.c₀ I.ops.root ρ)]
    module
  | inr Y =>
    simp [scaledOffset]

theorem path_mean_scaled (Z : X → Amb (d+1)) (g : ℝ)
    (hg : ∀ y, g^2*‖v y‖^2 ≤ 1/4) (x : X) :
    pathMean I (legValue (pole d) (fun y => liftTail (v y)) Z) x g =
      g • scaledMean I v g x := by
  have href (x : X) :
      pathRef I (legValue (pole d) (fun y => liftTail (v y)) Z) x g =
        scaledRef I v g x :=
    (path_out_chart v Z g (I.parent x)).trans (out_base_chart _ g (hg _)).symm
  unfold pathMean scaledMean pathApply
  simp_rw [href, path_offset_scaled I v Z g hg, tsum_fintype, smul_comm _ g,
    ← Finset.smul_sum, ← GaussianCoordinates.tang_apply, map_smul]
  simp_rw [kerT, smul_comm _ g, ← Finset.smul_sum, map_smul, smul_neg]

end

end SigmaModel.DriftFoldedJets
