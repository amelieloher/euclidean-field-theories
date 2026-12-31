module

public import SigmaModel.Proofs.Del.DiskChange.Recovery
import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Assembly of p.del.disk
Continuity of the site gradients, and children of a ball lie in a ball.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

theorem siteDerivative_continuous {R : ℕ} [NeZero R] {f : Spins R 3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ)) (x : Site R R) :
    Continuous fun q => siteDerivativeSq f q x := by
  have ho : IsOpen (ambientChart (Set.univ : Set (Spins R 3))) :=
    CompactLocalCentres.isOpen_ambientChart _ isOpen_univ
  have h1 : ContinuousOn (fderiv ℝ (normalizedExtension f)) (ambientChart Set.univ) :=
    hf.continuousOn_fderiv_of_isOpen ho (by simp)
  have hc : Continuous (fun q : Spins R 3 => Bg.ambientConfig q) := by
    unfold Bg.ambientConfig
    exact continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have h2 : Continuous fun q : Spins R 3 => derivative f q := by
    refine h1.comp_continuous hc fun q => ?_
    exact CompactLocalCentres.ambientChart_coe _ q (Set.mem_univ q)
  unfold siteDerivativeSq
  refine continuous_finsetSum _ fun j _ => ?_
  refine Continuous.pow ?_ 2
  refine h2.clm_apply ?_
  refine (continuous_single x).comp ?_
  have h3 : Continuous fun q : Spins R 3 => (q x : Amb 3) :=
    continuous_subtype_val.comp (continuous_apply x)
  unfold Bg.spinProj
  fun_prop

theorem smooth_parts {R : ℕ} [NeZero R] {f : Spins R 3 → ℂ}
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ)) :
    ContDiffOn ℝ ∞ (normalizedExtension fun q => (f q).re) (ambientChart Set.univ) ∧
    ContDiffOn ℝ ∞ (normalizedExtension fun q => (f q).im) (ambientChart Set.univ) := by
  have h1 : (normalizedExtension fun q => (f q).re) = fun v => (normalizedExtension f v).re := by
    funext v; unfold normalizedExtension; split <;> simp
  have h2 : (normalizedExtension fun q => (f q).im) = fun v => (normalizedExtension f v).im := by
    funext v; unfold normalizedExtension; split <;> simp
  rw [h1,h2]
  exact ⟨Complex.reCLM.contDiff.comp_contDiffOn hf,Complex.imCLM.contDiff.comp_contDiffOn hf⟩

theorem siteSq_continuous {R : ℕ} [NeZero R] {f : Spins R 3 → ℂ}
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ)) (x : Site R R) :
    Continuous fun q => complexSiteSq f q x := by
  unfold complexSiteSq
  exact (siteDerivative_continuous (smooth_parts hf).1 x).add
    (siteDerivative_continuous (smooth_parts hf).2 x)

/-- One coordinate of the children of a site at distance m. -/
theorem corner_coord {g : Grid} (hF : DelChildFaces.Stmt) (hg : g.Legal) (x : ZMod g.fine)
    (y : ZMod g.coarse) {m : ℕ}
    (h : ((axisIndex g.L g.remainder x.val : ZMod g.coarse)-y).valMinAbs.natAbs ≤ m) :
    ((x-(axisStart g.L g.remainder y.val : ZMod g.fine)).valMinAbs.natAbs) ≤ g.L*m+3*g.L := by
  let e : ℤ := ((axisIndex g.L g.remainder x.val : ZMod g.coarse)-y).valMinAbs
  let z : ℤ := x.val
  let p : ℤ := g.liftAxis z-e
  have hf0 : (0:ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
  have hc0 : (0:ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
  have hzl : z < (g.fine : ℤ) := Int.ofNat_lt.2 (ZMod.val_lt x)
  have hzn : z.toNat = x.val := Int.toNat_natCast _
  have hz : g.liftAxis z = axisIndex g.L g.remainder x.val := by
    unfold Grid.liftAxis
    have h1 : z / (g.fine : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by positivity) hzl
    have h2 : z % (g.fine : ℤ) = z := Int.emod_eq_of_lt (by positivity) hzl
    rw [h1,h2,hzn]; simp
  have he : (e : ZMod g.coarse) = (axisIndex g.L g.remainder x.val : ZMod g.coarse)-y :=
    ZMod.coe_valMinAbs _
  have hp : (p : ZMod g.coarse) = y := by
    simp only [p]
    rw [Int.cast_sub,he,hz]; push_cast; ring
  have hpv : (p % (g.coarse : ℤ)).toNat = y.val := by
    rw [← hp,← Int.toNat_natCast (ZMod.val (p : ZMod g.coarse)),ZMod.val_intCast]
  have hem : |g.liftAxis z-p| ≤ g.coarse := by
    simp only [p,sub_sub_cancel]
    have h1 := ZMod.natAbs_valMinAbs_le ((axisIndex g.L g.remainder x.val : ZMod g.coarse)-y)
    rw [Int.abs_eq_natAbs]
    have : e.natAbs ≤ g.coarse := h1.trans (Nat.div_le_self _ _)
    exact_mod_cast this
  have key := (hF g hg).2.2 p z hem
  simp only [hpv] at key
  set c : ℤ := (p/(g.coarse : ℤ))*(g.fine : ℤ)+(axisStart g.L g.remainder y.val : ℤ)
  have h1 : ((z-c : ℤ) : ZMod g.fine) = x-(axisStart g.L g.remainder y.val : ZMod g.fine) := by
    simp only [c,z]; push_cast; simp
  rw [← h1]
  have h2 : ((z-c : ℤ) : ZMod g.fine).valMinAbs.natAbs ≤ (z-c).natAbs :=
    ZMod.natAbs_min_of_le_div_two _ _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  refine h2.trans ?_
  have h3 : g.liftAxis z-p = e := by simp [p]
  rw [h3] at key
  have h4 : |e| ≤ m := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have h5 : |(g.L:ℤ)*e| ≤ g.L*m := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ g.L)]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : |z-c| ≤ g.L*m+3*g.L := by
    have := abs_sub_abs_le_abs_sub (z-c) ((g.L:ℤ)*e)
    linarith
  rw [Int.abs_eq_natAbs] at h6
  exact_mod_cast h6

theorem mem_ball_of_dist {R : ℕ} [NeZero R] {x o : Site R R} {r : ℕ} (h : siteDist x o ≤ r) :
    x ∈ Compact.ball o r := by
  have h1 := DelPairedReverse.nbhd_ball (A := {o}) (o := o) (r := 0) (s := r)
    (by rw [Finset.singleton_subset_iff,DelPairedReverse.mem_ball_iff]
        exact ⟨⟨0,by omega,by simp⟩,0,by omega,by simp⟩)
  rw [Nat.zero_add] at h1
  refine h1 ?_
  simp only [Compact.neighbourhood,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨o,Finset.mem_singleton_self o,h⟩

theorem dist_of_mem_ball {R : ℕ} [NeZero R] {x o : Site R R} {r : ℕ}
    (h : x ∈ Compact.ball o r) : siteDist x o ≤ 2*r := by
  obtain ⟨⟨i,hi,h1⟩,j,hj,h2⟩ := DelPairedReverse.mem_ball_iff.1 h
  have key : ∀ (a b : ZMod R) (i : ℕ), i < 2*r+1 → a = b-r+i →
      (a-b).valMinAbs.natAbs ≤ r := by
    intro a b i hi hab
    have h3 : (((i:ℤ)-r : ℤ) : ZMod R) = a-b := by rw [hab]; push_cast; ring
    have h4 := ZMod.natAbs_min_of_le_div_two R (a-b).valMinAbs ((i:ℤ)-r)
      ((ZMod.coe_valMinAbs _).trans h3.symm) (ZMod.natAbs_valMinAbs_le _)
    omega
  unfold siteDist
  have := key _ _ i hi h1
  have := key _ _ j hj h2
  omega

/-- The children of a neighbourhood of a ball lie in a ball about the corner. -/
theorem children_ball (hF : DelChildFaces.Stmt) {g : Grid} (hg : g.Legal) (o : g.Y) (a w : ℕ)
    (x : g.X) (hx : g.index x ∈ Compact.neighbourhood (Compact.ball o a) w) :
    x ∈ Compact.ball (refineCorner g o) (2*(g.L*(2*(a+w))+3*g.L)) := by
  have h1 := dist_of_mem_ball (DelPairedReverse.nbhd_ball subset_rfl hx)
  refine mem_ball_of_dist ?_
  unfold siteDist at h1 ⊢
  have h2 := corner_coord hF hg x.1 o.1 (m := 2*(a+w)) (by
    refine le_trans ?_ (le_trans (Nat.le_add_right _ _) h1)
    exact le_rfl)
  have h3 := corner_coord hF hg x.2 o.2 (m := 2*(a+w)) (by
    refine le_trans ?_ (le_trans (Nat.le_add_left _ _) h1)
    exact le_rfl)
  unfold refineCorner
  dsimp only at h2 h3 ⊢
  omega

end SigmaModel.DelDiskChange
