module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-!
# Sphere graph identities for LiftFlatCost and LiftFlatPoly (L3892–L3900)

The height defect divided by the squared scale is smooth at scale zero.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlat

noncomputable section

def graphHeight {n : ℕ} (t : ℝ) (v : Amb n) : ℝ :=
  Real.sqrt (1 - t * ‖v‖ ^ 2)

def heightDefect {n : ℕ} (t : ℝ) (v : Amb n) : ℝ :=
  -‖v‖ ^ 2 / (1 + graphHeight t v)

theorem height_eq {n : ℕ} {t : ℝ} {v : Amb n} (ht : 0 ≤ 1 - t * ‖v‖ ^ 2) :
    graphHeight t v = 1 + t * heightDefect t v := by
  have hp : 0 < 1 + graphHeight t v := by unfold graphHeight; positivity
  have hs : graphHeight t v ^ 2 = 1 - t * ‖v‖ ^ 2 := Real.sq_sqrt ht
  rw [heightDefect, ← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff hp.ne']
  nlinarith only [hs]

theorem heightDefect_eq {n : ℕ} {t : ℝ} {v : Amb n} (ht : 0 ≤ 1 - t * ‖v‖ ^ 2) :
    heightDefect t v = -‖v‖ ^ 2 / 2 - t * heightDefect t v ^ 2 / 2 := by
  have h := Real.sq_sqrt ht
  change graphHeight t v ^ 2 = _ at h
  rw [height_eq ht] at h
  rcases eq_or_ne t 0 with rfl | ht'
  · norm_num [heightDefect, graphHeight]
  · have he : t * (2 * heightDefect t v + t * heightDefect t v ^ 2 + ‖v‖ ^ 2) = 0 := by
      linear_combination h
    linarith [(mul_eq_zero.mp he).resolve_left ht']

theorem contDiffAt_graphHeight {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {k : WithTop ℕ∞}
    {t : E → ℝ} {v : E → Amb n} (ht : ContDiffAt ℝ k t p)
    (hv : ContDiffAt ℝ k v p) (h : 0 < 1 - t p * ‖v p‖ ^ 2) :
    ContDiffAt ℝ k (fun x => graphHeight (t x) (v x)) p := by
  have hs : ContDiffAt ℝ k (fun x => ‖v x‖ ^ 2) p := by
    simpa only [real_inner_self_eq_norm_sq] using hv.inner ℝ hv
  exact (contDiffAt_const.sub (ht.mul hs)).sqrt h.ne'

theorem contDiffAt_heightDefect {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {k : WithTop ℕ∞}
    {t : E → ℝ} {v : E → Amb n} (ht : ContDiffAt ℝ k t p)
    (hv : ContDiffAt ℝ k v p) (h : 0 < 1 - t p * ‖v p‖ ^ 2) :
    ContDiffAt ℝ k (fun x => heightDefect (t x) (v x)) p := by
  have hs : ContDiffAt ℝ k (fun x => ‖v x‖ ^ 2) p := by
    simpa only [real_inner_self_eq_norm_sq] using hv.inner ℝ hv
  have hd : 0 < 1 + graphHeight (t p) (v p) := by unfold graphHeight; positivity
  exact hs.neg.div (contDiffAt_const.add (contDiffAt_graphHeight ht hv h)) hd.ne'

theorem graph_repr {n : ℕ} (e q : Sph n) {g : ℝ} {v : Amb n}
    (h : 0 ≤ inner ℝ (e : Amb n) (q : Amb n)) (hv : Bg.spinProj e q = g • v) :
    (q : Amb n) = graphHeight (g ^ 2) v • (e : Amb n) + g • v := by
  have he := Bg.ZonalWeighted.graph_proj e q h
  rw [hv] at he
  simpa [Bg.ZonalWeighted.graph, graphHeight, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    using he.symm

theorem graph_inner {n : ℕ} (e : Sph n) {v w : Amb n}
    (hv : inner ℝ (e : Amb n) v = 0) (hw : inner ℝ (e : Amb n) w = 0)
    (a b g : ℝ) :
    inner ℝ (a • (e : Amb n) + g • v) (b • (e : Amb n) + g • w) =
      a * b + g ^ 2 * inner ℝ v w := by
  have hv' : inner ℝ v (e : Amb n) = 0 := by
    rw [real_inner_comm]; exact hv
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hv', hw, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, mul_zero,
    zero_add, add_zero]
  ring

end

end SigmaModel.LiftFlat
