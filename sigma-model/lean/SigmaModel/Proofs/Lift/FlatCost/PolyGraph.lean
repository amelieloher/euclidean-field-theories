module

public import SigmaModel.Proofs.Lift.FlatCost.Graph
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local polynomial factors for LiftFlatPoly (L3892–L3896 and L1063–L1072)
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlat

noncomputable section

def pairPrimary {n : ℕ} (o v w : Amb n) : ℝ :=
  inner ℝ (v - o) (w - o)

def chordScaledSq {n : ℕ} (t : ℝ) (o v : Amb n) : ℝ :=
  ‖v - o‖ ^ 2 + t * (heightDefect t v - heightDefect t o) ^ 2

def pairCorrection {n : ℕ} (t : ℝ) (o v w : Amb n) : ℝ :=
  (heightDefect t v - heightDefect t o) * (heightDefect t w - heightDefect t o) -
    chordScaledSq t o v * chordScaledSq t o w / 4

def pairScaled {n : ℕ} (t : ℝ) (o v w : Amb n) : ℝ :=
  pairPrimary o v w + t * pairCorrection t o v w

private theorem proj_pair_sub {n : ℕ} (o v w : Sph n) :
    inner ℝ (Bg.spinProj (o : Amb n) (v : Amb n)) (Bg.spinProj (o : Amb n) (w : Amb n)) =
      inner ℝ ((v : Amb n) - o) ((w : Amb n) - o) -
        ‖(v : Amb n) - o‖ ^ 2 * ‖(w : Amb n) - o‖ ^ 2 / 4 := by
  rw [norm_sub_sq_real, norm_sub_sq_real]
  simp only [Bg.spinProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  rw [real_inner_comm (v : Amb n) (o : Amb n), real_inner_comm (w : Amb n) (o : Amb n)]
  ring

theorem read_projected_pair {n : ℕ} (e o v w : Sph n) (g : ℝ) (a b c : Amb n)
    (ha : inner ℝ (e : Amb n) a = 0) (hb : inner ℝ (e : Amb n) b = 0)
    (hc : inner ℝ (e : Amb n) c = 0)
    (hA : 0 ≤ 1 - g ^ 2 * ‖a‖ ^ 2) (hB : 0 ≤ 1 - g ^ 2 * ‖b‖ ^ 2)
    (hC : 0 ≤ 1 - g ^ 2 * ‖c‖ ^ 2)
    (ho : (o : Amb n) = graphHeight (g ^ 2) a • (e : Amb n) + g • a)
    (hv : (v : Amb n) = graphHeight (g ^ 2) b • (e : Amb n) + g • b)
    (hw : (w : Amb n) = graphHeight (g ^ 2) c • (e : Amb n) + g • c) :
    inner ℝ (Bg.spinProj (o : Amb n) (v : Amb n)) (Bg.spinProj (o : Amb n) (w : Amb n)) =
      g ^ 2 * pairScaled (g ^ 2) a b c := by
  have diff (q : Sph n) (d : Amb n) (hD : 0 ≤ 1 - g ^ 2 * ‖d‖ ^ 2)
      (hq : (q : Amb n) = graphHeight (g ^ 2) d • (e : Amb n) + g • d) :
      (q : Amb n) - (o : Amb n) =
        (g ^ 2 * (heightDefect (g ^ 2) d - heightDefect (g ^ 2) a)) • (e : Amb n) +
          g • (d - a) := by
    rw [hq, ho, add_sub_add_comm, ← sub_smul, ← smul_sub, height_eq hD, height_eq hA]
    ring_nf
  have hab : inner ℝ (e : Amb n) (b - a) = 0 := by simp [inner_sub_right, ha, hb]
  have hac : inner ℝ (e : Amb n) (c - a) = 0 := by simp [inner_sub_right, ha, hc]
  rw [proj_pair_sub, diff v b hB hv, diff w c hC hw, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, graph_inner e hab hac, graph_inner e hab hab,
    graph_inner e hac hac]
  simp only [pairScaled, pairPrimary, pairCorrection, chordScaledSq, real_inner_self_eq_norm_sq]
  ring

theorem contDiffAt_pairScaled {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {k : WithTop ℕ∞}
    {t : E → ℝ} {o v w : E → Amb n} (ht : ContDiffAt ℝ k t p)
    (ho : ContDiffAt ℝ k o p) (hv : ContDiffAt ℝ k v p) (hw : ContDiffAt ℝ k w p)
    (hO : 0 < 1 - t p * ‖o p‖ ^ 2) (hV : 0 < 1 - t p * ‖v p‖ ^ 2)
    (hW : 0 < 1 - t p * ‖w p‖ ^ 2) :
    ContDiffAt ℝ k (fun x => pairScaled (t x) (o x) (v x) (w x)) p := by
  have db := (contDiffAt_heightDefect ht hv hV).sub (contDiffAt_heightDefect ht ho hO)
  have dc := (contDiffAt_heightDefect ht hw hW).sub (contDiffAt_heightDefect ht ho hO)
  have hb := hv.sub ho
  have hc := hw.sub ho
  have hb2 := (hb.inner ℝ hb).add (ht.mul (db.pow 2))
  have hc2 := (hc.inner ℝ hc).add (ht.mul (dc.pow 2))
  simpa only [pairScaled, pairPrimary, pairCorrection, chordScaledSq, real_inner_self_eq_norm_sq]
    using (hb.inner ℝ hc).add (ht.mul ((db.mul dc).sub ((hb2.mul hc2).div_const 4)))

end

end SigmaModel.LiftFlat
