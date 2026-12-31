module
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Torus
public import YMFlow.M1.Defs.Gauge
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Paper.Defs.S8
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.PJ4
import YMFlow.Lib.Taylor.Taylor10

/-!
# The tree gauge under gauge transformations, and the size of `U^𝒯`

* `treeFix_gaugeAct`: `(gU)^𝒯 = g̃ U^𝒯` with `g̃(x) = g(b y)` on the cell of `b y` (the path products are
  covariant); so `𝒱_ε` is invariant under the gauge transformations which are one on the coarse torus.
* `absSU_treeFix_le`: if every link of `U` is at most `r`, every link of `U^𝒯` is at most `(8b+1) r` (the tree
  paths have fewer than `4b` links).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

variable {N : ℕ} {ε : ℝ}

section Paths

variable {R : Type} [CommRing R]

end Paths

theorem treeGaugeT_gaugeAct (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus (K.fineSide Lc)) N)
    (U : Field (Torus (K.fineSide Lc)) (SU N)) (x : Pt (Torus (K.fineSide Lc))) :
    treeGaugeT K (gaugeAct g U) x =
      g (coarsePt (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) (cellBase K.b x)) * treeGaugeT K U x *
        (g x)⁻¹ := by
  unfold treeGaugeT
  rw [Lib.SUChart.pathProd_gaugeAct, Lib.Taylor.coarse_add_cellOff]

/-- **`(gU)^𝒯 = g̃ U^𝒯`** with `g̃(x) = g(b y)` for `x` in the cell of `b y`. -/
theorem treeFix_gaugeAct (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus (K.fineSide Lc)) N)
    (U : Field (Torus (K.fineSide Lc)) (SU N)) :
    treeFix K (gaugeAct g U) =
      gaugeAct (fun x => g (coarsePt (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) (cellBase K.b x)))
        (treeFix K U) := by
  funext e
  simp only [treeFix, gaugeAct, treeGaugeT_gaugeAct]
  group

theorem treeFix_coarseOne (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus (K.fineSide Lc)) N)
    (hg : IsCoarseOneGauge K g) (U : Field (Torus (K.fineSide Lc)) (SU N)) :
    treeFix K (gaugeAct g U) = treeFix K U := by
  rw [treeFix_gaugeAct]
  funext e
  simp [gaugeAct, hg _]

theorem mem_regionV_gauge (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus (K.fineSide Lc)) N)
    (hg : IsCoarseOneGauge K g) (ε' : ℝ) (U : Field (Torus (K.fineSide Lc)) (SU N)) :
    gaugeAct g U ∈ regionV K Lc ε' ↔ U ∈ regionV K Lc ε' := by
  simp only [regionV, Set.mem_setOf_eq, treeFix_coarseOne K g hg]

section Bounds

variable {R : Type} [CommRing R]

theorem absSU_segPos (hN : 0 < N) (U : Field R (SU N)) {r : ℝ} (hU : ∀ e, absSU (U e) ≤ r) (p : Pt R)
    (i : Dir) (k : ℕ) : absSU (segPos U p i k) ≤ k * r := by
  induction k with
  | zero => simp [segPos, Lib.Critical.absSU_one hN]
  | succ k ih =>
    simp only [segPos]
    refine (Lib.Resolvent.absSU_mul hN _ _).trans ?_
    push_cast
    linarith [hU (p + (k : R) • unit i, i)]

theorem absSU_pathProd (hN : 0 < N) (U : Field R (SU N)) {r : ℝ} (hU : ∀ e, absSU (U e) ≤ r) (o : Pt R)
    (z : Pt ℤ) (hz : ∀ k, 0 ≤ z k) : absSU (pathProd U o z) ≤ (∑ k, (z k).toNat : ℕ) * r := by
  have hs : ∀ (p : Pt R) (k : Dir), absSU (segProd U p k (z k)) ≤ (z k).toNat * r := by
    intro p k
    unfold segProd
    rw [if_pos (hz k)]
    exact absSU_segPos hN U hU p k _
  unfold pathProd
  have m := Lib.Resolvent.absSU_mul hN
  have a1 := m (segProd U (pathPt o z 0) 0 (z 0) * segProd U (pathPt o z 1) 1 (z 1) *
    segProd U (pathPt o z 2) 2 (z 2)) (segProd U (pathPt o z 3) 3 (z 3))
  have a2 := m (segProd U (pathPt o z 0) 0 (z 0) * segProd U (pathPt o z 1) 1 (z 1))
    (segProd U (pathPt o z 2) 2 (z 2))
  have a3 := m (segProd U (pathPt o z 0) 0 (z 0)) (segProd U (pathPt o z 1) 1 (z 1))
  simp only [Fin.sum_univ_four]
  push_cast
  linarith [hs (pathPt o z 0) 0, hs (pathPt o z 1) 1, hs (pathPt o z 2) 2, hs (pathPt o z 3) 3]

end Bounds

theorem absSU_treeGaugeT (K : Construction N ε) {Lc : ℕ+} (U : Field (Torus (K.fineSide Lc)) (SU N))
    {r : ℝ} (hr : 0 ≤ r) (hU : ∀ e, absSU (U e) ≤ r) (x : Pt (Torus (K.fineSide Lc))) :
    absSU (treeGaugeT K U x) ≤ 4 * K.b * r := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hb : 0 < K.b := by have := K.three_le_b; omega
  unfold treeGaugeT
  refine (absSU_pathProd hN U hU _ _ fun k => Int.natCast_nonneg _).trans ?_
  have hk : ∀ k, (cellOff K.b x k).toNat ≤ K.b := fun k => by
    simp only [cellOff, Int.toNat_natCast]
    exact (Nat.mod_lt _ hb).le
  have : (∑ k, (cellOff K.b x k).toNat : ℕ) ≤ 4 * K.b := by
    calc (∑ k, (cellOff K.b x k).toNat : ℕ) ≤ ∑ _k : Dir, K.b := Finset.sum_le_sum fun k _ => hk k
      _ = 4 * K.b := by simp
  have h' : ((∑ k, (cellOff K.b x k).toNat : ℕ) : ℝ) ≤ 4 * K.b := by exact_mod_cast this
  exact mul_le_mul_of_nonneg_right h' hr

/-- **The size of `U^𝒯`.** -/
theorem absSU_treeFix_le (K : Construction N ε) {Lc : ℕ+} (U : Field (Torus (K.fineSide Lc)) (SU N))
    {r : ℝ} (hr : 0 ≤ r) (hU : ∀ e, absSU (U e) ≤ r) (e : Link (Torus (K.fineSide Lc))) :
    absSU (treeFix K U e) ≤ (8 * K.b + 1) * r := by
  have hN : 0 < N := by have := K.two_le_N; omega
  simp only [treeFix, gaugeAct]
  refine (Lib.Resolvent.absSU_mul hN _ _).trans ?_
  rw [Lib.Resolvent.absSU_inv]
  have h1 := (Lib.Resolvent.absSU_mul hN (treeGaugeT K U e.1) (U e))
  have h2 := absSU_treeGaugeT K U hr hU e.1
  have h3 := absSU_treeGaugeT K U hr hU e.tgt
  linarith [hU e]

end YMFlow.M2.Proofs.Output
