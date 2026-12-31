module

public import YMFlow.M1.Defs.Gauge
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# TreeGauge: covariance of the path products and of the loop holonomies

For every coordinate ring `R` (`ℤ` or `ZMod L`): the step of `segProd`, the gauge covariance of
`segProd`, `pathProd` and `loopHol`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.TreeGauge

open YMFlow

variable {R : Type} [CommRing R] {N : ℕ}

/-- The point of `R⁴` with the integer coordinates `w`. -/
def cst (w : Pt ℤ) : Pt R := fun a => ((w a : ℤ) : R)

theorem cst_add (a b : Pt ℤ) : (cst (a + b) : Pt R) = cst a + cst b := by
  funext x
  simp [cst]

theorem cst_unit (i : Dir) : (cst (unit i : Pt ℤ) : Pt R) = unit i := by
  funext x
  by_cases h : x = i <;> simp [cst, unit, h]

theorem pt_step (p : Pt R) (i : Dir) (t : ℤ) :
    p + ((t : ℤ) : R) • unit i + unit i = p + (((t + 1 : ℤ)) : R) • unit i := by
  push_cast
  rw [add_smul, one_smul, add_assoc]

theorem segProd_step {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) (t : ℤ) :
    segProd U p i (t + 1) = segProd U p i t * U (p + ((t : ℤ) : R) • unit i, i) := by
  rcases le_or_gt 0 t with ht | ht
  · exact segProd_succ U p i ht
  · rw [segProd_neg U p i ht]
    group

theorem segProd_step' {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) (t : ℤ) :
    segProd U p i t = segProd U p i (t + 1) * (U (p + ((t : ℤ) : R) • unit i, i))⁻¹ := by
  rw [segProd_step]
  group

theorem segProd_gauge (g : Gauge R N) (U : Field R (SU N)) (p : Pt R) (i : Dir) (t : ℤ) :
    segProd (gaugeAct g U) p i t = g p * segProd U p i t * (g (p + ((t : ℤ) : R) • unit i))⁻¹ := by
  induction t using Int.induction_on with
  | zero => simp [segProd_zero]
  | succ k ih =>
    rw [segProd_step (gaugeAct g U), segProd_step U, ih]
    simp only [gaugeAct, Link.tgt, pt_step]
    group
  | pred k ih =>
    have e : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    rw [segProd_step' (gaugeAct g U), segProd_step' U, e, ih]
    simp only [gaugeAct, Link.tgt, pt_step, e]
    group

theorem pathPt_succ (o : Pt R) (z : Pt ℤ) (k : Dir) :
    pathPt o z ((k : ℕ) + 1) = pathPt o z k + ((z k : ℤ) : R) • unit k := by
  funext a
  fin_cases k <;> fin_cases a <;> simp [pathPt, Fin.sum_univ_four, unit]

theorem pathPt_four (o : Pt R) (z : Pt ℤ) : pathPt o z 4 = o + cst z := by
  funext a
  fin_cases a <;> simp [pathPt, Fin.sum_univ_four, unit, cst]

theorem pathProd_gauge (g : Gauge R N) (U : Field R (SU N)) (o : Pt R) (z : Pt ℤ) :
    pathProd (gaugeAct g U) o z = g o * pathProd U o z * (g (o + cst z))⁻¹ := by
  unfold pathProd
  rw [segProd_gauge, segProd_gauge, segProd_gauge, segProd_gauge]
  have h1 := pathPt_succ o z 0
  have h2 := pathPt_succ o z 1
  have h3 := pathPt_succ o z 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] at h1 h2 h3
  rw [← h1, ← h2, ← h3]
  have h4' : pathPt o z 3 + ((z 3 : ℤ) : R) • unit 3 = o + cst z := by
    rw [← pathPt_four]
    exact (pathPt_succ o z 3).symm
  rw [h4', Lib.Resolvent.pathPt_zero]
  group

theorem loopHol_gauge (g : Gauge R N) (U : Field R (SU N)) (o : Pt R) (z : Pt ℤ) (i : Dir) :
    loopHol (gaugeAct g U) o z i = g o * loopHol U o z i * (g o)⁻¹ := by
  have e : (o + fun k => ((z k : ℤ) : R)) = o + cst z := rfl
  have e2 : o + cst z + unit i = o + cst (z + unit i) := by
    rw [cst_add, cst_unit, add_assoc]
  unfold loopHol
  rw [pathProd_gauge, pathProd_gauge, e]
  simp only [gaugeAct, Link.tgt, e2]
  group

end YMFlow.M1.TreeGauge
