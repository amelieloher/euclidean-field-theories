module

public import SigmaModel.Proofs.Lift.FlatCost.LocalSlice
public import SigmaModel.Proofs.Lift.FlatCost.PolyGraph
import Mathlib.Algebra.BigOperators.Fin

/-! Smooth local relative-chord products for LiftFlatPoly (L3892–L3896, L1063–L1072). -/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlat

noncomputable section

def productCorrection : (h : ℕ) → ℝ → (Fin h → ℝ) → (Fin h → ℝ) → ℝ
  | 0, _, _, _ => 0
  | h + 1, t, A, B =>
      B 0 * (∏ i : Fin h, (A i.succ + t * B i.succ)) +
        A 0 * productCorrection h t (fun i => A i.succ) (fun i => B i.succ)

theorem product_expansion (h : ℕ) (t : ℝ) (A B : Fin h → ℝ) :
    (∏ i, (A i + t * B i)) = (∏ i, A i) + t * productCorrection h t A B := by
  induction h with
  | zero => simp [productCorrection]
  | succ h ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := A), productCorrection]
    have he := ih (fun i => A i.succ) (fun i => B i.succ)
    linear_combination A 0 * he

theorem contDiffAt_productCorrection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {p : E} {t : E → ℝ} (ht : ContDiffAt ℝ k t p)
    (h : ℕ) (A B : Fin h → E → ℝ)
    (hA : ∀ i, ContDiffAt ℝ k (A i) p) (hB : ∀ i, ContDiffAt ℝ k (B i) p) :
    ContDiffAt ℝ k (fun p => productCorrection h (t p) (fun i => A i p) (fun i => B i p)) p := by
  induction h with
  | zero => exact contDiffAt_const
  | succ h ih =>
    exact ((hB 0).mul (contDiffAt_prod fun i _ => (hA i.succ).add (ht.mul (hB i.succ)))).add
      ((hA 0).mul (ih (fun i => A i.succ) (fun i => B i.succ)
        (fun i => hA i.succ) (fun i => hB i.succ)))

abbrev PairLabels (h : ℕ) := Option (Fin h × Bool)

def pairLeading {h n : ℕ} (v : PairLabels h → Amb n) : ℝ :=
  ∏ i, pairPrimary (v none) (v (some (i, false))) (v (some (i, true)))

def scaledPairProduct {h n : ℕ} (p : Slice (PairLabels h) n) : ℝ :=
  ∏ i, pairScaled p.1 (sliceInput p none)
    (sliceInput p (some (i, false))) (sliceInput p (some (i, true)))

def correctedPairProduct {h n : ℕ} (p : Slice (PairLabels h) n) : ℝ :=
  productCorrection h p.1
    (fun i => pairPrimary (sliceInput p none)
      (sliceInput p (some (i, false))) (sliceInput p (some (i, true))))
    (fun i => pairCorrection p.1 (sliceInput p none)
      (sliceInput p (some (i, false))) (sliceInput p (some (i, true))))

theorem scaledPairProduct_eq {h n : ℕ} (p : Slice (PairLabels h) n) :
    scaledPairProduct p = pairLeading (sliceInput p) + p.1 * correctedPairProduct p :=
  product_expansion h _ _ _

private theorem smooth_pairCorrection {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {p : E} {k : WithTop ℕ∞}
    {t : E → ℝ} {o v w : E → Amb n} (ht : ContDiffAt ℝ k t p)
    (ho : ContDiffAt ℝ k o p) (hv : ContDiffAt ℝ k v p) (hw : ContDiffAt ℝ k w p)
    (hO : 0 < 1 - t p * ‖o p‖ ^ 2) (hV : 0 < 1 - t p * ‖v p‖ ^ 2)
    (hW : 0 < 1 - t p * ‖w p‖ ^ 2) :
    ContDiffAt ℝ k (fun x => pairCorrection (t x) (o x) (v x) (w x)) p := by
  have db := (contDiffAt_heightDefect ht hv hV).sub (contDiffAt_heightDefect ht ho hO)
  have dc := (contDiffAt_heightDefect ht hw hW).sub (contDiffAt_heightDefect ht ho hO)
  have hb := hv.sub ho
  have hc := hw.sub ho
  have hb2 := (hb.inner ℝ hb).add (ht.mul (db.pow 2))
  have hc2 := (hc.inner ℝ hc).add (ht.mul (dc.pow 2))
  simpa only [pairCorrection, chordScaledSq, real_inner_self_eq_norm_sq]
    using (db.mul dc).sub ((hb2.mul hc2).div_const 4)

theorem scaledPairProduct_smooth {h n : ℕ} {p : Slice (PairLabels h) n}
    (hp : p ∈ sliceBox (PairLabels h) n) :
    ContDiffAt ℝ 5 scaledPairProduct p := by
  have ht : |p.1| ≤ 1 / 4096 := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp.1
  have hpos (i : PairLabels h) := radicand_pos ht (sliceInput_norm hp i)
  have hd (i : PairLabels h) := contDiffAt_sliceInput hp i 5
  exact contDiffAt_prod fun i _ => contDiffAt_pairScaled contDiffAt_fst (hd none)
    (hd (some (i, false))) (hd (some (i, true))) (hpos none)
    (hpos (some (i, false))) (hpos (some (i, true)))

theorem correctedPairProduct_smooth {h n : ℕ} {p : Slice (PairLabels h) n}
    (hp : p ∈ sliceBox (PairLabels h) n) :
    ContDiffAt ℝ 5 correctedPairProduct p := by
  have ht : |p.1| ≤ 1 / 4096 := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp.1
  have hpos (i : PairLabels h) := radicand_pos ht (sliceInput_norm hp i)
  have hd (i : PairLabels h) := contDiffAt_sliceInput hp i 5
  apply contDiffAt_productCorrection contDiffAt_fst h
  · intro i
    exact ((hd (some (i, false))).sub (hd none)).inner ℝ
      ((hd (some (i, true))).sub (hd none))
  · intro i
    exact smooth_pairCorrection contDiffAt_fst (hd none)
      (hd (some (i, false))) (hd (some (i, true))) (hpos none)
      (hpos (some (i, false))) (hpos (some (i, true)))

end

end SigmaModel.LiftFlat
