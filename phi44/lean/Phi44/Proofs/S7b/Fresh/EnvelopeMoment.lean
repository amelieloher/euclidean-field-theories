module

public import Phi44.Proofs.S7b.Fresh.Moment
public import Phi44.Proofs.S7b.Fresh.Convolution
import Phi44.Proofs.S7b.Shift.CoarseMoment

/-!
# Envelope moments at the centre of a local factor

Move the conditional moment factor to the envelope centre. The
difference of the two rates pays for the fine-site sum.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N]

/-- Moment bound for one scalar entry of a growing envelope. -/
public theorem env_lp_center {μ : Measure (TorusField N)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : TorusField N → ℝ} (hf : AEStronglyMeasurable f μ)
    {d s r t : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hrt : t < r)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x) {k : ℕ} (I : Fin k → TorusSite N)
    (hpt : ∀ φ, |f φ| ≤ s * envGrowth r w I (d • φ))
    (M : TorusSite N → ℝ) (hM : ∀ v, 0 ≤ M v)
    (hmove : ∀ v x, M v ≤ Real.exp (t * torusDist x v) * M x)
    (hLp : ∀ v, eLpNorm (fun φ => Real.exp (d * |φ v|)) p μ ≤ ENNReal.ofReal (M v)) :
    eLpNorm f p μ ≤ ENNReal.ofReal (s * coerciveExpMass (r - t) *
      ∑ x, w x * (∏ i, kernel r x (I i)) * M x) := by
  refine (env_lp hp hf hd hs hw I hpt M hM hLp).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsum : (∑ x, w x * (∏ i, kernel r x (I i)) * ∑ v, kernel r x v * M v) ≤
      coerciveExpMass (r - t) * ∑ x, w x * (∏ i, kernel r x (I i)) * M x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have hn : 0 ≤ w x * (∏ i, kernel r x (I i)) :=
      mul_nonneg (hw x) (prod_nonneg fun i _ => kernel_nonneg _ _ _)
    have hbound :
        ∑ v, kernel r x v * M v ≤ coerciveExpMass (r - t) * M x := by
      calc
        _ ≤ ∑ v, kernel r x v * (Real.exp (t * torusDist x v) * M x) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hmove v x) (kernel_nonneg _ _ _)
        _ = (∑ v, kernel (r - t) x v) * M x := by
          simp only [← mul_assoc, kernel_mul_growth, sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (kernel_row (sub_pos.mpr hrt) x) (hM x)
    exact (mul_le_mul_of_nonneg_left hbound hn).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum hs).trans_eq (by ring)

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The softened coarse moment factor after moving to the envelope centre. -/
@[expose] public noncomputable def coarseMoment (t : ℝ) (z' : TorusField n) (x : TorusSite (b * n)) :=
  ∑ y, kernel t x (scaleSite b y) * Real.exp (|z' y| / 4)

omit [NeZero b] in
public theorem coarseMoment_nonneg (t : ℝ) (z' : TorusField n) (x : TorusSite (b * n)) :
    0 ≤ coarseMoment t z' x :=
  sum_nonneg fun _ _ => mul_nonneg (kernel_nonneg _ _ _) (Real.exp_nonneg _)

public theorem coarseMoment_move {t : ℝ} (ht : 0 ≤ t) (z' : TorusField n) (v x : TorusSite (b * n)) :
    coarseMoment t z' v ≤ Real.exp (t * torusDist x v) * coarseMoment t z' x := by
  unfold coarseMoment
  simp only [mul_sum, ← mul_assoc]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  rw [coercive_dist_comm x v]
  exact kernel_move ht v x (scaleSite b y)

/-- Two growth factors at the same centre require only one coarse
exponential in the final bound (paper line 1586). -/
public theorem coarseMoment_sq {r : ℝ} (hr : 0 < r) (z' : TorusField n) (x : TorusSite (b * n)) :
    coarseMoment (r / b) z' x ^ 2 ≤
      (2 * (Real.exp (4 * r) * coerciveExpMass (r / 2))) *
        ∑ y, kernel (r / b) x (scaleSite b y) * Real.exp |z' y| := by
  rw [pow_two]
  have h := shift_coarse_exp_product hr x x z'
  change coarseMoment (r / b) z' x * coarseMoment (r / b) z' x ≤ _ at h
  exact h.trans_eq (by
    simp only [show ∀ y, shiftKernel (r / (b : ℝ)) x (scaleSite b y) =
      kernel (r / b) x (scaleSite b y) from fun _ => rfl]
    ring)

end Phi44.Proofs.Fresh
