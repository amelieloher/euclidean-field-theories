module

public import SigmaModel.Statements.Grad.WeightParts
import SigmaModel.Proofs.Pred.Distance.PeriodFibres
import SigmaModel.Proofs.Pred.ShortestLift.Bounds

/-!
# Finite precision and shifted predictions for `GradStripSigma` (P2:L3283–3290)

On the finite quotient one can use commutators of the precision with translations.
The precision difference remains controlled after folding, including fibres on
which the individual precisions are outside the domain of absolute summation.
-/

public section

namespace SigmaModel.GradStripSigma

open Compact SigmaModel.Pred SigmaModel.Pred.Distance

open scoped Matrix

/-- A summable perturbation controls the difference of the two totalized sums. -/
theorem abs_tsum_sub_le_of_summable_sub {X : Type*} (f g : X → ℝ)
    (h : Summable (fun x => |f x - g x|)) :
    |(∑' x, f x) - ∑' x, g x| ≤ ∑' x, |f x - g x| := by
  by_cases hg : Summable g
  · have hf := h.of_abs.add hg
    simp only [sub_add_cancel] at hf
    rw [← hf.tsum_sub hg]
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun x => f x - g x)
        (by simpa only [Real.norm_eq_abs] using h)
  · have hf : ¬ Summable f := by
      intro hf
      have h' := hf.sub h.of_abs
      exact hg (h'.congr fun x => by simp)
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hg, sub_zero, abs_zero]
    exact tsum_nonneg fun _ => abs_nonneg _

/-- The strip perturbation keeps its row weight on the actual period. -/
theorem finite_precision_strip {g : Grid} {K Kb : Lattice → Lattice → ℝ}
    (hK : PlanePeriodic g K) (hKb : ∀ x y v, Kb (x+v) (y+v) = Kb x y)
    {t : ℝ} (ht : 0 < t) (w : Lattice → ℝ)
    (h : ∀ x y, |K x y - Kb x y| ≤ w x * Real.exp (-t * stepNorm (x-y)))
    (x : Lattice) (y : g.X) :
    let X := (Periods.square g.fine g.fine).proj x
    |planeFold g.fine K X y - planeFold g.fine Kb X y| ≤
      w x * ∑' z : Lattice, Real.exp (-t * stepNorm z) := by
  dsimp only
  let T := Periods.square g.fine g.fine
  rw [planeFold_at K hK, planeFold_at Kb (fun u v z => hKb u v (g.fine • z))]
  let E (z : Lattice) := w x * Real.exp (-t * stepNorm (x-z))
  obtain ⟨hs, ht'⟩ := exp_steps_translate ht x
  have he : Summable E := hs.mul_left _
  have hdom : Summable (fun z => |K x z - Kb x z|) :=
    he.of_nonneg_of_le (fun _ => abs_nonneg _) (h x)
  let S := {z : Lattice // T.proj z = y}
  have hb := abs_tsum_sub_le_of_summable_sub (fun z : S => K x z) (fun z : S => Kb x z)
    (hdom.subtype _)
  refine hb.trans ?_
  calc
    _ ≤ ∑' z : Lattice, |K x z - Kb x z| :=
      Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => abs_nonneg _)
        (fun _ => le_rfl) (hdom.subtype _) hdom
    _ ≤ ∑' z : Lattice, E z := hdom.tsum_le_tsum (h x) he
    _ = _ := by dsimp only [E]; rw [tsum_mul_left, ht']

/-- Folding a translation-invariant plane kernel preserves all fine translations. -/
theorem finite_reference_covariant {R : ℕ} [NeZero R] (K : Lattice → Lattice → ℝ)
    (hK : ∀ x y v, K (x+v) (y+v) = K x y) (x y v : Site R R) :
    planeFold R K (x+v) (y+v) = planeFold R K x y := by
  let T := Periods.square R R
  have hx : x+v = T.proj (T.lift x + T.lift v) := by simp [T, map_add, Periods.proj_lift]
  have hy : y+v = T.proj (T.lift y + T.lift v) := by simp [T, map_add, Periods.proj_lift]
  have hx' : x = T.proj (T.lift x) := (T.proj_lift x).symm
  have hy' : y = T.proj (T.lift y) := (T.proj_lift y).symm
  conv_rhs => rw [hx', hy']
  rw [hx,hy]
  rw [planeFold_images K (fun u w z => hK u w (R • z)),
    planeFold_images K (fun u w z => hK u w (R • z))]
  refine tsum_congr fun z => ?_
  rw [add_right_comm (T.lift y) (T.lift v) (R • z), hK]

/-- The translated residual source can be tested against the covariance using only
the prediction and a precision commutator. -/
theorem shifted_prediction_identity {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (K C S : Matrix X X ℝ) (Q : Matrix Y X ℝ) (P : Matrix X Y ℝ)
    (hC : C * (K + Qᵀ * Q) = 1) (hP : (K + Qᵀ * Q) * P = Qᵀ)
    (hCP : C * Qᵀ = P) :
    C * S * Qᵀ * (1 - Q * P) =
      (1 - P * Q) * S * P - C * (K * S - S * K) * P := by
  have hleft : C * K = 1 - P * Q := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hCP] at hC
    exact eq_sub_of_add_eq hC
  have hright : K * P = Qᵀ * (1 - Q * P) := by
    rw [Matrix.add_mul, Matrix.mul_assoc] at hP
    rw [Matrix.mul_sub, Matrix.mul_one]
    exact eq_sub_of_add_eq hP
  calc
    C * S * Qᵀ * (1 - Q * P) = C * S * (K * P) := by
      rw [Matrix.mul_assoc (C*S), ← hright]
    _ = (C * K) * S * P - C * (K * S - S * K) * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc C K S, sub_sub_cancel,
        ← Matrix.mul_assoc C S K, Matrix.mul_assoc (C*S) K P]
    _ = _ := by rw [hleft]

end SigmaModel.GradStripSigma
