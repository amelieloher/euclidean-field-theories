module

public import SigmaModel.Proofs.Lift.Range.ChartRead
public import SigmaModel.Proofs.Lift.Range.ChartMatrix
public import SigmaModel.Proofs.Lift.Range.LocalPotential

/-! Local chart score and centered source for LiftUncutRange, L3950 and L4005–L4012. -/

public section

open scoped Matrix
namespace SigmaModel.LiftRange

open Bg

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {n : ℕ}

structure ChartLocal (D : LiftChart X Y n) (ν : Y → ℝ) (R : ℝ) : Prop where
  matrix : ChartStencil D ν R
  action : JointLocal D ν R


omit [Fintype X] in
private theorem shift_site_eq (z : X × Fin n → ℝ) (i : X × Fin n) (t : ℝ)
    (x : X) (hx : x ≠ i.1) (j : Fin n) :
    (z + t • Pi.single i 1 : X × Fin n → ℝ) (x, j) = z (x, j) := by
  have hne : (x, j) ≠ i := fun e => hx (congrArg Prod.fst e)
  simp [Pi.single_eq_of_ne hne]

/-- The data seen by the score at one coordinate, and the two base points. -/
structure ScoreContext (D : LiftChart X Y n) (ν : Y → ℝ) (R : ℝ)
    (i : X × Fin n) (V V' : Config Y n) (z z' : X × Fin n → ℝ) : Prop where
  localData : ChartLocal D ν R
  param : ∀ Y, ν Y ≤ coordRadius D ν i + R → V Y = V' Y
  coords : Set.EqOn z z' {j | coordRadius D ν j ≤ coordRadius D ν i + R}

namespace ScoreContext

variable {D : LiftChart X Y n} {ν : Y → ℝ} {R : ℝ}
variable {i : X × Fin n} {V V' : Config Y n} {z z' : X × Fin n → ℝ}
variable (h : ScoreContext D ν R i V V' z z')

local notation "ρ" => coordRadius D ν

omit [Fintype X] [Fintype Y] in
include h in
private theorem near_self : ρ i ≤ ρ i + R := by linarith [h.localData.matrix.nonneg]

omit [Fintype X] [Fintype Y] in
include h in
private theorem shift_congr (t : ℝ) (x : X) (hx : ν (D.parent x) ≤ ρ i + R)
    (j : Fin n) : (z + t • Pi.single i 1 : X × Fin n → ℝ) (x, j) =
      (z' + t • Pi.single i 1 : X × Fin n → ℝ) (x, j) := by
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [h.coords (show ρ (x, j) ≤ ρ i + R from hx)]

omit [Fintype X] [Fintype Y] in
include h in
private theorem clip_congr (t : ℝ) (x : X) (hx : ν (D.parent x) ≤ ρ i + R) :
    D.clip V (z + t • Pi.single i 1) x = D.clip V' (z' + t • Pi.single i 1) x :=
  clip_eq D x (h.param _ hx) (h.shift_congr t x hx)

omit [Fintype X] [Fintype Y] in
include h in
private theorem read_congr (t : ℝ) (x : X) (hx : ν (D.parent x) ≤ ρ i + R) :
    D.read V (z + t • Pi.single i 1) x = D.read V' (z' + t • Pi.single i 1) x :=
  read_eq D x (h.param _ hx) (h.shift_congr t x hx)

omit [Fintype X] [Fintype Y] in
include h in
private theorem clip_congr_base (x : X) (hx : ν (D.parent x) ≤ ρ i + R) :
    D.clip V z x = D.clip V' z' x := by
  simpa only [zero_smul, add_zero] using h.clip_congr 0 x hx

omit [Fintype X] [Fintype Y] in
include h in
private theorem read_congr_base (x : X) (hx : ν (D.parent x) ≤ ρ i + R) :
    D.read V z x = D.read V' z' x := by
  simpa only [zero_smul, add_zero] using h.read_congr 0 x hx

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
private theorem read_shift (V : Config Y n) (z : X × Fin n → ℝ) (i : X × Fin n) (t : ℝ) :
    D.read V (z + t • Pi.single i 1) =
      Function.update (D.read V z) i.1 (D.read V (z + t • Pi.single i 1) i.1) := by
  funext x
  by_cases hx : x = i.1
  · simp [hx]
  · rw [Function.update_of_ne hx]
    exact read_eq D x rfl (shift_site_eq z i t x hx)

omit [Fintype X] [Fintype Y] in
include h in
private theorem joint_change (t : ℝ) :
    jointAction D (D.read V (z + t • Pi.single i 1)) V - jointAction D (D.read V z) V =
      jointAction D (D.read V' (z' + t • Pi.single i 1)) V' -
        jointAction D (D.read V' z') V' := by
  rw [read_shift V z i t, read_shift V' z' i t,
    h.read_congr t i.1 h.near_self]
  apply h.localData.action.input
  · intro x hx
    apply h.read_congr_base
    change |ρ i - ν (D.parent x)| ≤ R at hx
    linarith [(abs_le.mp hx).1]
  · intro Y hY
    apply h.param
    change |ρ i - ν Y| ≤ R at hY
    linarith [(abs_le.mp hY).1]

private noncomputable def area (D : LiftChart X Y n) (V : Config Y n) (z : X × Fin n → ℝ) :=
  ∑ x, Real.log (1 - spinNoise D.strength ^ 2 * ‖D.clip V z x‖ ^ 2) / 2

omit [Fintype Y] in
include h in
private theorem area_change (t : ℝ) :
    area D V (z + t • Pi.single i 1) - area D V z =
      area D V' (z' + t • Pi.single i 1) - area D V' z' := by
  unfold area
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = i.1
  · rw [hx, h.clip_congr t i.1 h.near_self, h.clip_congr_base i.1 h.near_self]
  · rw [clip_eq D x rfl (shift_site_eq z i t x hx),
      clip_eq D x rfl (shift_site_eq z' i t x hx), sub_self, sub_self]

private noncomputable def clipped (D : LiftChart X Y n) (V : Config Y n)
    (z : X × Fin n → ℝ) (j : X × Fin n) : ℝ := D.clip V z j.1 j.2

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
private theorem clipped_shift_outside (V : Config Y n) (z : X × Fin n → ℝ)
    (i j : X × Fin n) (t : ℝ) (hj : j.1 ≠ i.1) :
    clipped D V (z + t • Pi.single i 1) j = clipped D V z j := by
  unfold clipped
  rw [clip_eq D j.1 rfl (shift_site_eq z i t j.1 hj)]

omit [Fintype X] [Fintype Y] in
include h in
private theorem clipped_congr (t : ℝ) (j : X × Fin n) (hj : ρ j ≤ ρ i + R) :
    clipped D V (z + t • Pi.single i 1) j = clipped D V' (z' + t • Pi.single i 1) j := by
  unfold clipped
  rw [h.clip_congr t j.1 hj]

omit [Fintype X] [Fintype Y] in
include h in
private theorem clipped_congr_base (j : X × Fin n) (hj : ρ j ≤ ρ i + R) :
    clipped D V z j = clipped D V' z' j := by
  simpa only [zero_smul, add_zero] using h.clipped_congr 0 j hj

include h in
private theorem quadratic_term_change (t : ℝ) (j k : X × Fin n) :
    clipped D V (z + t • Pi.single i 1) j * D.precision V j k *
          clipped D V (z + t • Pi.single i 1) k -
        clipped D V z j * D.precision V j k * clipped D V z k =
      clipped D V' (z' + t • Pi.single i 1) j * D.precision V' j k *
          clipped D V' (z' + t • Pi.single i 1) k -
        clipped D V' z' j * D.precision V' j k * clipped D V' z' k := by
  by_cases hjk : R < |ρ j - ρ k|
  · rw [h.localData.matrix.precision_range V j k hjk,
      h.localData.matrix.precision_range V' j k hjk]
    ring
  by_cases hsite : j.1 = i.1 ∨ k.1 = i.1
  · have hj : ρ j ≤ ρ i + R := by
      rcases hsite with he | he
      · simp only [coordRadius, he]
        linarith [h.localData.matrix.nonneg]
      · have hh : ρ k = ρ i := by simp [coordRadius, he]
        linarith [(abs_le.mp (le_of_not_gt hjk)).2]
    have hk : ρ k ≤ ρ i + R := by
      rcases hsite with he | he
      · have hh : ρ j = ρ i := by simp [coordRadius, he]
        linarith [(abs_le.mp (le_of_not_gt hjk)).1]
      · simp only [coordRadius, he]
        linarith [h.localData.matrix.nonneg]
    rw [h.clipped_congr t j hj, h.clipped_congr t k hk, h.clipped_congr_base j hj,
      h.clipped_congr_base k hk, ChartStencil.precision_eq (h.param _ hj) (h.param _ hk)]
  · have hj := fun he => hsite (Or.inl he)
    have hk := fun he => hsite (Or.inr he)
    rw [clipped_shift_outside V z i j t hj, clipped_shift_outside V z i k t hk,
      clipped_shift_outside V' z' i j t hj, clipped_shift_outside V' z' i k t hk,
      sub_self, sub_self]

omit [Fintype Y] in
include h in
private theorem drift_term_change (t : ℝ) (j : X × Fin n) :
    clipped D V (z + t • Pi.single i 1) j * (-D.drift V j) -
        clipped D V z j * (-D.drift V j) =
      clipped D V' (z' + t • Pi.single i 1) j * (-D.drift V' j) -
        clipped D V' z' j * (-D.drift V' j) := by
  by_cases hj : j.1 = i.1
  · have he : ρ j = ρ i := by simp [coordRadius, hj]
    have hh : ρ j ≤ ρ i + R := he.trans_le h.near_self
    rw [h.clipped_congr t j hh, h.clipped_congr_base j hh,
      h.localData.matrix.drift_eq j (by rw [he]; exact h.param)]
  · rw [clipped_shift_outside V z i j t hj, clipped_shift_outside V' z' i j t hj,
      sub_self, sub_self]

private noncomputable def quad (D : LiftChart X Y n) (V : Config Y n)
    (z : X × Fin n → ℝ) : ℝ :=
  spinChartQuadratic (D.precision V) (-D.drift V) (clipped D V z)

include h in
private theorem quad_change (t : ℝ) :
    quad D V (z + t • Pi.single i 1) - quad D V z =
      quad D V' (z' + t • Pi.single i 1) - quad D V' z' := by
  unfold quad spinChartQuadratic
  simp only [Pi.neg_apply]
  have hquad :
      (∑ j, ∑ k, clipped D V (z + t • Pi.single i 1) j * D.precision V j k *
        clipped D V (z + t • Pi.single i 1) k) -
      (∑ j, ∑ k, clipped D V z j * D.precision V j k * clipped D V z k) =
      (∑ j, ∑ k, clipped D V' (z' + t • Pi.single i 1) j * D.precision V' j k *
        clipped D V' (z' + t • Pi.single i 1) k) -
      (∑ j, ∑ k, clipped D V' z' j * D.precision V' j k * clipped D V' z' k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => h.quadratic_term_change t j k
  have hlinear :
      (∑ j, clipped D V (z + t • Pi.single i 1) j * (-D.drift V j)) -
        (∑ j, clipped D V z j * (-D.drift V j)) =
      (∑ j, clipped D V' (z' + t • Pi.single i 1) j * (-D.drift V' j)) -
        (∑ j, clipped D V' z' j * (-D.drift V' j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => h.drift_term_change t j
  linarith

include h in
private theorem perturbation_change (t : ℝ) :
    D.perturbation V (z + t • Pi.single i 1) - D.perturbation V z =
      D.perturbation V' (z' + t • Pi.single i 1) - D.perturbation V' z' := by
  change jointAction D (D.read V (z + t • Pi.single i 1)) V +
    area D V (z + t • Pi.single i 1) - quad D V (z + t • Pi.single i 1) -
      (jointAction D (D.read V z) V + area D V z - quad D V z) =
    jointAction D (D.read V' (z' + t • Pi.single i 1)) V' +
      area D V' (z' + t • Pi.single i 1) - quad D V' (z' + t • Pi.single i 1) -
      (jointAction D (D.read V' z') V' + area D V' z' - quad D V' z')
  linarith [h.joint_change t, h.area_change t, h.quad_change t]

include h in
/-- The clipped perturbation score sees one local action stencil. -/
theorem score_eq (hf : Differentiable ℝ (D.perturbation V))
    (hg : Differentiable ℝ (D.perturbation V')) :
    coordDeriv i (D.perturbation V) z = coordDeriv i (D.perturbation V') z' := by
  have hd (F : (X × Fin n → ℝ) → ℝ) (hF : Differentiable ℝ F) (v : X × Fin n → ℝ) :
      HasDerivAt (fun t : ℝ => F (v + t • Pi.single i 1) - F v) (coordDeriv i F v) 0 := by
    have hline : HasDerivAt (fun t : ℝ => v + t • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa only [id_eq, zero_add, one_smul, Pi.add_def] using
        (hasDerivAt_const (x := (0 : ℝ)) v).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)))
    have ha : HasFDerivAt F (fderiv ℝ F v) (v + (0 : ℝ) • Pi.single i 1) := by
      simpa only [zero_smul, add_zero] using (hF v).hasFDerivAt
    exact (ha.comp_hasDerivAt 0 hline).sub_const _
  have he := funext h.perturbation_change
  exact (he ▸ hd _ hf z).unique (hd _ hg z')

end ScoreContext
end SigmaModel.LiftRange



