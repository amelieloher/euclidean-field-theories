module

public import SigmaModel.Proofs.Pin.VerticalBounds.Transport
public import SigmaModel.Proofs.Lift.SourceExpansion.Prediction
public import SigmaModel.Proofs.Lift.Edge.Radial
public import SigmaModel.Proofs.Lift.Equivariance.Algebra

/-! Period-independent row sums of the transport majorants at L4631–L4641. -/

@[expose] public section

namespace SigmaModel.PinVerticalProof

open Tools LiftEdge

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable {K a : ℝ} (M : TransportGeometry D X i K a)

def rowWeight (x : X.Grp i) (Y : X.Grp (i + 1)) :=
  |P M x Y| * pathWeight M x Y ^ 2

def edgeWeight (x : X.Grp i) (e : EdgeOf (X.Grp (i + 1))) :=
  Real.exp (-(a * L) * M.patch.U.dist (parent M.patch x) e.1)

omit [NeZero L] in
theorem rowWeight_nonneg (x : X.Grp i) (Y : X.Grp (i + 1)) :
    0 ≤ rowWeight M x Y := by unfold rowWeight; positivity

omit [NeZero L] in
theorem rowWeight_ge_abs (x : X.Grp i) (Y : X.Grp (i + 1)) :
    |P M x Y| ≤ rowWeight M x Y := by
  unfold rowWeight
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (pathWeight_one M x Y))

omit [NeZero L] in
theorem rowWeight_ge_linear (x : X.Grp i) (Y : X.Grp (i + 1)) :
    |P M x Y| * pathWeight M x Y ≤ rowWeight M x Y := by
  unfold rowWeight
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact le_self_pow₀ (pathWeight_one M x Y) (by decide)

omit [NeZero L] in
theorem pred_row_one {Ag : ℕ → ℝ} {κ : Lattice → ℝ}
    (hg : D.grid.IsRegular Ag) (hC : D.grid.IsCovariance κ D.covariance) (x : X.Grp i) :
    ∑ Y, P M x Y = 1 :=
  LiftOneProof.folded_pred_row hg hC M.patch.T M.patch.U M.patch.s x

/-- A row with exponential decay has room for the quadratic distance and
the two chord exponents of L4631. -/
theorem rowWeight_budget {b B : ℝ} (hb : 0 < b) (ha : a = b / 8)
    (hP : KernelLe (X.liftParentDist D.grid i) b (P M) B B) (x : X.Grp i) :
    ∑ Y, rowWeight M x Y ≤
      (4 * ((2 : ℕ).factorial : ℝ) / (b/2)^2 * Real.exp (b/2) *
        Real.exp (8 * a * L)) * B := by
  let Q := (4 * ((2 : ℕ).factorial : ℝ) / (b/2)^2 * Real.exp (b/2) *
    Real.exp (8 * a * L))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hle (Y : X.Grp (i + 1)) : pathWeight M x Y ^ 2 ≤
      Q * Real.exp (b * X.liftParentDist D.grid i x Y) := by
    let d := X.liftParentDist D.grid i x Y
    let r' := r M x Y
    have hd : 0 ≤ d := Tools.parentDist_nonneg X D.grid i x Y
    have hr : 0 ≤ r' := Tools.dist_nonneg _ _ _
    have hl := LiftChordProof.parentDist_lower X M.patch.lawful i M.patch.period.1 x Y
    rw [M.patch.side_eq] at hl
    change r' * L ≤ d + L at hl
    have hL := M.patch.side
    have hrd : r' ≤ d + 1 := by
      by_contra! hh
      have hp : 0 ≤ r' - 1 := by linarith
      nlinarith only [hh, hl, mul_le_mul_of_nonneg_right hL hp]
    have hpoly : (1 + r') ^ 2 ≤
        4 * (((2 : ℕ).factorial : ℝ) / (b/2)^2 * Real.exp (b/2) * Real.exp (b/2*d)) := by
      calc
        _ ≤ (2 * (1 + d)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = 4 * (1 + d) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_exp (half_pos hb) 2 d hd) (by norm_num)
    have hexp : Real.exp (a * L * (3 + r')) ^ 2 ≤
        Real.exp (8 * a * L) * Real.exp (b/4*d) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      have hh := mul_le_mul_of_nonneg_left hl M.rate.le
      have he : 2 * a * d = b / 4 * d := by rw [ha]; ring
      linarith only [show 2 * a * L * (3 + r') ≤ 8 * a * L + 2 * a * d by nlinarith only [hh], he]
    unfold pathWeight
    rw [mul_pow]
    change (1 + r') ^ 2 * Real.exp (a * L * (3 + r')) ^ 2 ≤ _
    calc
      _ ≤ (4 * (((2 : ℕ).factorial : ℝ) / (b/2)^2 * Real.exp (b/2) * Real.exp (b/2*d))) *
          (Real.exp (8 * a * L) * Real.exp (b/4*d)) :=
        mul_le_mul hpoly hexp (by positivity) (by positivity)
      _ = Q * Real.exp (b/2*d + b/4*d) := by
        rw [Real.exp_add]
        dsimp [Q]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hb.le hd])) hQ
  calc
    _ ≤ ∑ Y, Q * (Real.exp (b * X.liftParentDist D.grid i x Y) * ‖P M x Y‖) := by
      apply Finset.sum_le_sum
      intro Y _
      unfold rowWeight
      rw [Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hle Y) (abs_nonneg (P M x Y))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa only [tsum_fintype] using (hP.1 x).2) hQ

omit [NeZero L] in
theorem edgeWeight_budget {B : ℝ}
    (hB : ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (x : G),
      ∑ y, Real.exp (-(a * L) * T.dist x y) ≤ B)
    (x : X.Grp i) : ∑ e, edgeWeight M x e ≤ 2 * B := by
  unfold edgeWeight
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hB M.patch.U (parent M.patch x)) (by norm_num)

end
end SigmaModel.PinVerticalProof
