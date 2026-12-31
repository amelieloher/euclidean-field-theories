module

public import SigmaModel.Defs.Stiff.Comparison
public import SigmaModel.Proofs.Stiff.GridStrip.BlockWeight
import SigmaModel.Proofs.Compact.GridFacts.Lift
import SigmaModel.Proofs.Pred.Prediction.Average
import SigmaModel.Proofs.Pred.Prediction.RowProduct
import SigmaModel.Proofs.Pred.Prediction.Geometry
import SigmaModel.Proofs.Pred.WeightedInverse.Uniqueness
import SigmaModel.Proofs.Pred.Distance.CutGeometry

/-!
# The Schur kernel of the reference grid and the change of interval lengths
(towards `GridStrip`)

P2:L2912–2933. The Schur kernel of an equal grid is a symmetric convolution. The column of the
difference to the cut grid splits into the prediction error and the difference of the two
averaging rows.
-/

public section

namespace SigmaModel.GridStrip

open Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Pred.Prediction ObsFold

/-- An average over a lifted block is bounded by the values met. -/
theorem average_bound {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    (W : Lattice) (f : Lattice → ℝ) {M : ℝ} (hf : ∀ x, g.liftQ φ W x ≠ 0 → |f x| ≤ M) :
    Summable (fun x => g.liftQ φ W x * f x) ∧ |∑' x, g.liftQ φ W x * f x| ≤ M := by
  obtain ⟨_, hrow, hnn⟩ := CompactLiftGrid.proof φ hφ g hg hL
  obtain ⟨hfin, hsum⟩ := hrow W
  have hle (x : Lattice) : ‖g.liftQ φ W x * f x‖ ≤ g.liftQ φ W x * M := by
    rw [norm_mul, Real.norm_of_nonneg (hnn x W), Real.norm_eq_abs]
    by_cases h : g.liftQ φ W x = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hf x h) (hnn x W)
  have hsm := hsum.summable.mul_right M
  have hs := Summable.of_norm_bounded hsm hle
  refine ⟨hs, ?_⟩
  have h := tsum_of_norm_bounded (hsum.mul_right M) hle
  rwa [one_mul, Real.norm_eq_abs] at h

/-- Translating an equal grid by a coarse vector moves the block index by that vector. -/
private theorem equal_index {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) (x v : Lattice) :
    g.liftIndex (x + g.L • v) = g.liftIndex x + v := by
  funext j
  have hstart (m : ℤ) : start g m = g.L * m ∧ wd g m = g.L := by
    have hw (b : ℤ) : wd g b = g.L := by
      unfold wd Grid.width
      rw [hr]
      simp
    have h0 : defect g 0 = 0 := by simp [defect, start, axisStart]
    have hconst (b : ℤ) : defect g (b + 1) = defect g b := by
      unfold defect
      rw [start_add_one hg, hw b]
      ring
    have h : defect g m = 0 := by
      induction m using Int.induction_on with
      | zero => exact h0
      | succ k ih => rw [hconst, ih]
      | pred k ih =>
        rw [← ih, ← hconst (-(k : ℤ) - 1)]
        congr 1
        ring
    unfold defect at h
    exact ⟨by omega, hw m⟩
  change g.liftAxis (x j + (g.L : ℤ) * v j) = g.liftAxis (x j) + v j
  have h := (liftAxis_eq_iff hg (x j) _).mp rfl
  rw [(hstart _).1, (hstart _).2] at h
  rw [liftAxis_eq_iff hg, (hstart _).1, (hstart _).2, mul_add]
  omega

private theorem equal_liftQ {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    (hL : 10 ≤ g.L) (hr : g.remainder = 0) (Y x v : Lattice) :
    g.liftQ φ (Y + v) (x + g.L • v) = g.liftQ φ Y x := by
  have h (j : Fin 2) : (x + g.L • v) j - g.L * (Y + v) j = x j - g.L * Y j := by
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    ring
  rw [liftQ_equal hφ hg hL hr, liftQ_equal hφ hg hL hr, h, h]

/-- The data of the reference grid. -/
structure Reference (φ : ℝ → ℝ) (g : Grid) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
    (a B : ℝ) : Prop where
  bump : IsBump φ
  legal : g.Legal
  large : 10 ≤ g.L
  equal : g.remainder = 0
  a_pos : 0 < a
  B_pos : 0 < B
  symm : ∀ x y, convKer κ x y = convKer κ y x
  decay : ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ x y, |convKer κ x y| ≤ M * Real.exp (-ρ * stepNorm (x - y))
  inverse : g.IsLiftInverse φ (convKer κ) C
  prediction : PlanePredictionBound g φ C a B
  bound : ∀ x y, |C x y| ≤ B * (g.L : ℝ) ^ 2 * Real.exp (-a * stepNorm (x - y) / g.L)

namespace Reference

variable {φ : ℝ → ℝ} {g : Grid} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {a B : ℝ}

private theorem plane_inverse (h : Reference φ g κ C a B) :
    IsPlaneInverse (g.liftA φ (convKer κ)) C := by
  intro x y
  have he : kerOne x y = if x = y then (1 : ℝ) else 0 := by
    unfold kerOne
    split_ifs <;> rfl
  rw [he]
  exact h.inverse x y

private theorem precision_bound (h : Reference φ g κ C a B) :
    AbsBound (g.liftA φ (convKer κ)) := by
  obtain ⟨ρ, M, hρ, hM, hb⟩ := h.decay
  have hQ := liftQ_abs g h.bump
  rw [liftA_eq]
  exact (abs_bound_exp hρ hM hb).add (hQ.transpose.mul hQ).2

private theorem inverse_bound (h : Reference φ g κ C a B) : AbsBound C := by
  have hL : (0 : ℝ) < g.L := by
    have := h.large
    exact_mod_cast (show 0 < g.L by omega)
  refine abs_bound_exp (a := a / g.L) (B := B * (g.L : ℝ) ^ 2) (div_pos h.a_pos hL)
    (by have := h.B_pos; positivity) fun x y => (h.bound x y).trans_eq ?_
  congr 2
  ring

private theorem unique (h : Reference φ g κ C a B) {C' : Lattice → Lattice → ℝ}
    (hi : IsPlaneInverse (g.liftA φ (convKer κ)) C')
    (hb : ∀ x y, |C' x y| ≤ B * (g.L : ℝ) ^ 2) : C' = C :=
  CutInverse.inverse_unique h.precision_bound h.inverse_bound h.plane_inverse hi hb

private theorem entry_bound (h : Reference φ g κ C a B) (x y : Lattice) :
    |C x y| ≤ B * (g.L : ℝ) ^ 2 := by
  refine (h.bound x y).trans (mul_le_of_le_one_right (by have := h.B_pos; positivity) ?_)
  rw [Real.exp_le_one_iff]
  have := h.a_pos
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)

private theorem inverse_shift (h : Reference φ g κ C a B) (v x y : Lattice) :
    C (x + g.L • v) (y + g.L • v) = C x y := by
  have hA (x y : Lattice) : g.liftA φ (convKer κ) (x + g.L • v) (y + g.L • v) =
      g.liftA φ (convKer κ) x y := by
    have hK : convKer κ (x + g.L • v) (y + g.L • v) = convKer κ x y := by
      unfold convKer
      congr 1
      abel
    unfold Grid.liftA
    simp only [hK, equal_index h.legal h.equal, add_left_inj,
      equal_liftQ h.bump h.legal h.large h.equal]
  have hi := CutInverse.inverse_reindex h.plane_inverse (Equiv.addRight (g.L • v)) hA
  have he := h.unique hi (fun x y => h.entry_bound _ _)
  exact congrFun (congrFun he x) y

private theorem inverse_symm (h : Reference φ g κ C a B) (x y : Lattice) : C x y = C y x := by
  have hA (x y : Lattice) : g.liftA φ (convKer κ) x y = g.liftA φ (convKer κ) y x := by
    unfold Grid.liftA
    rw [h.symm]
    by_cases hx : g.liftIndex x = g.liftIndex y
    · rw [ite_eq_left hx, ite_eq_left hx.symm, mul_comm]
    · rw [ite_eq_right hx, ite_eq_right (Ne.symm hx)]
  have hi : IsPlaneInverse (g.liftA φ (convKer κ)) (fun x y => C y x) := by
    intro x y
    have he : kerOne (X := Lattice) x y = kerOne y x := by
      unfold kerOne
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, Ne.symm hxy]
    rw [he]
    refine ⟨(h.plane_inverse y x).2.congr_fun fun z => ?_,
      (h.plane_inverse y x).1.congr_fun fun z => ?_⟩
    · dsimp only
      rw [hA z x, mul_comm]
    · dsimp only
      rw [hA z y, mul_comm]
  have he := h.unique hi (fun x y => h.entry_bound _ _)
  exact (congrFun (congrFun he x) y).symm

private theorem prediction_shift (h : Reference φ g κ C a B) (v x Z : Lattice) :
    g.liftP φ C (x + g.L • v) (Z + v) = g.liftP φ C x Z := by
  unfold Grid.liftP
  rw [← (Equiv.addRight (g.L • v)).tsum_eq]
  refine tsum_congr fun y => ?_
  rw [Equiv.coe_addRight, h.inverse_shift, equal_liftQ h.bump h.legal h.large h.equal]

theorem schur_shift (h : Reference φ g κ C a B) (v Y Z : Lattice) :
    LiftSchur g φ C (Y + v) (Z + v) = LiftSchur g φ C Y Z := by
  have h1 : kerOne (Y + v) (Z + v) = kerOne (X := Lattice) Y Z := by
    unfold kerOne
    by_cases he : Y = Z
    · simp [he]
    · simp [he]
  have h2 : kerMul (g.liftQ φ) (g.liftP φ C) (Y + v) (Z + v) =
      kerMul (g.liftQ φ) (g.liftP φ C) Y Z := by
    unfold kerMul
    rw [← (Equiv.addRight (g.L • v)).tsum_eq]
    refine tsum_congr fun x => ?_
    rw [Equiv.coe_addRight, h.prediction_shift,
      equal_liftQ h.bump h.legal h.large h.equal]
  simp only [LiftSchur, Pi.sub_apply, h1, h2]

theorem schur_symm (h : Reference φ g κ C a B) (Y Z : Lattice) :
    LiftSchur g φ C Y Z = LiftSchur g φ C Z Y := by
  have h1 : kerOne (X := Lattice) Y Z = kerOne Z Y := by
    unfold kerOne
    by_cases h : Y = Z
    · simp [h]
    · simp [h, Ne.symm h]
  have h2 : kerMul (g.liftQ φ) (g.liftP φ C) Y Z = kerMul (g.liftQ φ) (g.liftP φ C) Z Y := by
    have hfin (W : Lattice) : (Function.support (g.liftQ φ W)).Finite :=
      ((CompactLiftGrid.proof φ h.bump g h.legal h.large).2.1 W).1
    have hsum (V W : Lattice) : kerMul (g.liftQ φ) (g.liftP φ C) V W =
        ∑ x ∈ (hfin V).toFinset, ∑ y ∈ (hfin W).toFinset,
          g.liftQ φ V x * C x y * g.liftQ φ W y := by
      unfold kerMul Grid.liftP
      rw [tsum_eq_sum (s := (hfin V).toFinset)]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [tsum_eq_sum (s := (hfin W).toFinset), Finset.mul_sum]
        · exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
        · intro y hy
          simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hy
          rw [hy, mul_zero]
      · intro x hx
        simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx
        rw [hx, zero_mul]
    rw [hsum, hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [h.inverse_symm]
    ring
  simp only [LiftSchur, Pi.sub_apply, h1, h2]

theorem schur_decay (h : Reference φ g κ C a B) (Y Z : Lattice) :
    |LiftSchur g φ C Y Z| ≤ (1 + B) * Real.exp (-a * stepNorm (Y - Z)) := by
  have h1 : |kerOne (X := Lattice) Y Z| ≤ Real.exp (-a * stepNorm (Y - Z)) := by
    unfold kerOne
    split_ifs with he
    · subst he
      simp [stepNorm]
    · rw [abs_zero]
      positivity
  have h2 : |kerMul (g.liftQ φ) (g.liftP φ C) Y Z| ≤ B * Real.exp (-a * stepNorm (Y - Z)) := by
    refine (average_bound h.bump h.legal h.large Y (fun x => g.liftP φ C x Z) fun x hx => ?_).2
    have hidx : g.liftIndex x = Y := by
      by_contra hn
      exact hx (liftQ_eq_zero g φ hn)
    have hp := h.prediction x Z 0
    rw [hidx] at hp
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) g.L)
      (abs_nonneg (g.liftP φ C (x + unitStep 0) Z - g.liftP φ C x Z))
    linarith
  change |kerOne Y Z - kerMul (g.liftQ φ) (g.liftP φ C) Y Z| ≤ _
  refine (abs_sub _ _).trans ?_
  linarith

end Reference

/-- One column of the difference of the two Schur kernels: interval lengths and prediction. -/
theorem change_column {φ : ℝ → ℝ} (hφ : IsBump φ) {a B CT C₁ ac β : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) (hCT : 0 ≤ CT) (hβ : 0 ≤ β)
    (hTV : ∀ g gbar : Grid, g.Legal → gbar.Legal → 10 ≤ g.L → gbar.L = g.L →
      gbar.remainder = 0 → ∀ Y W : Lattice,
      Summable (fun x => |g.liftQ φ W x - alignedQ g gbar φ Y W x|) ∧
      (∑' x, |g.liftQ φ W x - alignedQ g gbar φ Y W x|) ≤ CT * (1 + stepNorm (W - Y)) / g.L)
    {g gbar : Grid} (hg : g.Legal) (hb : gbar.Legal) (hL : 10 ≤ g.L) (he : gbar.L = g.L)
    (hr : gbar.remainder = 0) (hβL : β / g.L ≤ a / 4)
    {C Cbar : Lattice → Lattice → ℝ} (hpred : PlanePredictionBound gbar φ Cbar a B)
    (hcomp : PredictionComparison g gbar φ C Cbar β ac C₁) (W Y : Lattice) :
    |LiftSchur g φ C W Y - LiftSchur gbar φ Cbar W Y| ≤
      (C₁ + CT * B * Real.exp (4 * a) * Real.exp β * (1 + 8 / a)) / g.L *
        Real.exp (-β * cutDistance ((Periods.square g.coarse g.coarse).proj Y) / g.L) *
        Real.exp (-min ac (a / 8) * stepNorm (W - Y)) := by
  have hLr : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have hLb : 10 ≤ gbar.L := by omega
  set l : ℝ := (stepNorm (W - Y) : ℝ) with hl
  set u : ℝ := (cutDistance ((Periods.square g.coarse g.coarse).proj Y) : ℝ) with hu
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  let s : Lattice := blockStart g Y - g.L • Y
  let p (x : Lattice) := alignedPrediction g gbar φ Cbar x Y
  have hps (x : Lattice) : p x = gbar.liftP φ Cbar (x - s) Y := by
    have : x - blockStart g Y + g.L • Y = x - s := by
      simp only [s]
      abel
    simp only [p, alignedPrediction, this]
  have hpval (x : Lattice) : |p x| ≤
      B * Real.exp (-a * stepNorm (gbar.liftIndex (x - s) - Y)) := by
    rw [hps]
    have h := hpred (x - s) Y 0
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) gbar.L)
      (abs_nonneg (gbar.liftP φ Cbar (x - s + unitStep 0) Y - gbar.liftP φ Cbar (x - s) Y))
    linarith
  have hbarsum : kerMul (gbar.liftQ φ) (gbar.liftP φ Cbar) W Y =
      ∑' x, alignedQ g gbar φ Y W x * p x := by
    unfold kerMul
    rw [← (Equiv.subRight s).tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [Equiv.subRight_apply, alignedQ, hps, s]
  -- the support of both rows lies near the block `W`
  have hfar (x : Lattice) (hx : l / 2 - 4 ≤ stepNorm (gbar.liftIndex (x - s) - Y)) :
      |p x| ≤ B * Real.exp (4 * a) * Real.exp (-(a / 2) * l) := by
    refine (hpval x).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    nlinarith [mul_le_mul_of_nonneg_left hx ha.le]
  have hsupp (x : Lattice) (hx : g.liftQ φ W x ≠ 0 ∨ alignedQ g gbar φ Y W x ≠ 0) :
      |p x| ≤ B * Real.exp (4 * a) * Real.exp (-(a / 2) * l) := by
    apply hfar
    have htri : l ≤ stepNorm (gbar.liftIndex (x - s) - W) +
        stepNorm (gbar.liftIndex (x - s) - Y) := by
      have h : stepNorm (W - Y) ≤ stepNorm (gbar.liftIndex (x - s) - W) +
          stepNorm (gbar.liftIndex (x - s) - Y) := by
        unfold stepNorm
        simp only [Pi.sub_apply]
        omega
      rw [hl]
      exact_mod_cast h
    have hnear : (stepNorm (gbar.liftIndex (x - s) - W) : ℝ) ≤ l / 2 + 4 := by
      rcases hx with hx | hx
      · have hidx : g.liftIndex x = W := by
          by_contra hn
          exact hx (liftQ_eq_zero g φ hn)
        have hn : stepNorm (x - s - g.L • W) ≤ stepNorm (W - Y) + 2 * g.L := by
          have hj (j : Fin 2) : ((x - s - g.L • W) j).natAbs ≤ ((W - Y) j).natAbs + g.L := by
            have h1 : g.liftAxis (x j) = W j := congrFun hidx j
            have h2 := (liftAxis_eq_iff hg (x j) (W j)).mp h1
            have h3 := defect_lipschitz hg (W j) (Y j)
            have h4 := wd_eq g (W j)
            have h5 : (x - s - g.L • W) j =
                (x j - start g (W j)) + (defect g (W j) - defect g (Y j)) := by
              simp only [s, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
                blockStart_apply, defect]
              ring
            simp only [Pi.sub_apply (f := W)]
            rw [h5]
            rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h3
            omega
          have h0 := hj 0
          have h1 := hj 1
          unfold stepNorm
          omega
        have hbase : gbar.liftIndex (g.L • W) = W := by
          have h0 : gbar.liftIndex 0 = 0 := by
            funext j
            simp [Grid.liftIndex, Grid.liftAxis, axisIndex]
          have h := equal_index hb hr 0 W
          rw [zero_add, h0, zero_add, he] at h
          exact h
        have h := liftIndex_distance gbar hb (x - s) (g.L • W)
        rw [hbase, he] at h
        have hn' : (stepNorm (x - s - g.L • W) : ℝ) ≤ l + 2 * g.L := by
          rw [hl]
          exact_mod_cast hn
        have h10 : (10 : ℝ) ≤ g.L := by exact_mod_cast hL
        have : (g.L : ℝ) * stepNorm (gbar.liftIndex (x - s) - W) ≤ g.L * (l / 2 + 4) := by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ g.L - 2 by linarith) hl0]
        exact le_of_mul_le_mul_left this hLr
      · have hidx : gbar.liftIndex (x - s) = W := by
          by_contra hn
          exact hx (liftQ_eq_zero gbar φ hn)
        rw [hidx, sub_self]
        simp only [stepNorm, Pi.zero_apply, Int.natAbs_zero, add_zero, Nat.cast_zero]
        positivity
    linarith
  have h1 := average_bound hφ hg hL W (fun x => g.liftP φ C x Y - p x)
    (M := C₁ / g.L * Real.exp (-β * u / g.L - ac * l)) fun x hx => by
    have hidx : g.liftIndex x = W := by
      by_contra hn
      exact hx (liftQ_eq_zero g φ hn)
    have h := hcomp x Y
    rw [hidx] at h
    have e : -β * u / g.L - ac * l = -β * u / g.L - ac * stepNorm (W - Y) := by rw [hl]
    rw [e]
    exact h
  have h2 := average_bound hφ hb hLb W (fun x => gbar.liftP φ Cbar x Y)
    (M := B) fun x _ => by
    have h := hpred x Y 0
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) gbar.L)
      (abs_nonneg (gbar.liftP φ Cbar (x + unitStep 0) Y - gbar.liftP φ Cbar x Y))
    refine le_trans (by linarith) (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  have hs2 : Summable (fun x => alignedQ g gbar φ Y W x * p x) := by
    refine ((Equiv.subRight s).summable_iff.mpr h2.1).congr fun x => ?_
    simp only [Function.comp_apply, Equiv.subRight_apply, alignedQ, hps, s]
  have htv := hTV g gbar hg hb hL he hr Y W
  have hs3 : Summable (fun x => (g.liftQ φ W x - alignedQ g gbar φ Y W x) * p x) := by
    have hs1 : Summable (fun x => g.liftQ φ W x * p x) := by
      have hsP : Summable (fun x => g.liftQ φ W x * g.liftP φ C x Y) := by
        refine summable_of_ne_finset_zero
          (s := ((CompactLiftGrid.proof φ hφ g hg hL).2.1 W).1.toFinset) fun x hx => ?_
        simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx
        rw [hx, zero_mul]
      exact (hsP.sub h1.1).congr fun x => by ring
    exact (hs1.sub hs2).congr fun x => by ring
  have hdiff : LiftSchur g φ C W Y - LiftSchur gbar φ Cbar W Y =
      -(∑' x, g.liftQ φ W x * (g.liftP φ C x Y - p x)) -
        ∑' x, (g.liftQ φ W x - alignedQ g gbar φ Y W x) * p x := by
    have hsum : ∑' x, g.liftQ φ W x * g.liftP φ C x Y =
        (∑' x, g.liftQ φ W x * (g.liftP φ C x Y - p x)) +
          (∑' x, (g.liftQ φ W x - alignedQ g gbar φ Y W x) * p x) +
          ∑' x, alignedQ g gbar φ Y W x * p x := by
      rw [← h1.1.tsum_add hs3, ← (h1.1.add hs3).tsum_add hs2]
      exact tsum_congr fun x => by ring
    change (kerOne W Y - ∑' x, g.liftQ φ W x * g.liftP φ C x Y) -
      (kerOne W Y - kerMul (gbar.liftQ φ) (gbar.liftP φ Cbar) W Y) = _
    rw [hbarsum, hsum]
    ring
  -- the difference of the two rows
  have h3 : |∑' x, (g.liftQ φ W x - alignedQ g gbar φ Y W x) * p x| ≤
      CT * B * Real.exp (4 * a) * Real.exp β * (1 + 8 / a) / g.L *
        Real.exp (-β * u / g.L) * Real.exp (-(a / 8) * l) := by
    by_cases hnear : stepNorm (W - Y) + g.L <
        cutDistance ((Periods.square g.coarse g.coarse).proj Y)
    · have hz (x : Lattice) : (g.liftQ φ W x - alignedQ g gbar φ Y W x) * p x = 0 := by
        rw [liftQ_aligned_eq hφ hg hb hL he hr hnear, sub_self, zero_mul]
      rw [tsum_congr hz, tsum_zero, abs_zero]
      positivity
    have hul : u ≤ l + g.L := by
      rw [hu, hl]
      exact_mod_cast (not_lt.mp hnear)
    set M := B * Real.exp (4 * a) * Real.exp (-(a / 2) * l) with hM
    have hM0 : 0 ≤ M := by positivity
    have hle (x : Lattice) : ‖(g.liftQ φ W x - alignedQ g gbar φ Y W x) * p x‖ ≤
        |g.liftQ φ W x - alignedQ g gbar φ Y W x| * M := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h : g.liftQ φ W x - alignedQ g gbar φ Y W x = 0
      · simp [h]
      refine mul_le_mul_of_nonneg_left (hsupp x ?_) (abs_nonneg _)
      by_contra hn
      push Not at hn
      exact h (by rw [hn.1, hn.2, sub_self])
    have h := tsum_of_norm_bounded (htv.1.hasSum.mul_right M) hle
    rw [Real.norm_eq_abs] at h
    refine (h.trans (mul_le_mul_of_nonneg_right htv.2 hM0)).trans ?_
    rw [← hl]
    have hexp : Real.exp (-(a / 4) * l) ≤ Real.exp β * Real.exp (-β * u / g.L) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : β * u / g.L ≤ β / g.L * l + β := by
        have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hul hβ) hLr.le
        refine h.trans_eq ?_
        field_simp
      have h2 := mul_le_mul_of_nonneg_right hβL hl0
      have e : -β * u / g.L = -(β * u / g.L) := by ring
      linarith
    have hpoly : (1 + l) * Real.exp (-(a / 8) * l) ≤ 1 + 8 / a := by
      have h1 := Real.add_one_le_exp (a / 8 * l)
      have h2 : l ≤ 8 / a * Real.exp (a / 8 * l) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith
      have h3 : Real.exp (-(a / 8) * l) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      have h4 : l * Real.exp (-(a / 8) * l) ≤ 8 / a := by
        refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq ?_
        rw [mul_assoc, ← Real.exp_add, show a / 8 * l + -(a / 8) * l = 0 by ring,
          Real.exp_zero, mul_one]
      linarith [show (1 + l) * Real.exp (-(a / 8) * l) =
        Real.exp (-(a / 8) * l) + l * Real.exp (-(a / 8) * l) by ring]
    have hsplit : Real.exp (-(a / 2) * l) =
        Real.exp (-(a / 4) * l) * (Real.exp (-(a / 8) * l) * Real.exp (-(a / 8) * l)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hprod := mul_le_mul hexp (mul_le_mul_of_nonneg_right hpoly
      (Real.exp_nonneg (-(a / 8) * l))) (by positivity) (by positivity)
    have h := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ CT * B * Real.exp (4 * a) / g.L by positivity)
    rw [hM, hsplit]
    linear_combination h
  rw [hdiff]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  have h1' : |∑' x, g.liftQ φ W x * (g.liftP φ C x Y - p x)| ≤
      C₁ / g.L * Real.exp (-β * u / g.L) * Real.exp (-min ac (a / 8) * l) := by
    refine h1.2.trans ?_
    rw [mul_assoc (C₁ / g.L), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left ac (a / 8)) hl0]
  have h3' : |∑' x, (g.liftQ φ W x - alignedQ g gbar φ Y W x) * p x| ≤
      CT * B * Real.exp (4 * a) * Real.exp β * (1 + 8 / a) / g.L *
        Real.exp (-β * u / g.L) * Real.exp (-min ac (a / 8) * l) := by
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right ac (a / 8)) hl0]
  refine (add_le_add h1' h3').trans_eq ?_
  ring

end SigmaModel.GridStrip
