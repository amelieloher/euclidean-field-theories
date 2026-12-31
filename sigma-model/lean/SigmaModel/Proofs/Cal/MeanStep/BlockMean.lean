module

public import SigmaModel.Proofs.Cal.ScalarBump.Grid
public import SigmaModel.Proofs.Cal.ScalarLong.Average
public import SigmaModel.Proofs.Lift.Chart.Fourier

/-!
# Global averages over one reference step, for CalRatioBound, P2:L5011–5021
On the reference grids the block index and the signed prediction are covariant under block
translations. Hence the global average of the parent field, and of the prediction, is the global
average of the coarse field.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalRatioBound

open Compact Stiff Cal SigmaModel.Pred

/-- A translation covariant array with unit row sums has constant column sums, so it preserves
global averages. -/
theorem average_rows {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [AddGroup Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X → Y → ℝ) (σ : Y → X ≃ X) (h : ∀ a x y, F (σ a x) (y + a) = F x y)
    (hrow : ∀ x, ∑ y, F x y = 1) (v : Y → E) :
    (Fintype.card X : ℝ)⁻¹ • ∑ x, ∑ y, F x y • v y = (Fintype.card Y : ℝ)⁻¹ • ∑ y, v y := by
  have hc (y : Y) : ∑ x, F x y = ∑ x, F x 0 := by
    rw [← Equiv.sum_comp (σ y) (fun x => F x y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simpa only [zero_add] using h y x 0
  have htot : (Fintype.card X : ℝ) = Fintype.card Y * ∑ x, F x 0 := by
    calc (Fintype.card X : ℝ) = ∑ x, ∑ y, F x y := by
          simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ = ∑ y, ∑ x, F x y := Finset.sum_comm
      _ = _ := by
          simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : ∑ x, ∑ y, F x y • v y = (∑ x, F x 0) • ∑ y, v y := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_smul, hc]
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Fintype.card_ne_zero (α := Y))
  rw [hsum, smul_smul]
  congr 1
  have h0 : ∑ x, F x 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htot
    exact hX htot
  rw [htot, mul_inv, mul_assoc, inv_mul_cancel₀ h0, mul_one]

/-- A folded convolution is translation invariant. -/
theorem planeFold_convKer_add {S : ℕ} [NeZero S] (κ : Lattice → ℝ) (x y z : Site S S) :
    planeFold S (convKer κ) (x + z) (y + z) = planeFold S (convKer κ) x y := by
  simp only [planeFold, LiftChartBounds.fold_conv_displacement]
  exact congrArg (fun a : Site S S =>
      ∑' k : {k : Lattice // (Periods.square S S).proj k = a}, κ k.val)
    (add_sub_add_right_eq_sub y x z)

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Cal.Rules}

/-- The fine translation which moves the block index by `a`. -/
@[expose] noncomputable def blockShift (s : Schedule) (hs : s.Valid) (k : Fin s.J)
    (a : (s.grid hs true k).Y) : (s.grid hs true k).X :=
  ((((s.grid hs true k).L * a.1.val : ℕ) : ZMod (s.grid hs true k).fine),
    (((s.grid hs true k).L * a.2.val : ℕ) : ZMod (s.grid hs true k).fine))

theorem index_blockShift (hE : E.Valid r) (k : Fin s.J) (a : (s.grid hs true k).Y)
    (x : (s.grid hs true k).X) :
    (s.grid hs true k).index (x + blockShift s hs k a) = (s.grid hs true k).index x + a := by
  have : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
  have : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
  have hleg := (hE.1.2.2.2.2.2.2.2.2.1 true k).1
  have hL : 0 < (s.grid hs true k).L := lt_of_lt_of_le two_pos hs.2.1
  have hfine : (s.grid hs true k).fine = (s.grid hs true k).L * (s.grid hs true k).coarse :=
    Tilt.PathBoxes.sideAt_step s k
  exact CalScalarBump.index_add _ (CalScalarLong.remainder_true k) hL hfine a x

theorem Q_blockShift (hE : E.Valid r) (k : Fin s.J) (a y : (s.grid hs true k).Y)
    (x : (s.grid hs true k).X) :
    (s.grid hs true k).Q r.φ (y + a) (x + blockShift s hs k a) =
      (s.grid hs true k).Q r.φ y x := by
  have h := CalScalarBump.Q_shift hs r.φ (fun j => (hE.1.2.2.2.2.2.2.2.2.1 true j).1) k a y x
  have he : CalScalarBump.lift s k.castSucc k.succ a = blockShift s hs k a := by
    have h1 : k.succ.val - k.castSucc.val = 1 := by simp
    unfold CalScalarBump.lift blockShift
    rw [h1, pow_one]
    rfl
  rwa [he] at h

/-- The signed prediction array of a reference step commutes with block translations. -/
theorem P_blockShift (hE : E.Valid r) (k : Fin s.J) (a y : (s.grid hs true k).Y)
    (x : (s.grid hs true k).X) :
    (s.grid hs true k).P r.φ (D.incoming true k).K (x + blockShift s hs k a) (y + a) =
      (s.grid hs true k).P r.φ (D.incoming true k).K x y := by
  have : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
  have : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
  have := s.levelNeZero hs true k.castSucc
  let g := s.grid hs true k
  have : NeZero g.fine := s.levelNeZero hs true k.castSucc
  have : NeZero g.coarse := s.levelNeZero hs true k.succ
  let σ : g.X ≃ g.X := Equiv.addRight (blockShift s hs k a)
  let τ : g.Y ≃ g.Y := Equiv.addRight a
  have hQ (z : g.Y) (u : g.X) : g.Q r.φ (τ z) (σ u) = g.Q r.φ z u := Q_blockShift hE k a z u
  have hK : (D.incoming true k).K.submatrix σ σ = (D.incoming true k).K := by
    have h := (hE.1.2.2.2.2.2.2.2.1 k.castSucc).2.2.2.1
    ext u v
    change D.K true k.castSucc (σ u) (σ v) = D.K true k.castSucc u v
    rw [h]
    exact planeFold_convKer_add _ u v (blockShift s hs k a)
  have hA : (g.A r.φ (D.incoming true k).K).submatrix σ σ = g.A r.φ (D.incoming true k).K := by
    ext u v
    have h1 : (D.incoming true k).K (σ u) (σ v) = (D.incoming true k).K u v := by
      exact congrFun (congrFun hK u) v
    have h2 : ((g.Q r.φ).transpose * g.Q r.φ) (σ u) (σ v) =
        ((g.Q r.φ).transpose * g.Q r.φ) u v := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Equiv.sum_comp τ (fun z => g.Q r.φ z (σ u) * g.Q r.φ z (σ v))]
      simp only [hQ]
    simp only [Matrix.submatrix_apply, Grid.A, Matrix.add_apply, h1, h2]
  have hC : (g.C r.φ (D.incoming true k).K).submatrix σ σ = g.C r.φ (D.incoming true k).K := by
    unfold Grid.C
    rw [← Matrix.inv_submatrix_equiv, hA]
  change g.P r.φ (D.incoming true k).K (σ x) (τ y) = g.P r.φ (D.incoming true k).K x y
  unfold Grid.P
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp σ (fun u => g.C r.φ (D.incoming true k).K (σ x) u * g.Q r.φ (τ y) u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hQ]
  congr 1
  exact congrFun (congrFun hC x) u

/-- The global average of the parent field is that of the coarse field. -/
theorem average_index (hE : E.Valid r) (k : Fin s.J) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : (s.grid hs true k).Y → F) :
    letI := s.levelNeZero hs true k.castSucc
    letI := s.levelNeZero hs true k.succ
    haveI : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
    haveI : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
    (Fintype.card (s.grid hs true k).X : ℝ)⁻¹ • ∑ x, v ((s.grid hs true k).index x) =
      (Fintype.card (s.grid hs true k).Y : ℝ)⁻¹ • ∑ y, v y := by
  have : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
  have : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
  let g := s.grid hs true k
  have : NeZero g.fine := s.levelNeZero hs true k.castSucc
  have : NeZero g.coarse := s.levelNeZero hs true k.succ
  have h := average_rows (fun (x : g.X) (y : g.Y) => if g.index x = y then (1 : ℝ) else 0)
    (fun a => Equiv.addRight (blockShift s hs k a))
    (fun a x y => by
      have h1 : g.index (x + blockShift s hs k a) = g.index x + a := index_blockShift hE k a x
      simp only [Equiv.coe_addRight, h1, add_left_inj])
    (fun x => by rw [Finset.sum_ite_eq]; simp) v
  simpa only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using h

/-- The global average of the signed prediction is that of the coarse field. -/
theorem average_predict (hE : E.Valid r) (k : Fin s.J)
    (V : Config (s.grid hs true k).Y s.n) :
    letI := s.levelNeZero hs true k.castSucc
    letI := s.levelNeZero hs true k.succ
    haveI : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
    haveI : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
    (Fintype.card (s.grid hs true k).X : ℝ)⁻¹ •
        ∑ x, (s.grid hs true k).predict r.φ (D.incoming true k).K V x =
      (Fintype.card (s.grid hs true k).Y : ℝ)⁻¹ • ∑ y, (V y : Amb s.n) := by
  have : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
  have : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
  exact average_rows ((s.grid hs true k).P r.φ (D.incoming true k).K)
    (fun a => Equiv.addRight (blockShift s hs k a))
    (fun a x y => P_blockShift hE k a y x)
    (hE.1.2.2.2.2.2.2.2.2.1 true k).2.2.2.2.2.2.1
    (fun y => (V y : Amb s.n))

end SigmaModel.CalRatioBound
