module

public import YMFlow.M3.Proofs.Reduction.VId

/-!
# l.reduction, helper: (V) over `T3`

The traces of (e.var) split into the sums of `Σ` and `𝒴` (`fv1_split`, `fv2_split`); with the matchings E1-E10,
`dL + dPsi = FV` (`vid`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

namespace VI

variable {v : Lib.Ward.VD (FLab N) (GLab N)} {g dg : FLab N → FLab N → Lib.Ward.T3} {n dn : GLab N → FLab N → Lib.Ward.T3} {X : Lie N}
  (h : Hyp v g dg n dn X)
include h

theorem fv1_split : ∑' p : Lib.Misc.Ix N × FLab N, Sig v g n (cellF p.1) p.2 * dg p.2 (cellF p.1) =
    L1 v dg + (1 / 2 : ℝ) • ∑' x : (Lib.Misc.Ix N × FLab N) × (FLab N × FLab N),
      v.V4 (cellF x.1.1) x.1.2 x.2.1 x.2.2 * g x.2.1 x.2.2 * dg x.1.2 (cellF x.1.1) -
    (1 / 2 : ℝ) • ∑' x : (Lib.Misc.Ix N × FLab N) × (Fin 4 → FLab N), g (x.2 0) (x.2 1) *
      v.S (cellF x.1.1) (x.2 1) (x.2 2) * g (x.2 2) (x.2 3) * v.S x.1.2 (x.2 3) (x.2 0) * dg x.1.2 (cellF x.1.1) -
    ∑' x : (Lib.Misc.Ix N × FLab N) × (GLab N × FLab N),
      n x.2.1 x.2.2 * v.D2 (cellF x.1.1) x.1.2 x.2.2 x.2.1 * dg x.1.2 (cellF x.1.1) +
    ∑' x : (Lib.Misc.Ix N × FLab N) × (GLab N × FLab N × GLab N × FLab N), n x.2.1 x.2.2.1 *
      v.D1 (cellF x.1.1) x.2.2.1 x.2.2.2.1 * n x.2.2.2.1 x.2.2.2.2 * v.D1 x.1.2 x.2.2.2.2 x.2.1 *
      dg x.1.2 (cellF x.1.1) := by
  have e : ∀ p : Lib.Misc.Ix N × FLab N, Sig v g n (cellF p.1) p.2 * dg p.2 (cellF p.1) =
      v.W2 (cellF p.1) p.2 * dg p.2 (cellF p.1) +
      (1 / 2 : ℝ) • ∑' q : FLab N × FLab N, v.V4 (cellF p.1) p.2 q.1 q.2 * g q.1 q.2 * dg p.2 (cellF p.1) -
      (1 / 2 : ℝ) • ∑' q : Fin 4 → FLab N, g (q 0) (q 1) * v.S (cellF p.1) (q 1) (q 2) * g (q 2) (q 3) *
        v.S p.2 (q 3) (q 0) * dg p.2 (cellF p.1) -
      ∑' q : GLab N × FLab N, n q.1 q.2 * v.D2 (cellF p.1) p.2 q.2 q.1 * dg p.2 (cellF p.1) +
      ∑' q : GLab N × FLab N × GLab N × FLab N, n q.1 q.2.1 * v.D1 (cellF p.1) q.2.1 q.2.2.1 * n q.2.2.1 q.2.2.2 *
        v.D1 p.2 q.2.2.2 q.1 * dg p.2 (cellF p.1) := fun p => by
    unfold Sig
    simp only [add_mul, sub_mul, smul_mul_assoc]
    rw [(h.i1 _ _).summable.tsum_mul_right, (h.i2 _ _).summable.tsum_mul_right, (h.i3 _ _).summable.tsum_mul_right,
      (h.i4 _ _).summable.tsum_mul_right]
  have s0 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N => v.W2 (cellF p.1) p.2 * dg p.2 (cellF p.1) := Sm.of_slices h.hW
  have s1 := (sm_Q1 h).iter
  have s2 := (sm_Q2 h).iter
  have s3 := (sm_Q3 h).iter
  have s4 := (sm_Q4 h).iter
  rw [tsum_congr e, Summable.tsum_add (((s0.add (s1.smul _)).sub (s2.smul _)).sub s3).summable s4.summable,
    Summable.tsum_sub ((s0.add (s1.smul _)).sub (s2.smul _)).summable s3.summable,
    Summable.tsum_sub (s0.add (s1.smul _)).summable (s2.smul _).summable,
    Summable.tsum_add s0.summable (s1.smul _).summable, Summable.tsum_const_smul _ s1.summable,
    Summable.tsum_const_smul _ s2.summable, (sm_Q1 h).tsum_prod, (sm_Q2 h).tsum_prod, (sm_Q3 h).tsum_prod,
    (sm_Q4 h).tsum_prod]
  rfl

theorem fv2_split : ∑' p : LieIdx N × FLab N, dn (0, p.1) p.2 * Y v g n p.2 (0, p.1) =
    ∑' x : (LieIdx N × FLab N) × ((FLab N × FLab N) × (GLab N × FLab N)),
      dn (0, x.1.1) x.1.2 * (v.D1 x.2.1.1 x.1.2 x.2.2.1 * n x.2.2.1 x.2.2.2 * v.D1 x.2.1.2 x.2.2.2 (0, x.1.1) *
        g x.2.1.1 x.2.1.2) -
    (1 / 2 : ℝ) • ∑' x : (LieIdx N × FLab N) × (FLab N × FLab N),
      dn (0, x.1.1) x.1.2 * (v.D2 x.2.1 x.2.2 x.1.2 (0, x.1.1) * g x.2.1 x.2.2) := by
  have e : ∀ p : LieIdx N × FLab N, dn (0, p.1) p.2 * Y v g n p.2 (0, p.1) =
      ∑' q : (FLab N × FLab N) × (GLab N × FLab N), dn (0, p.1) p.2 * (v.D1 q.1.1 p.2 q.2.1 * n q.2.1 q.2.2 *
        v.D1 q.1.2 q.2.2 (0, p.1) * g q.1.1 q.1.2) -
      (1 / 2 : ℝ) • ∑' q : FLab N × FLab N, dn (0, p.1) p.2 * (v.D2 q.1 q.2 p.2 (0, p.1) * g q.1 q.2) := fun p => by
    unfold Y
    have t1 := (h.i5 p.2 (0, p.1)).iter
    have t2 := (h.i6 p.2 (0, p.1)).smul (1 / 2 : ℝ)
    rw [Summable.tsum_sub t1.summable t2.summable, Summable.tsum_const_smul _ (h.i6 _ _).summable,
      ← (h.i5 _ _).tsum_prod, mul_sub, mul_smul_comm, ← (h.i5 _ _).summable.tsum_mul_left,
      ← (h.i6 _ _).summable.tsum_mul_left]
  have s1 := (sm_R1 h).iter
  have s2 := (sm_R2 h).iter
  rw [tsum_congr e, Summable.tsum_sub s1.summable (s2.smul _).summable, Summable.tsum_const_smul _ s2.summable,
    (sm_R1 h).tsum_prod, (sm_R2 h).tsum_prod]

/-- **(V)**: the variation of the functional is (e.var). -/
theorem vid : dL v g dg n dn + dPsi v g dg n dn = FV v g dg n dn := by
  unfold FV dL dPsi
  rw [fv1_split h, fv2_split h, E2 h, E7 h, E6 h, E4 h, E9 h, E10 h, E1 h, E3 h, E5 h, E8 h]
  module

end VI

end YMFlow.M3.Proofs.Reduction
