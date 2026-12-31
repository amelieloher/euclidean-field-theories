module

public import SigmaModel.Proofs.Stiff.JetStep.Kernel
public import SigmaModel.Proofs.Stiff.JetStep.Torus
public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Statements.Drift.Ward
public import SigmaModel.Proofs.Drift.FiniteJoint.Fold
public import SigmaModel.Proofs.Drift.OneStep.Ward
public import SigmaModel.Proofs.Drift.OneStep.FoldNorms
public import SigmaModel.Proofs.Drift.OneStep.Symmetry

/-!
# The reference series of a trajectory

For `ReferenceJetStep` (P2:L2975–3000). The three scalar coefficients of one reference
series, the folds of its higher coefficients, and the linearity of the finite Ward identity.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped ENNReal

/-! ### Folded tensors -/

section Fold

variable {d n : ℕ} {X : Type} [AddCommGroup X]

/-- Folding a translation invariant tensor gives a translation invariant tensor. -/
theorem fold_translate (P : Periods X) (T : DriftTensor d Lattice (n + 1))
    (hT : ∀ x I w, T (fun k => x + I k) w = T I w) (a : X) (I : Fin (n + 1) → X)
    (w : Fin (n + 1) → Amb d) :
    driftFoldTensor P T (fun k => a + I k) w = driftFoldTensor P T I w := by
  set δ : Lattice := P.lift (a + I 0) - P.lift (I 0) with hδ
  have hp : P.proj δ = a := by
    rw [hδ, map_sub, P.proj_lift, P.proj_lift, add_sub_cancel_right]
  let e (k : Fin n) : {z : Lattice // P.proj z = I k.succ} ≃
      {z : Lattice // P.proj z = a + I k.succ} :=
    (Equiv.addLeft δ).subtypeEquiv fun z => by
      change P.proj z = I k.succ ↔ P.proj (δ + z) = a + I k.succ
      rw [map_add, hp]
      exact (add_right_inj a).symm
  unfold driftFoldTensor
  rw [← (Equiv.piCongrRight e).tsum_eq]
  refine tsum_congr fun z => ?_
  have h : (Fin.cons (α := fun _ => Lattice) (P.lift (a + I 0))
      fun k => ((Equiv.piCongrRight e z) k : Lattice)) =
      fun j => δ + (Fin.cons (α := fun _ => Lattice) (P.lift (I 0))
        fun k => (z k : Lattice)) j := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [hδ]
    · rfl
  rw [h, hT]

/-- The fold of a localized plane tensor, in the graph diameter of a finite square. -/
theorem fold_tensorLe {s : ℕ} [NeZero s] {H B : ℝ} (hH : 0 < H) (hB : 0 ≤ B)
    {T : DriftTensor d Lattice (n + 1)}
    (hT : driftTensorNorm (fun x y => euclNorm (y - x)) H T ≤ ENNReal.ofReal B) :
    TensorLe (driftFoldTensor (Periods.square s s) T) (H / 4)
      (B * (∑' z : Lattice, Real.exp (-(H / (2 * (n + 1))) * euclNorm z)) ^ n) := by
  have h := DriftMapOneStepBounds.foldNorm_le (Periods.square s s) hH hB hT
  have h0 : 0 ≤ B * (∑' z : Lattice, Real.exp (-(H / (2 * (n + 1))) * euclNorm z)) ^ n :=
    mul_nonneg hB (pow_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) _)
  have h' := tensorLe_of_periods (by positivity : 0 ≤ H / 2) h0 h
  rwa [show H / 2 / 2 = H / 4 by ring] at h'

end Fold

/-! ### Linearity of the Ward identity -/

section Ward

variable {d k : ℕ} {X : Type} [DecidableEq X]

omit [DecidableEq X] in
private theorem entry_smul (c : ℝ) (T : DriftTensors d X) (m : ℕ) (I : Fin m → X)
    (w : Fin m → Amb d) :
    (⟨c • T.K, c • T.F, c • T.G⟩ : DriftTensors d X).entry m I w = c * T.entry m I w := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [DriftTensors.entry, mul_assoc]

private theorem remainder_smooth (T : DriftTensors d X) (I : Fin k → X) (u : Fin k → Amb d)
    (w : Amb d) :
    ContDiffAt ℝ k (fun z : Fin k → ℝ => ∑ x ∈ Finset.univ.image I,
      let v := ∑ i, if I i = x then z i • u i else 0
      (Real.sqrt (1 - ‖v‖ ^ 2) - 1) *
        ∑ l ∈ ({1, 3} : Finset ℕ).filter (fun l => l < k),
          (∑ J : Fin l → Fin k, (∏ i, z (J i)) *
            T.entry (l + 1) (Fin.cons x (fun i => I (J i)))
              (Fin.cons w (fun i => u (J i)))) / (l.factorial : ℝ)) 0 := by
  refine ContDiffAt.sum fun x _ => ContDiffAt.mul ?_ ?_
  · refine ContDiffAt.sub ?_ contDiffAt_const
    have hg : ContDiffAt ℝ k (fun z : Fin k → ℝ =>
        ∑ i, if I i = x then z i • u i else 0) 0 := by
      refine ContDiffAt.sum fun i _ => ?_
      split_ifs <;> fun_prop
    have h1 : ContDiffAt ℝ k (fun z : Fin k → ℝ =>
        1 - ‖∑ i, if I i = x then z i • u i else 0‖ ^ 2) 0 :=
      contDiffAt_const.sub (hg.norm_sq ℝ)
    exact h1.sqrt (by simp)
  · refine ContDiffAt.sum fun l _ => ContDiffAt.div_const ?_ _
    refine ContDiffAt.sum fun J _ => ContDiffAt.mul ?_ contDiffAt_const
    refine contDiffAt_prod fun i _ => ?_
    exact (ContinuousLinearMap.proj (J i) : (Fin k → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt

theorem ward_smul (c : ℝ) (T : DriftTensors d X) (hT : HasDriftWardAt T k) :
    HasDriftWardAt (⟨c • T.K, c • T.F, c • T.G⟩ : DriftTensors d X) k := by
  intro I u w
  have hr : driftWardRemainder (⟨c • T.K, c • T.F, c • T.G⟩ : DriftTensors d X) I u w =
      c * driftWardRemainder T I u w := by
    unfold driftWardRemainder
    have h := iteratedFDeriv_const_smul_apply' (a := c) (remainder_smooth T I u w)
    rw [← smul_eq_mul, ← smul_apply, ← h]
    congr 2
    funext z
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [mul_left_comm, Finset.mul_sum (a := c)]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [← mul_div_assoc, Finset.mul_sum]
    refine congrArg (· / (l.factorial : ℝ)) (Finset.sum_congr rfl fun J _ => ?_)
    rw [entry_smul]
    ring
  change HasSum (fun x => (⟨c • T.K, c • T.F, c • T.G⟩ : DriftTensors d X).entry (k + 1)
    (Fin.cons x I) (Fin.cons w u)) _
  simp only [entry_smul]
  rw [hr, ← mul_neg]
  exact (hT I u w).mul_left c

end Ward

/-! ### Scalar coefficients -/

/-- The scalar coefficients of one reference series, as plane convolution kernels. -/
structure ScalarSeries {d : ℕ} (T : DriftSeries d Lattice) (H B : ℝ) where
  k : Fin 3 → Lattice → ℝ
  eq : ∀ j, T.K j = convKer (k j)
  strip : ∀ j, StripLe H (k j) B
  total : ∀ j, ∑' x, k j x = 0
  turn : ∀ j x, k j (quarterTurn x) = k j x ∧ k j (swapAxes x) = k j x
  affine₀ : driftAffine (k 0) = 1
  affine₁ : driftAffine (k 1) = 0
  affine₂ : driftAffine (k 2) = 0

private theorem convKer_origin (f : Lattice → ℝ) : convKer f 0 = f := by
  funext y
  simp [convKer]

theorem scalarSeries_exists {d : ℕ} {T : DriftSeries d Lattice} {H B : ℝ} (hB : 0 ≤ B)
    (hT : IsDriftJetLocal H T) (hN : driftSeriesNorm H T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B)
    (h0 : driftAffine (T.K 0 0) = 1) (h1 : driftAffine (T.K 1 0) = 0)
    (h2 : driftAffine (T.K 2 0) = 0) : Nonempty (ScalarSeries T H B) := by
  choose k hk hs hz hturn using hT.1
  have he (j : Fin 3) : T.K j 0 = k j := by rw [hk j, convKer_origin]
  have hn (j : Fin 3) : driftStripNorm (k j) H ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hN
    unfold driftSeriesNorm
    refine le_add_right (le_add_right ?_)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun j => driftStripNorm (fun x => T.K j 0 x - (⟨0, 0, 0⟩ :
        DriftSeries d Lattice).K j 0 x) H) (fun _ _ => zero_le) (Finset.mem_univ j))
    congr 1
    funext x
    rw [he j]
    exact (sub_zero _).symm
  refine ⟨⟨k, hk, fun j => ?_, hz, hturn, ?_, ?_, ?_⟩⟩
  · refine stripLe_of_norm ?_ hB (hn j)
    simpa only [sum_abs_eq] using hs j
  · rwa [he] at h0
  · rwa [he] at h1
  · rwa [he] at h2

namespace ScalarSeries

variable {d : ℕ} {T : DriftSeries d Lattice} {H B : ℝ}

/-- The kernel of the evaluated series. -/
@[expose] def at_ (S : ScalarSeries T H B) (t : ℝ) : Lattice → ℝ :=
  S.k 0 + t • S.k 1 + t ^ 2 • S.k 2

theorem eval_eq (S : ScalarSeries T H B) (t : ℝ) : (T.eval t).K = convKer (S.at_ t) := by
  funext x y
  simp only [DriftSeries.eval, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, one_mul, pow_one, S.eq]
  rfl

theorem eval_origin (S : ScalarSeries T H B) (t : ℝ) : (T.eval t).K 0 = S.at_ t := by
  rw [S.eval_eq, convKer_origin]

theorem turn_at (S : ScalarSeries T H B) (t : ℝ) (x : Lattice) :
    S.at_ t (quarterTurn x) = S.at_ t x ∧ S.at_ t (swapAxes x) = S.at_ t x := by
  simp only [at_, Pi.add_apply, Pi.smul_apply, (S.turn _ x).1, (S.turn _ x).2, and_self]

end ScalarSeries

end

end SigmaModel.ReferenceJetStep
