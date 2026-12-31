module

public import SigmaModel.Proofs.Spin.Source.SourceJointBounds
public import SigmaModel.Proofs.Spin.Source.JointGrowth
public import SigmaModel.Proofs.Spin.Source.UniformChartBudget
public import SigmaModel.Proofs.Spin.Source.RateBound
public import SigmaModel.Proofs.Spin.Contraction.PointRows

/-!
# Realized source chart geometry
L3477–L3489. The fine and coarse coordinates are both placed on the
fine auxiliary torus for action coefficient and Gaussian estimates.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction ObsTorus DriftHighPrediction
open scoped Matrix

/-- The actual joint distance, with each output block represented by its centre. -/
@[expose] noncomputable def pointJointDist {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') :
    ((spinAux L r).Grp 0 × Fin n) ⊕ ((spinAux L r).Grp 1 × Fin n) →
    ((spinAux L r).Grp 0 × Fin n) ⊕ ((spinAux L r).Grp 1 × Fin n) → ℝ :=
  fun i j =>
    let X := spinAux L r
    let loc := Sum.elim Prod.fst (fun y => (X.per 0).proj (P.grid.mat *ᵥ (X.per 1).lift y.1))
    (X.per 0).dist (loc i) (loc j)

/-- The fine-coordinate distance is the auxiliary torus distance. -/
theorem pointJointDist_fine {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (i j : (spinAux L r).Grp 0 × Fin n) :
    pointJointDist P (Sum.inl i) (Sum.inl j) = ((spinAux L r).per 0).dist i.1 j.1 := rfl

/-- Restrict the joint bounds to the fine chart. -/
theorem SourceJointBounds.toReadout {I J : Type} [Fintype I] [Fintype J]
    {dist : I ⊕ J → I ⊕ J → ℝ} {o : I} {P : Matrix I I ℝ} {u h : I → ℝ}
    {w v : J → ℝ} {K M σ η : ℝ} (H : SourceJointBounds dist o P u h w v K M σ η) :
    ReadoutChartBounds P u h (fun i j => dist (Sum.inl i) (Sum.inl j)) o σ K M := by
  refine ⟨H.covariance, H.diagonal, fun i => (H.nonnegSymm _ _).1,
    fun i => H.mean (Sum.inl i), fun i => H.direction (Sum.inl i),
    H.meanSup, H.fineDirection, ?_⟩
  have H' := H.card
  rw [Fintype.card_sum, Nat.cast_add] at H'
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]

/-- Actual point data satisfy the joint polynomial and Gaussian growth bounds. -/
theorem point_joint_bounds {L r n : ℕ} [NeZero L] [NeZero n] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (hx : P.x.1 = P.o)
    (hY : P.Y.1 = P.grid.index P.o) (hreg : P.grid.IsLawful)
    (hPQ : ((spinAux L r).per 0).IsCoarse P.grid ((spinAux L r).per 1))
    (hb : 0 < spinNoise P.b') (hJ : 1 ≤ P.J) (hg : 0 < spinNoise P.D.b)
    (hRatio : spinNoise P.b' / spinNoise P.D.b ≤ 2) (hσ : 1 ≤ P.D.σ)
    (B Babs K η M : ℝ) (hB : 0 ≤ B) (hBa : 0 ≤ Babs) (_hη : 0 ≤ η)
    (hrow : ∀ (w : (spinAux L r).Grp 1 → Amb n),
      (∀ y, ‖w y‖ ≤ euclNorm (((spinAux L r).per 1).lift y) ^ 2) →
      let v := fun x : Lattice => ∑ y, P.D.ops.pred (inputLabel P.grid P.o x) y • w y
      ‖v P.o‖ ≤ B ∧ ∀ x, ‖v x - v P.o‖ ≤ B / L * euclNorm (x - P.o) ^ 2)
    (H : P.RowBounds B Babs) (hP : P.covariance.PosSemidef)
    (hcov : ∀ i, ∑ j, Real.exp (η * ((spinAux L r).per 0).dist i.1 j.1) *
      |P.covariance i j| ≤ K)
    (hcard : (Fintype.card (((spinAux L r).Grp 0 × Fin n) ⊕
      ((spinAux L r).Grp 1 × Fin n)) : ℝ) ≤ K * P.D.σ ^ 20)
    (hK : 1 + Babs * (48 * 4 ^ 12) + (1 + Babs) * (32 * 4 ^ 20) ≤ K)
    (hM : (1 + 2 * P.J * B + 2 * B / L * P.J + 2 * B + 2 * B / L +
      32 * P.J + 32) * P.outputSize ≤ M)
    (hroom : ‖P.coords‖ ≤ P.D.σ ^ 12)
    (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u) :
    SourceJointBounds (pointJointDist P) (P.inLabel P.x, 0) P.covariance P.mean
      (P.translated u) P.coords (P.dir u) K M P.D.σ η := by
  let X := spinAux L r
  let T := X.per 0
  let loc : (X.Grp 0 × Fin n) ⊕ (X.Grp 1 × Fin n) → X.Grp 0 :=
    Sum.elim Prod.fst (fun y => T.proj (P.grid.mat *ᵥ (X.per 1).lift y.1))
  have hK₀ : 0 ≤ K := by
    nlinarith only [hK, hBa]
  have hdiag (i : X.Grp 0 × Fin n) : P.covariance i i ≤ K := by
    have hi := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => Real.exp (η * T.dist i.1 j.1) * |P.covariance i j|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    have hdist : T.dist i.1 i.1 = 0 := by
      rw [square_dist_eq_lift, sub_self]
      simp [Periods.square, euclNorm]
    rw [hdist, mul_zero, Real.exp_zero, one_mul] at hi
    exact (le_abs_self _).trans (hi.trans (hcov i))
  have HG := point_joint_growth P hx hY hreg hPQ hb (by linarith : 0 < P.J)
    hg hRatio B hB hrow u hu
  refine ⟨fun i j => ⟨DriftHighPrediction.dist_nonneg T (loc i) (loc j),
      DriftHighPrediction.dist_symm T (loc i) (loc j)⟩,
    fun i => ?_, fun i j k => DriftHighPrediction.dist_triangle T (loc i) (loc j) (loc k),
    hP, hdiag, hcov, ?_, ?_, ?_, hcard, ?_, ?_, ?_⟩
  · change T.dist (loc i) (loc i) = 0
    rw [square_dist_eq_lift, sub_self]
    simp [Periods.square, euclNorm]
  · intro i
    exact (HG i).1.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
  · intro i
    exact (HG i).2.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
  · intro i
    refine ((PiLp.norm_apply_le (P.meanAt i.1) i.2).trans (H.meanSup i.1)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [hK, hBa]
  · refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K * P.D.σ ^ 20)).2 fun i => ?_
    refine ((PiLp.norm_apply_le (P.translatedAt u i.1) i.2).trans
      (H.translatedSup u hu i.1)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [hK, hBa]
  · refine hroom.trans ?_
    refine (pow_le_pow_right₀ hσ (by decide : 12 ≤ 20)).trans ?_
    apply le_mul_of_one_le_left (by positivity)
    nlinarith only [hK, hBa]
  · refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K * P.D.σ ^ 20)).2 fun i => ?_
    refine ((PiLp.norm_apply_le (P.dirAt u i.1) i.2).trans (H.dirSup u hu i.1)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [hK, hBa]

end SigmaModel.SpinSource
