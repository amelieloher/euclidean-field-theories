module

public import SigmaModel.Proofs.Pin.Inputs.ResidualAlgebra
public import SigmaModel.Proofs.Pin.Inputs.SupportStep
public import SigmaModel.Proofs.Pin.LocalResidual.Step
public import SigmaModel.Proofs.Pin.Inputs.RotationSmooth

/-! Pointwise majorants for the exceptional vertical residual in L4621. -/

public section

namespace SigmaModel.PinInputs

open Bg PinVerticalProof PinLocalResidual
open scoped Matrix

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)}

theorem site_l1 {G : Type} (f : LiftLabel G n → ℝ) (x : G) :
    ‖liftAtSite f x‖ ≤ ∑ a, |f (x,a)| := by
  classical
  have he : liftAtSite f x =
      ∑ a : RotPlane n, f (x,a) • EuclideanSpace.single a (1:ℝ) := by
    apply PiLp.ext
    intro a
    simp only [liftAtSite, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    simp
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_smul, Real.norm_eq_abs]

@[expose] noncomputable def sourceResidual (i : Fin J) (q : X.LocHistory J n)
    (S : PinSource (X.Grp (i.val+1)) n) (R : PinRun n L) :=
  pinSource ((R.lift i).kernel X i) (q i.castSucc) (q i.succ) S -
    pinDiv (X.pinConditionalAction R.grid R.strength R.beta i (q i.succ))
      (fun r => (R.lift i).pinLocalTensor R.order X i r (q i.succ) S) (q i.castSucc)

theorem sourceResidual_bound (i : Fin J) (q : X.LocHistory J n)
    (S : PinSource (X.Grp (i.val+1)) n) (x : X.Grp i)
    (M B : ℝ) (hM : 1 ≤ M)
    (h : StepControl (R.lift i) X i R.order R.grid R.strength R.beta M B) :
    ‖liftAtSite (sourceResidual i q S R) x‖ ≤
      (Fintype.card (RotPlane n):ℝ) *
        ((Fintype.card (RotPlane n):ℝ)*(1+2*n) +
          4*(Fintype.card (RotPlane n):ℝ) + 4*(Fintype.card (RotPlane n):ℝ)^2+4)*M^3 := by
  let P := (Fintype.card (RotPlane n):ℝ)
  have hP : 0 ≤ P := by positivity
  have hM0 : 0 ≤ M := by linarith
  have hpow : M^2 ≤ M^3 := pow_le_pow_right₀ hM (by decide)
  have hpow' : M ≤ M^3 := by simpa using pow_le_pow_right₀ hM (by decide : 1 ≤ 3)
  refine (site_l1 _ x).trans ?_
  have hterm (τ : RotPlane n) : |sourceResidual i q S R (x,τ)| ≤
      (P*(1+2*n)+4*P+4*P^2+4)*M^3 := by
    unfold sourceResidual
    rw [Pi.sub_apply]
    refine (abs_sub _ _).trans (add_le_add
      (source_bound h.source M hM0 h.column _ _ S (x,τ))
      (pinDiv_bound (R.lift i) R.order X i _ _ S _ (x,τ) M hM h.patch (h.row x)
        (fun a => h.action a _ _) (fun a b r => h.tensor S a b r _)
        (fun a b j r => h.tensorDeriv S a b j r _))) |>.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hpow' (show 0 ≤ P*(1+2*n) by positivity),
      mul_le_mul_of_nonneg_left hpow' hP,mul_le_mul_of_nonneg_left hpow (sq_nonneg P)]
  refine (Finset.sum_le_sum fun τ _ => hterm τ).trans_eq ?_
  simp [P, mul_assoc]

theorem sourceResidual_zero (i : Fin J) (q : X.LocHistory J n)
    (x : X.Grp i) (S : PinSource (X.Grp (i.val+1)) n)
    (M B : ℝ) (h : StepControl (R.lift i) X i R.order R.grid R.strength R.beta M B)
    (hc : (X.per i).IsCoarse (R.lift i).grid (X.per (i.val+1)))
    (hs : 2 ≤ Real.log (R.lift i).strength)
    (hS : S ∉ sourceSupport (R.lift i) X i x) :
    liftAtSite (sourceResidual i q S R) x = 0 := by
  classical
  apply PiLp.ext
  intro τ
  change sourceResidual i q S R (x,τ) = 0
  unfold sourceResidual
  rw [Pi.sub_apply, source_zero h.source hc hs _ _ S (x,τ) hS, zero_sub]
  suffices hz : pinDiv (X.pinConditionalAction R.grid R.strength R.beta i (q i.succ))
      (fun r => (R.lift i).pinLocalTensor R.order X i r (q i.succ) S)
      (q i.castSucc) (x,τ) = 0 by rw [hz,neg_zero]
  apply div_support _ _ {z | z ≠ x} _ _ (x,τ) (by simp)
  intro r a b hab
  have he (a b : LiftLabel (X.Grp i) n) (ha : a.1 = x) :
      (R.lift i).pinLocalTensor R.order X i r (q i.succ) S a b = 0 := by
    apply ((h.patch S).2 a b).2.2.1
    rw [ha]
    rcases S with a | ⟨a,b⟩
    · simpa [sourceSupport,TorusChain.liftBlocks] using hS
    · dsimp only
      rw [lt_max_iff]
      by_contra! hh
      exact hS (by simp [sourceSupport,TorusChain.liftBlocks,hh.1,hh.2])
  rcases hab with ha | hb
  · exact he a b (by simpa using ha)
  · rw [(h.patch S).1 r (q i.succ) |>.1 a b, he b a (by simpa using hb), neg_zero]

@[expose] noncomputable def prediction (i : Fin J) (R : PinRun n L) (X : TorusChain) :=
  foldKernel (X.per i).lift (X.per (i.val+1)).proj
    (liftTruncatedPred (R.lift i).grid (R.lift i).covariance (Real.log (R.lift i).strength))

omit [NeZero L] in
theorem transport_bound (i : Fin J) (q : X.LocHistory J n) (x : X.Grp i)
    (h : LiftLabel (X.Grp (i.val+1)) n → ℝ)
    (htr : 0 < R.transport) (hb : 1 < (R.lift i).strength) :
    ‖liftAtSite ((R.lift i).pinTransport R.transport X i (q i.castSucc) (q i.succ) h) x‖ ≤
      ∑ Y, |prediction i R X x Y| * ∑ a : RotPlane n, |h (Y,a)| := by
  let D := R.lift i
  let s := Real.log D.strength
  let δ := fun Y => min (1/4) (R.transport * spinNoise D.strength * s *
    (1 + (X.per (i.val+1)).dist ((X.per i).blockOf D.grid (X.per (i.val+1)) x) Y))
  let rot := fun Y => pinRotation (δ Y) (q i.succ Y) (q i.castSucc x)
  let v := fun Y => planeVector (spinMatrix (rot Y) * spinMatrix (liftGenerator h Y) *
    (spinMatrix (rot Y))ᵀ)
  have he : liftAtSite (D.pinTransport R.transport X i (q i.castSucc) (q i.succ) h) x =
      ∑ Y, prediction i R X x Y • v Y := by
    apply PiLp.ext
    intro τ
    change (D.pinTransport R.transport X i (q i.castSucc) (q i.succ) h) (x,τ) =
      (∑ Y, prediction i R X x Y • v Y).ofLp τ
    simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
    rfl
  have hδ (Y : X.Grp (i.val+1)) : 0 < δ Y := by
    dsimp [δ]
    have hs : 0 < s := Real.log_pos hb
    have hg : 0 < spinNoise D.strength := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hr : 0 ≤ (X.per (i.val+1)).dist ((X.per i).blockOf D.grid
        (X.per (i.val+1)) x) Y := Tools.dist_nonneg _ _ _
    exact lt_min (by norm_num) (by positivity)
  change ‖liftAtSite (D.pinTransport R.transport X i (q i.castSucc) (q i.succ) h) x‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    ‖v Y‖ = ‖liftAtSite h Y‖ := by
      dsimp only [v]
      rw [conjugate_plane_norm _ (pinRotation_isometry (hδ Y) (min_le_left _ _) _ _)
        _ (CostFixedRotation.rotation_matrix_skew h Y),planeVector_generator]
    _ ≤ _ := site_l1 h Y

/-- At a fixed history the residual is a sum over the receiving sources. -/
theorem field_bound (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (i : Fin J) (q : X.LocHistory J n) (x : X.Grp i)
    (M B : ℝ) (hM : 1 ≤ M)
    (h : StepControl (R.lift i) X i R.order R.grid R.strength R.beta M B)
    (hc : (X.per i).IsCoarse (R.lift i).grid (X.per (i.val+1)))
    (hs : 2 ≤ Real.log (R.lift i).strength) :
    let P := R.atLevel X k A (i.val+1) q
    let D := R.lift i
    let U := X.pinConditionalAction R.grid R.strength R.beta i (q i.succ)
    let F := D.pinFieldSource X i (q i.castSucc) (q i.succ) P -
      pinDiv U (fun r => D.pinLocal R.order X i r (q i.succ) P.1 P.2) (q i.castSucc)
    let C := (Fintype.card (RotPlane n):ℝ) *
        ((Fintype.card (RotPlane n):ℝ)*(1+2*n) +
          4*(Fintype.card (RotPlane n):ℝ) + 4*(Fintype.card (RotPlane n):ℝ)^2+4)*M^3
    ‖liftAtSite F x‖ ≤ ∑ S ∈ sourceSupport D X i x, C*|sourceWeight P.1 P.2 S| := by
  classical
  intro P D U F C
  have he : F = ∑ S, sourceWeight P.1 P.2 S • sourceResidual i q S R :=
    residual_field_eq A i h.patch q
  rw [he, ← siteRead_eq x, map_sum]
  simp only [map_smul, siteRead_eq]
  have hz : (∑ S, sourceWeight P.1 P.2 S • liftAtSite (sourceResidual i q S R) x) =
      ∑ S ∈ sourceSupport D X i x, sourceWeight P.1 P.2 S •
        liftAtSite (sourceResidual i q S R) x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [sourceResidual_zero i q x S M B h hc hs hS,smul_zero]
  rw [hz]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_comm C]
  exact mul_le_mul_of_nonneg_left (sourceResidual_bound i q S x M B hM h) (abs_nonneg _)

end SigmaModel.PinInputs
