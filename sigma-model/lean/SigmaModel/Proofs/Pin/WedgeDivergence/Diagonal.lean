module

public import SigmaModel.Proofs.Pin.WedgeDivergence.Basis
public import SigmaModel.Proofs.Lift.OffsetNear.WeightedAdjoint

/-! PinDiagonal, L4345–L4348. The projection derivative is supported on the diagonal. -/

public section

open scoped Matrix RealInnerProductSpace
open Finset
namespace SigmaModel.PinWedge

open Bg FormCalc
noncomputable section

variable {X : Type*} [Fintype X] {n : ℕ}

private def projEntry (e : Amb n) (b c : RotPlane n) : ℝ :=
  verticalPart e (spinMatrix (planeGenerator b)) c.1.2 c.1.1

private theorem projEntry_smooth (b c : RotPlane n) :
    ContDiff ℝ (⊤ : ENat) (fun e : Amb n => projEntry e b c) := by
  simp only [projEntry, verticalPart, horizontalPart, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct]
  have hc (i : Fin n) : ContDiff ℝ (⊤ : ENat) (fun e : Amb n => e i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_const.sub
    (((ContDiff.sum fun i _ => contDiff_const.mul (hc i)).mul (hc _)).sub
      ((hc _).mul (ContDiff.sum fun i _ => contDiff_const.mul (hc i))))

omit [Fintype X] in
private theorem vertical_sum (q : Config X n) (A : LiftLabel X n → ℝ)
    (x : X) (c : RotPlane n) :
    pinVertical q A (x,c) = ∑ b, A (x,b) * projEntry (q x) b c := by
  classical
  have hs (i j : Fin n) :
      spinMatrix (liftGenerator A x) i j =
        ∑ b : RotPlane n, A (x,b) * spinMatrix (planeGenerator b) i j := by
    change EuclideanSpace.proj i (liftGenerator A x (EuclideanSpace.single j 1)) = _
    simp [liftGenerator, spinMatrix, _root_.sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul]
  simp only [pinVertical, projEntry, verticalPart, horizontalPart, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, hs, mul_sub, sum_sub_distrib,
    sum_mul, mul_sum]
  congr 1
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

open Classical in
private theorem deriv_proj (a : LiftLabel X n) (q : Config X n) (x : X)
    (b c : RotPlane n) :
    rotDeriv a.1 (planeGenerator a.2) (fun u : X → Amb n => projEntry (u x) b c)
      (ambientConfig q) =
        if x = a.1 then fderiv ℝ (fun e => projEntry e b c) (q x)
          (planeGenerator a.2 (q x)) else 0 := by
  classical
  unfold rotDeriv
  let P : (X → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj x
  let f : Amb n → ℝ := fun e => projEntry e b c
  have hp : DifferentiableAt ℝ f (P (ambientConfig q)) :=
    (projEntry_smooth b c).differentiable (by simp) _
  have hd := hp.hasFDerivAt.comp (ambientConfig q) P.hasFDerivAt
  change fderiv ℝ (f ∘ P) (ambientConfig q) _ = _
  rw [hd.fderiv]
  change fderiv ℝ f (q x) (siteGenerator a.1 (planeGenerator a.2) (ambientConfig q) x) = _
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    siteGenerator, ContinuousLinearMap.single_apply, Pi.single_apply]
  split_ifs with h
  · subst x
    rfl
  · rw [map_zero]

open Classical in
private theorem transfer_deriv
    (C : Config X n → Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (hC : ∀ a b, PinSmooth (fun q => C q a b))
    (hh : ∀ q, PinHorizontal q (C q)) (q : Config X n)
    (a : LiftLabel X n) (x : X) (c : RotPlane n) :
    -(∑ b, liftBasisDeriv a (fun r => C r a (x,b)) q * projEntry (q x) b c) =
      if x = a.1 then
        ∑ b, C q a (x,b) * fderiv ℝ (fun e => projEntry e b c) (q x)
          (planeGenerator a.2 (q x)) else 0 := by
  classical
  choose F hF eF using hC
  let G (u : X → Amb n) := ∑ b, F a (x,b) u * projEntry (u x) b c
  have hP (b : RotPlane n) : ContDiff ℝ (⊤ : ENat)
      (fun u : X → Amb n => projEntry (u x) b c) :=
    (projEntry_smooth b c).comp (contDiff_apply ℝ (Amb n) x)
  have hG : ContDiff ℝ (⊤ : ENat) G :=
    ContDiff.sum fun b _ => (hF a (x,b)).mul (hP b)
  have hz : (fun r : Config X n => G (ambientConfig r)) = 0 := by
    funext r
    have he := congrFun (hh r a) (x,c)
    change pinVertical r (C r a) (x,c) = 0 at he
    change G (ambientConfig r) = 0
    simpa only [G, eF, vertical_sum, ambientConfig] using he
  have hd : rotDeriv a.1 (planeGenerator a.2) G (ambientConfig q) = 0 := by
    rw [← Tools.liftBasisDeriv_eq_rotDeriv a (hG.differentiable (by simp)), hz]
    simp [liftBasisDeriv, locWordDeriv]
  have hd' :
      rotDeriv a.1 (planeGenerator a.2) G (ambientConfig q) =
        ∑ b, (F a (x,b) (ambientConfig q) * rotDeriv a.1 (planeGenerator a.2)
            (fun u => projEntry (u x) b c) (ambientConfig q) +
          projEntry (q x) b c * rotDeriv a.1 (planeGenerator a.2)
            (F a (x,b)) (ambientConfig q)) := by
    unfold G rotDeriv
    rw [show (fun u : X → Amb n => ∑ b, F a (x,b) u * projEntry (u x) b c) =
      (∑ b : RotPlane n, fun u => F a (x,b) u * projEntry (u x) b c) by
        funext u; rw [Finset.sum_apply]]
    rw [fderiv_sum fun b _ => ((hF a (x,b)).mul (hP b)).differentiable (by simp) _]
    rw [_root_.sum_apply]
    apply sum_congr rfl
    intro b _
    exact LiftOffsetNear.rotation_mul _ _ ((hF a (x,b)).differentiable (by simp))
      ((hP b).differentiable (by simp)) _
  rw [hd', sum_add_distrib] at hd
  have he (b : RotPlane n) : rotDeriv a.1 (planeGenerator a.2) (F a (x,b))
      (ambientConfig q) = liftBasisDeriv a (fun r => C r a (x,b)) q := by
    rw [← Tools.liftBasisDeriv_eq_rotDeriv a ((hF a (x,b)).differentiable (by simp))]
    simp_rw [eF]
  simp_rw [deriv_proj, eF, he] at hd
  by_cases hx : x = a.1 <;> simp [hx] at hd ⊢ <;>
    simp_rw [mul_comm (projEntry _ _ _) _] at hd <;> linarith

private def localKernel (e : Amb n) (a b c : RotPlane n) : ℝ :=
  fderiv ℝ (fun v => projEntry v b c) e (planeGenerator a e) +
    (∑ d : RotPlane n, liftPlaneCoord d (planeGenerator a * planeGenerator b -
      planeGenerator b * planeGenerator a) * projEntry e d c) / 2

private theorem localKernel_continuous (a b c : RotPlane n) :
    Continuous (fun e : Amb n => localKernel e a b c) := by
  have hd : ContDiff ℝ (⊤ : ENat) (fderiv ℝ fun e => projEntry e b c) :=
    (projEntry_smooth b c).fderiv_right (by simp)
  exact (hd.continuous.clm_apply (planeGenerator a).continuous).add
    ((continuous_finsetSum _ fun d _ => continuous_const.mul
      (projEntry_smooth d c).continuous).div_const 2)

private theorem vertical_div_local
    (D : Config X n → ℝ) (C : Config X n → Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (hC : ∀ a b, PinSmooth (fun q => C q a b))
    (hh : ∀ q, PinHorizontal q (C q)) (q : Config X n) (x : X) (c : RotPlane n) :
    pinVertical q (pinDiv D C q) (x,c) =
      ∑ a : RotPlane n, ∑ b : RotPlane n, C q (x,a) (x,b) * localKernel (q x) a b c := by
  classical
  rw [vertical_sum]
  simp only [pinDiv, liftDiv, add_mul, sum_add_distrib, sum_mul, sub_mul,
    sum_sub_distrib, div_mul_eq_mul_div, ← sum_div]
  have hs : (∑ b : RotPlane n, ∑ a : LiftLabel X n,
      C q a (x,b) * liftBasisDeriv a D q * projEntry (q x) b c) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    have hz := congrFun (hh q a) (x,c)
    change pinVertical q (C q a) (x,c) = 0 at hz
    rw [vertical_sum] at hz
    simp_rw [show ∀ b : RotPlane n, C q a (x,b) * liftBasisDeriv a D q *
      projEntry (q x) b c = liftBasisDeriv a D q *
        (C q a (x,b) * projEntry (q x) b c) from fun b => by ring,
      ← mul_sum, hz, mul_zero]
  rw [hs, zero_sub, sum_comm (f := fun b a =>
    liftBasisDeriv a (fun r => C r a (x,b)) q * projEntry (q x) b c),
    ← sum_neg_distrib]
  simp_rw [transfer_deriv C hC hh q]
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single x]
  rotate_left
  · intro y _ hy
    simp [Ne.symm hy]
  · simp
  simp only [ite_true]
  have hb : (∑ d : RotPlane n, ∑ a : LiftLabel X n, ∑ b : LiftLabel X n,
      C q a b * pinComm (pinBasis a) (pinBasis b) (x,d) * projEntry (q x) d c) =
      ∑ a : RotPlane n, ∑ b : RotPlane n, ∑ d : RotPlane n,
        C q (x,a) (x,b) * liftPlaneCoord d (planeGenerator a * planeGenerator b -
          planeGenerator b * planeGenerator a) * projEntry (q x) d c := by
    let H (a b d : RotPlane n) := C q (x,a) (x,b) *
      liftPlaneCoord d (planeGenerator a * planeGenerator b -
        planeGenerator b * planeGenerator a) * projEntry (q x) d c
    calc
      _ = ∑ d : RotPlane n, ∑ a : RotPlane n, ∑ b : RotPlane n, H a b d := by
        apply sum_congr rfl
        intro d _
        rw [Fintype.sum_prod_type, sum_eq_single x]
        · apply sum_congr rfl
          intro a _
          rw [Fintype.sum_prod_type, sum_eq_single x]
          · apply sum_congr rfl
            intro b _
            simp [H, comm_coord]
          · intro y _ hy
            apply sum_eq_zero
            intro b _
            simp [comm_coord, Ne.symm hy]
          · simp
        · intro y _ hy
          apply sum_eq_zero
          intro a _
          apply sum_eq_zero
          intro b _
          simp [comm_coord, Ne.symm hy]
        · simp
      _ = ∑ a : RotPlane n, ∑ d : RotPlane n, ∑ b : RotPlane n, H a b d := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro a _
        exact sum_comm
  rw [hb]
  simp only [localKernel, mul_add, sum_add_distrib]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  rw [sum_div]
  apply sum_congr rfl
  intro b _
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro d _
  ring

private theorem kernel_bound (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (e : Sph n) (c : RotPlane n),
      ∑ a : RotPlane n, ∑ b : RotPlane n, |localKernel (e : Amb n) a b c| ≤ M := by
  let F (e : Amb n) := ∑ c : RotPlane n, ∑ a : RotPlane n,
    ∑ b : RotPlane n, |localKernel e a b c|
  have hF : Continuous F := continuous_finsetSum _ fun c _ =>
    continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => (localKernel_continuous a b c).abs
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Amb n) 1).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun e c => ?_⟩
  calc
    _ ≤ F e := single_le_sum (fun c _ => by positivity) (mem_univ c)
    _ ≤ ‖F e‖ := le_abs_self _
    _ ≤ M := hM e e.property
    _ ≤ _ := by linarith [le_max_left M 0]

private theorem diagonal_bound (n : ℕ) (M : ℝ) (hM : 0 < M)
    (hk : ∀ (e : Sph n) (c : RotPlane n),
      ∑ a : RotPlane n, ∑ b : RotPlane n, |localKernel (e : Amb n) a b c| ≤ M)
    {X : Type*} [Fintype X] (D : Config X n → ℝ)
    (C : Config X n → Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (hC : ∀ a b, PinSmooth (fun q => C q a b))
    (hh : ∀ q, PinHorizontal q (C q)) (q : Config X n) (x : X) :
    ‖liftAtSite (pinVertical q (pinDiv D C q)) x‖ ≤
      ((Real.sqrt (Fintype.card (RotPlane n)) + 1) * M) *
        Real.sqrt (∑ a : RotPlane n, ∑ b : RotPlane n, C q (x,a) (x,b) ^ 2) := by
  let S := ∑ a : RotPlane n, ∑ b : RotPlane n, C q (x,a) (x,b) ^ 2
  let R := Real.sqrt S
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hentry (a b : RotPlane n) : |C q (x,a) (x,b)| ≤ R := by
    have he : C q (x,a) (x,b) ^ 2 ≤ S :=
      (single_le_sum (fun k _ => sq_nonneg (C q (x,a) (x,k))) (mem_univ b)).trans
        (single_le_sum (fun k _ => sum_nonneg fun l _ => sq_nonneg (C q (x,k) (x,l)))
          (mem_univ a))
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt he
  have hcoord (c : RotPlane n) : |pinVertical q (pinDiv D C q) (x,c)| ≤ M * R := by
    rw [vertical_div_local D C hC hh]
    calc
      _ ≤ ∑ a : RotPlane n, ∑ b : RotPlane n,
          |C q (x,a) (x,b) * localKernel (q x) a b c| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : RotPlane n, ∑ b : RotPlane n, R * |localKernel (q x) a b c| := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro b _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hentry a b) (abs_nonneg _)
      _ = R * ∑ a : RotPlane n, ∑ b : RotPlane n, |localKernel (q x) a b c| := by
        simp only [mul_sum]
      _ ≤ M * R := by rw [mul_comm M R]; exact mul_le_mul_of_nonneg_left (hk (q x) c) hR
  have hn := EuclideanSpace.norm_sq_eq (liftAtSite (pinVertical q (pinDiv D C q)) x)
  have hsquares :
      ‖liftAtSite (pinVertical q (pinDiv D C q)) x‖ ^ 2 ≤
        (Fintype.card (RotPlane n) : ℝ) * (M * R) ^ 2 := by
    rw [hn]
    calc
      _ ≤ ∑ c : RotPlane n, (M * R) ^ 2 := by
        apply sum_le_sum
        intro c _
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord c) 2
      _ = _ := by simp [nsmul_eq_mul]
  have hpos : 0 ≤ ((Real.sqrt (Fintype.card (RotPlane n)) + 1) * M) * R := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hpos).mp
  refine hsquares.trans ?_
  have hc := Real.sq_sqrt (show 0 ≤ (Fintype.card (RotPlane n) : ℝ) by positivity)
  have hcn := Real.sqrt_nonneg (Fintype.card (RotPlane n) : ℝ)
  nlinarith only [hc, hcn, sq_nonneg (M * R), mul_nonneg hcn (sq_nonneg (M * R))]

end
end SigmaModel.PinWedge

namespace SigmaModel

theorem PinDiagonal.proof : PinDiagonal.Stmt := by
  intro n
  obtain ⟨M, hM, hk⟩ := PinWedge.kernel_bound n
  refine ⟨(Real.sqrt (Fintype.card (Bg.RotPlane n)) + 1) * M, by positivity, ?_⟩
  intro X _ D _ C hh hC q x
  exact PinWedge.diagonal_bound n M hM hk D C hC (fun r => (hh r).2) q x

end SigmaModel

