module

public import SigmaModel.Proofs.Pin.WedgeDivergence.Basis
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
public import SigmaModel.Proofs.Bg.Gauss2.Wedge.OneForm

/-! Evaluation of one-forms and their exterior derivatives on rotations, L4334–L4339. -/

public section

open scoped Matrix RealInnerProductSpace
open Finset
namespace SigmaModel.PinWedge

open Bg FormCalc Bg.Codifferential

noncomputable section

variable {X : Type*} [Fintype X] {n : ℕ}

open Classical in
def rot (a : LiftLabel X n) : (X → Amb n) →L[ℝ] (X → Amb n) :=
  siteGenerator a.1 (planeGenerator a.2)

def oneMap : ((X → Amb n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ((X → Amb n) →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X → Amb n)
    (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

def formOne (ψ : Smooth ℝ X n 1) (u : X → Amb n) : (X → Amb n) →L[ℝ] ℝ :=
  oneMap (ψ.toFun u)

theorem formOne_smooth (ψ : Smooth ℝ X n 1) :
    ContDiff ℝ (⊤ : ENat) (formOne ψ) :=
  by
    unfold formOne
    exact (oneMap (X := X) (n := n)).contDiff.comp ψ.smooth

private theorem oneMap_apply (f : (X → Amb n) [⋀^Fin 1]→L[ℝ] ℝ)
    (v : Fin 1 → X → Amb n) : oneMap f (v 0) = f v := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := X → Amb n) (F := ℝ) (0 : Fin 1)
  have h := DFunLike.congr_fun (e.apply_symm_apply f) v
  exact h

private theorem frame_eval (A : LiftLabel X n → ℝ) (q : Config X n) :
    ∑ i : X × Fin n, (liftGenerator A i.1 (q i.1) i.2) • frame q i =
      fun x => liftGenerator A x (q x) := by
  classical
  rw [Fintype.sum_prod_type]
  have ht (x : X) : tang (q x : Amb n) (liftGenerator A x (q x)) =
      liftGenerator A x (q x) := by
    have h := LiftUncut.generator_skew A x (q x) (q x)
    have hh : inner ℝ (q x : Amb n) (liftGenerator A x (q x)) = 0 := by
      linarith [real_inner_comm (liftGenerator A x (q x)) (q x : Amb n)]
    simp [tang, hh]
  funext x
  rw [Finset.sum_apply, sum_eq_single x]
  · rw [Finset.sum_apply]
    simp only [frame, ambFrame, Pi.smul_apply, Pi.single_eq_same, ambient]
    let P : Amb n →L[ℝ] Amb n := ContinuousLinearMap.id ℝ _ -
      (innerSL ℝ (q x : Amb n)).smulRight (q x : Amb n)
    have he (i : Fin n) : tang (q x : Amb n) (basisVec i) = P (basisVec i) := rfl
    simp_rw [he, ← map_smul, ← map_sum, Bg.FormClasses.sum_smul_basisVec]
    exact ht x
  · intro y _ hy
    rw [Finset.sum_apply]
    simp [frame, ambFrame, Pi.single_eq_of_ne (Ne.symm hy)]
  · simp

theorem rot_apply (a : LiftLabel X n) (u : X → Amb n) (x : X) :
    rot a u x = liftGenerator (pinBasis a) x (u x) := by
  classical
  rw [generator_basis]
  by_cases h : x = a.1 <;>
    simp [rot, siteGenerator, ContinuousLinearMap.single_apply, h]

theorem sum_rot (A : LiftLabel X n → ℝ) (u : X → Amb n) :
    (∑ a, A a • rot a u) = fun x => liftGenerator A x (u x) := by
  classical
  funext x
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp only [Pi.smul_apply, rot_apply, generator_basis]
  rw [sum_eq_single x]
  · simp [liftGenerator, _root_.sum_apply, smul_apply]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem one_pair (ψ : Smooth ℝ X n 1) (A : LiftLabel X n → ℝ) (q : Config X n) :
    ∑ I, pinOne A q I * ψ.val q I =
      ∑ a, A a * formOne ψ (ambientConfig q) (rot a (ambientConfig q)) := by
  classical
  let e := Equiv.funUnique (Fin 1) (X × Fin n)
  rw [← e.symm.sum_comp]
  simp only [pinOne, oneArr, Smooth.val, Smooth.coeff, ← oneMap_apply]
  change (∑ i : X × Fin n, liftGenerator A i.1 (q i.1) i.2 *
    formOne ψ (ambientConfig q) (frame q i)) = _
  simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, frame_eval]
  congr 1
  funext x
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp only [map_smul, Pi.smul_apply, rot_apply, generator_basis]
  rw [sum_eq_single x]
  · simp [liftGenerator, _root_.sum_apply, smul_apply, ambientConfig]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

def extOne (ψ : Smooth ℝ X n 1) (u : X → Amb n) :
    (X → Amb n) →L[ℝ] (X → Amb n) →L[ℝ] ℝ :=
  fderiv ℝ (formOne ψ) u - (fderiv ℝ (formOne ψ) u).flip

private theorem extOne_eval (ψ : Smooth ℝ X n 1) (q : Config X n)
    (I : Idx X n 2) :
    ψ.ext (fun _ => 1) q I =
      extOne ψ (ambientConfig q) (frame q (I 0)) (frame q (I 1)) := by
  have hd : fderiv ℝ (formOne ψ) (ambientConfig q) =
      oneMap.comp (fderiv ℝ ψ.toFun (ambientConfig q)) := by
    unfold formOne
    exact (oneMap.hasFDerivAt.comp _ (ψ.smooth.differentiable (by simp) _).hasFDerivAt).fderiv
  rw [extOne, hd]
  simp only [Smooth.ext, sub_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply]
  rw [Fin.sum_univ_two]
  have he (f : (X → Amb n) [⋀^Fin 1]→L[ℝ] ℝ) (v : X → Amb n) :
      oneMap f v = f (fun _ => v) := oneMap_apply f (fun _ => v)
  rw [he, he]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_mul,
    ← sub_eq_add_neg, RCLike.ofReal_real_eq_id, id_eq]
  congr 2 <;> funext k <;> fin_cases k <;> rfl

private theorem pinTwo_coeff (q : Config X n)
    (C : Matrix (LiftLabel X n) (LiftLabel X n) ℝ) (hC : PinAlternating C)
    (I : Idx X n 2) :
    pinTwo C q I = ∑ a, ∑ b, C a b *
      rot a (ambientConfig q) (I 0).1 (I 0).2 *
      rot b (ambientConfig q) (I 1).1 (I 1).2 := by
  classical
  have hy (a : LiftLabel X n) (i : X × Fin n) :
      liftGenerator (pinBasis a) i.1 (q i.1) i.2 =
        rot a (ambientConfig q) i.1 i.2 := by rw [rot_apply]; rfl
  simp only [pinTwo, rotWedge, wedgeArr, wedgeCoeffs, hy]
  simp_rw [mul_sub, sum_sub_distrib]
  let F (a b : LiftLabel X n) := C a b *
    rot a (ambientConfig q) (I 0).1 (I 0).2 *
    rot b (ambientConfig q) (I 1).1 (I 1).2
  have he : (∑ a, ∑ b, C a b *
    (rot a (ambientConfig q) (I 1).1 (I 1).2 *
      rot b (ambientConfig q) (I 0).1 (I 0).2)) = -(∑ a, ∑ b, F a b) := by
    rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro b _
    rw [hC b a]
    dsimp [F]
    ring
  rw [he]
  simp_rw [← mul_assoc]
  change ((∑ a, ∑ b, F a b) - -(∑ a, ∑ b, F a b)) / 2 = ∑ a, ∑ b, F a b
  ring

private theorem bilinear_pair (B : (X → Amb n) →L[ℝ] (X → Amb n) →L[ℝ] ℝ)
    (q : Config X n) (a b : LiftLabel X n) :
    (∑ i : X × Fin n, ∑ j : X × Fin n,
      rot a (ambientConfig q) i.1 i.2 * rot b (ambientConfig q) j.1 j.2 *
        B (frame q i) (frame q j)) =
      B (rot a (ambientConfig q)) (rot b (ambientConfig q)) := by
  have hf (a : LiftLabel X n) :
      (∑ i : X × Fin n, rot a (ambientConfig q) i.1 i.2 • frame q i) =
        rot a (ambientConfig q) := by
    simp_rw [rot_apply, ambientConfig]
    rw [frame_eval]
    funext x
    rw [rot_apply]
    rfl
  calc
    _ = B (∑ i : X × Fin n, rot a (ambientConfig q) i.1 i.2 • frame q i)
        (∑ j : X × Fin n, rot b (ambientConfig q) j.1 j.2 • frame q j) := by
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hf a, hf b]

theorem two_pair (ψ : Smooth ℝ X n 1)
    (C : Matrix (LiftLabel X n) (LiftLabel X n) ℝ) (hC : PinAlternating C)
    (q : Config X n) :
    ∑ I, pinTwo C q I * ψ.ext (fun _ => 1) q I =
      ∑ a, ∑ b, C a b * extOne ψ (ambientConfig q)
        (rot a (ambientConfig q)) (rot b (ambientConfig q)) := by
  classical
  simp_rw [pinTwo_coeff q C hC, extOne_eval, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [mul_assoc (C a b)]
  rw [← mul_sum, ← bilinear_pair]
  congr 1
  let G (p : (X × Fin n) × (X × Fin n)) :=
    rot a (ambientConfig q) p.1.1 p.1.2 * rot b (ambientConfig q) p.2.1 p.2.2 *
      extOne ψ (ambientConfig q) (frame q p.1) (frame q p.2)
  calc
    _ = ∑ p, G p := Fintype.sum_equiv (finTwoArrowEquiv (X × Fin n)) _ _ fun _ => rfl
    _ = _ := Fintype.sum_prod_type G

private theorem rot_comm (a b : LiftLabel X n) (u : X → Amb n) :
    (rot a * rot b - rot b * rot a) u =
      ∑ d, pinComm (pinBasis a) (pinBasis b) d • rot d u := by
  rw [sum_rot]
  funext x
  simp only [sub_apply, Pi.sub_apply, mul_apply_eq_comp, rot_apply, comm_same_site]
 
@[expose] def testOne (ψ : Smooth ℝ X n 1) (a : LiftLabel X n) (u : X → Amb n) : ℝ :=
  formOne ψ u (rot a u)

theorem testOne_smooth (ψ : Smooth ℝ X n 1) (a : LiftLabel X n) :
    ContDiff ℝ (⊤ : ENat) (testOne ψ a) :=
  (formOne_smooth ψ).clm_apply (rot a).contDiff

open Classical in
theorem extOne_rotation (ψ : Smooth ℝ X n 1) (a b : LiftLabel X n) (u : X → Amb n) :
    extOne ψ u (rot a u) (rot b u) =
      rotDeriv a.1 (planeGenerator a.2) (testOne ψ b) u -
      rotDeriv b.1 (planeGenerator b.2) (testOne ψ a) u +
      ∑ d, pinComm (pinBasis a) (pinBasis b) d * testOne ψ d u := by
  have h := (@Bg.OneFormCoefficients.proof (X → Amb n) (X → Amb n)
    _ _ _ _ (formOne ψ)).2 (rot a) (rot b) u
    ((formOne_smooth ψ).differentiable (by simp) u)
  rw [extOne]
  simp only [sub_apply, ContinuousLinearMap.flip_apply]
  unfold testOne rotDeriv
  change _ = fderiv ℝ (fun y => formOne ψ y (rot b y)) u (rot a u) -
    fderiv ℝ (fun y => formOne ψ y (rot a y)) u (rot b u) + _
  dsimp only at h
  rw [← h, rot_comm, map_sum]
  simp only [map_smul, smul_eq_mul]

end
end SigmaModel.PinWedge
