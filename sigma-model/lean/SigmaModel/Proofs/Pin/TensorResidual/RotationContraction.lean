module

public import SigmaModel.Defs.Pin.History
public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane
public import SigmaModel.Proofs.Tools.History.RotationDerivative

/-! Rotation divergence and contraction with a linear test, for PinTensorResidual
(L4489–L4493). The commutator in pinDiv cancels the rotation derivative of the
second tangent factor. -/

public section

open scoped Matrix RealInnerProductSpace
open ContinuousLinearMap
namespace SigmaModel.PinTensorResidual

open Bg
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The linear infinitesimal rotation of the full ambient configuration. -/
abbrev rotMap (a : LiftLabel X n) : (X → Amb n) →L[ℝ] (X → Amb n) :=
  siteGenerator a.1 (planeGenerator a.2)

private theorem rotMap_apply (a : LiftLabel X n) (u : X → Amb n) (x : X) :
    rotMap a u x = if x = a.1 then planeGenerator a.2 (u x) else 0 := by
  by_cases h : x = a.1
  · subst x
    simp [rotMap, siteGenerator, ContinuousLinearMap.single_apply]
  · simp [rotMap, siteGenerator, ContinuousLinearMap.single_apply, h]

omit [Fintype X] in
private theorem generator_basis (a : LiftLabel X n) (x : X) :
    liftGenerator (pinBasis a) x = if x = a.1 then planeGenerator a.2 else 0 := by
  classical
  ext v : 1
  simp only [liftGenerator, pinBasis, sum_apply, smul_apply, Pi.single_apply]
  by_cases h : x = a.1
  · subst x
    rw [ite_eq_left rfl, Finset.sum_eq_single a.2]
    · simp
    · intro τ _ hτ
      simp [Prod.ext_iff, hτ]
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun τ _ => by simp [Prod.ext_iff, h]

/-- Pairing a rotation array with a linear test in ambient coordinates. -/
theorem generator_linear_test (A : LiftLabel X n → ℝ) (u : X → Amb n)
    (test : (X → Amb n) →L[ℝ] ℝ) :
    test (fun x => liftGenerator A x (u x)) =
      ∑ a, A a * test (rotMap a u) := by
  have he : (fun x => liftGenerator A x (u x)) = ∑ a, A a • rotMap a u := by
    funext x
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    simp only [rotMap_apply, Pi.smul_apply, smul_ite, smul_zero]
    rw [Finset.sum_eq_single x]
    · simp [liftGenerator, sum_apply, smul_apply]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  rw [he, map_sum]
  simp [map_smul, smul_eq_mul]

private theorem comm_skew (A B : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (hB : SpinSkew B) : SpinSkew (A * B - B * A) := by
  intro u v
  change inner ℝ (A (B u) - B (A u)) v = -inner ℝ u (A (B v) - B (A v))
  simp only [inner_sub_left, inner_sub_right]
  rw [hA, hB, hB, hA]
  ring

/-- The coefficient commutator of two basis arrays equals the ambient matrix
commutator acting on configurations. -/
theorem comm_basis_action (a b : LiftLabel X n) (u : X → Amb n) :
    (fun x => liftGenerator (pinComm (pinBasis a) (pinBasis b)) x (u x)) =
      rotMap a (rotMap b u) - rotMap b (rotMap a u) := by
  funext x
  let A := liftGenerator (pinBasis a) x
  let B := liftGenerator (pinBasis b) x
  change (∑ t : RotPlane n, liftPlaneCoord t (A * B - B * A) • planeGenerator t) (u x) = _
  rw [LiftUncut.generator_of_coords _ (comm_skew A B
    (LiftUncut.generator_skew _ _) (LiftUncut.generator_skew _ _))]
  change A (B (u x)) - B (A (u x)) = _
  dsimp only [A, B]
  simp only [generator_basis, Pi.sub_apply, rotMap_apply]
  split_ifs <;> simp_all

private theorem liftBasisDeriv_trace (a : LiftLabel X n)
    (f : (X → Amb n) → ℝ) (hf : Differentiable ℝ f) (q : Config X n) :
    liftBasisDeriv a (fun r => f (ambientConfig r)) q =
      fderiv ℝ f (ambientConfig q) (rotMap a (ambientConfig q)) := by
  rw [Tools.liftBasisDeriv_eq_rotDeriv a hf q]
  unfold rotDeriv
  congr 1
  funext x
  by_cases h : x = a.1 <;> simp [siteGenerator, rotMap, single_apply, h]

private theorem bracket_pair (C : Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (hC : ∀ a b, C a b = -C b a) (u : X → Amb n)
    (test : (X → Amb n) →L[ℝ] ℝ) :
    (∑ a, ((∑ b, ∑ c, C b c * pinComm (pinBasis b) (pinBasis c) a) / 2) *
      test (rotMap a u)) =
      -(∑ b, ∑ c, C b c * test (rotMap c (rotMap b u))) := by
  have hpair (b c : LiftLabel X n) :
      ∑ a, pinComm (pinBasis b) (pinBasis c) a * test (rotMap a u) =
        test (rotMap b (rotMap c u)) - test (rotMap c (rotMap b u)) := by
    rw [← generator_linear_test, comm_basis_action, map_sub]
  have h₁ : ∑ b, ∑ c, C b c * test (rotMap b (rotMap c u)) =
      -(∑ b, ∑ c, C b c * test (rotMap c (rotMap b u))) := calc
    _ = ∑ c, ∑ b, C b c * test (rotMap b (rotMap c u)) := Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      rw [hC b c]
      ring
  calc
    _ = (∑ b, ∑ c, C b c *
        ∑ a, pinComm (pinBasis b) (pinBasis c) a * test (rotMap a u)) / 2 := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [hpair, mul_sub, Finset.sum_sub_distrib, h₁]
      ring

/-- For a smooth alternating rotation tensor, pairing its algebra divergence
with a linear ambient test is the divergence of the rotation field obtained by
contracting the second index with the test's rotation derivative. -/
theorem rotation_div_contract (U : Config X n → ℝ)
    (C : (X → Amb n) → Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (q : Config X n) (test : (X → Amb n) →L[ℝ] ℝ)
    (hC : ∀ a b, Differentiable ℝ (fun u => C u a b))
    (hskew : ∀ a b, C (ambientConfig q) a b = -C (ambientConfig q) b a) :
    test (fun x => liftGenerator (pinDiv U (fun r => C (ambientConfig r)) q) x (q x)) =
      liftDiv U (fun r b => ∑ a, C (ambientConfig r) b a *
        test (rotMap a (ambientConfig r))) q := by
  let u := ambientConfig q
  let v a := test (rotMap a u)
  let d b a := fderiv ℝ (fun w => C w b a) u (rotMap b u)
  let s b := liftBasisDeriv b U q
  have hderiv (b : LiftLabel X n) :
      liftBasisDeriv b (fun r => ∑ a, C (ambientConfig r) b a *
        test (rotMap a (ambientConfig r))) q =
      ∑ a, (d b a * v a + C u b a * test (rotMap a (rotMap b u))) := by
    have hd (a : LiftLabel X n) : Differentiable ℝ
        (fun w => C w b a * test (rotMap a w)) :=
      (hC b a).mul (test.comp (rotMap a)).differentiable
    rw [liftBasisDeriv_trace b _ (Differentiable.fun_sum fun a _ => hd a) q]
    change (fderiv ℝ (fun w => ∑ a, C w b a * test (rotMap a w)) u) (rotMap b u) = _
    rw [fderiv_fun_sum (u := Finset.univ) (fun a _ => hd a u), sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    change (fderiv ℝ (fun w => C w b a * (test.comp (rotMap a)) w) u)
      (rotMap b u) = _
    rw [fderiv_fun_mul (hC b a u) ((test.comp (rotMap a)).differentiableAt)]
    simp only [add_apply, smul_apply, smul_eq_mul, v, d]
    rw [(test.comp (rotMap a)).fderiv]
    simp only [comp_apply]
    ring
  have hcol (b a : LiftLabel X n) :
      liftBasisDeriv b (fun r => C (ambientConfig r) b a) q = d b a :=
    liftBasisDeriv_trace b _ (hC b a) q
  rw [show (fun x => liftGenerator (pinDiv U (fun r => C (ambientConfig r)) q) x (q x)) =
    (fun x => liftGenerator (pinDiv U (fun r => C (ambientConfig r)) q) x (u x)) from rfl,
    generator_linear_test]
  simp only [pinDiv, liftDiv, hcol, hderiv]
  change (∑ a, ((∑ b, (C u b a * s b - d b a)) +
    (∑ b, ∑ c, C u b c * pinComm (pinBasis b) (pinBasis c) a) / 2) * v a) =
    ∑ b, ((∑ a, C u b a * v a) * s b -
      ∑ a, (d b a * v a + C u b a * test (rotMap a (rotMap b u))))
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [show (∑ a, (∑ b, ∑ c, C u b c * pinComm (pinBasis b) (pinBasis c) a) /
      2 * v a) = -(∑ b, ∑ c, C u b c * test (rotMap c (rotMap b u))) from
    bracket_pair (C u) hskew u test]
  simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => C u b a * s b * v a),
    Finset.sum_comm (f := fun a b => d b a * v a)]
  have h : ∑ b, ∑ a, C u b a * s b * v a =
      ∑ b, ∑ a, C u b a * v a * s b := by
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h]
  ring

end
end SigmaModel.PinTensorResidual

