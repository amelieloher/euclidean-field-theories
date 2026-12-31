module

public import SigmaModel.Statements.Lift.Gaussian
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Vector
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# LiftVectorSeries

The vector finite-series identity of L3933–L3948, with the discrepancy
between the chart score and the Gaussian score.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace SigmaModel
namespace LiftVectorSeries

open Bg Bg.Homotopy

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "Scalar" => (I → ℝ) → ℝ
local notation "Field" => (I → ℝ) → I → ℝ
local notation "Tensor" => (I → ℝ) → I → I → ℝ

private theorem coordDeriv_comm {W : Scalar} (hW : HasPolynomialJets W)
    (a b : I) (z : I → ℝ) :
    coordDeriv a (coordDeriv b W) z = coordDeriv b (coordDeriv a W) z := by
  let L (i : I) : ((I → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have hs : ContDiff ℝ (1 : WithTop ENat) (fderiv ℝ W) :=
    hW.1.fderiv_right (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ W) z := hs.differentiable one_ne_zero z
  have hd (i j : I) : coordDeriv i (coordDeriv j W) z =
      fderiv ℝ (fderiv ℝ W) z (Pi.single i 1) (Pi.single j 1) := by
    change fderiv ℝ (L j ∘ fderiv ℝ W) z (Pi.single i 1) = _
    rw [fderiv_comp z (L j).differentiableAt hdiff, (L j).fderiv]
    rfl
  rw [hd, hd]
  exact hW.1.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private def contract (w F : Field) : Scalar := fun z => ∑ i, w z i * F z i

private def contractTwo (w : Field) (C : Tensor) : Field :=
  fun z j => contract w (fun y i => C y i j) z

private noncomputable def grad (W : Scalar) : Field := fun z i => coordDeriv i W z

private theorem coordDeriv_sum {α : Type*} (s : Finset α) {f : α → Scalar}
    (hf : ∀ a ∈ s, HasPolynomialJets (f a)) (i : I) (z : I → ℝ) :
    coordDeriv i (fun y => ∑ a ∈ s, f a y) z = ∑ a ∈ s, coordDeriv i (f a) z := by
  simp only [coordDeriv, fderiv_fun_sum (fun a ha => (hf a ha).1.differentiable (by simp) z),
    _root_.sum_apply]

private theorem coordDeriv_mul {f g : Scalar} (hf : HasPolynomialJets f)
    (hg : HasPolynomialJets g) (i : I) (z : I → ℝ) :
    coordDeriv i (f * g) z = f z * coordDeriv i g z + g z * coordDeriv i f z := by
  simp only [coordDeriv, fderiv_mul (hf.1.differentiable (by simp) z)
    (hg.1.differentiable (by simp) z), add_apply,
    smul_apply, smul_eq_mul]

omit [DecidableEq I] in
private theorem sum_skew (A : I → I → ℝ) (hA : ∀ a b, A a b = -A b a) :
    (∑ a, ∑ b, A a b) = 0 := by
  have h : (∑ a, ∑ b, A a b) = -(∑ a, ∑ b, A a b) := calc
    _ = ∑ a, ∑ b, A b a := sum_comm
    _ = _ := by
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => hA b a
  linarith

omit [DecidableEq I] in
private theorem contract_contractTwo (w : Field) {C : Tensor}
    (hC : ∀ z a b, C z a b = -C z b a) :
    contract w (contractTwo w C) = 0 := by
  funext z
  simp only [contract, contractTwo, mul_sum, Pi.zero_apply]
  apply sum_skew
  intro a b
  rw [hC z b a]
  ring

/-- The contraction and divergence anticommute by symmetry of the Hessian of W. -/
private theorem div_contractTwo (d : Field) {W : Scalar} (hW : HasPolynomialJets W)
    {C : Tensor} (hC : ∀ a b, HasPolynomialJets (fun z => C z a b))
    (hskew : ∀ z a b, C z a b = -C z b a) :
    coordDiv d (contractTwo (grad W) C) = -contract (grad W) (coordDivTwo d C) := by
  funext z
  have hprod (b a : I) :
      HasPolynomialJets ((coordDeriv b W) * fun y => C y b a) :=
    jets_mul (jets_coordDeriv hW b) (hC b a)
  have hd (a b : I) :
      coordDeriv a (fun y => C y b a) z = -coordDeriv a (fun y => C y a b) z := by
    have he : (fun y => C y b a) = -(fun y => C y a b) := funext fun y => hskew y b a
    rw [he]
    simp only [coordDeriv, fderiv_neg, neg_apply]
  have hh : (∑ a, ∑ b, coordDeriv a (coordDeriv b W) z * C z b a) = 0 := by
    apply sum_skew
    intro a b
    rw [coordDeriv_comm hW a b z, hskew z b a]
    ring
  have hderiv (a : I) :
      coordDeriv a (fun y => ∑ b, coordDeriv b W y * C y b a) z =
        ∑ b, (coordDeriv b W z * coordDeriv a (fun y => C y b a) z +
          C z b a * coordDeriv a (coordDeriv b W) z) := by
    calc
      _ = ∑ b, coordDeriv a (coordDeriv b W * fun y => C y b a) z :=
        coordDeriv_sum univ (fun b _ => hprod b a) a z
      _ = _ := sum_congr rfl fun b _ => coordDeriv_mul (jets_coordDeriv hW b) (hC b a) a z
  simp only [coordDiv, coordDivTwo, contractTwo, contract, grad, Pi.neg_apply]
  simp_rw [hderiv, mul_sum, ← sum_sub_distrib]
  calc
    _ = (∑ a, ∑ b, -(coordDeriv b W z *
        (d z a * C z a b - coordDeriv a (fun y => C y a b) z))) -
        ∑ a, ∑ b, coordDeriv a (coordDeriv b W) z * C z b a := by
      simp only [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hd a b, hskew z b a]
      ring
    _ = _ := by rw [hh, sub_zero, sum_comm]; simp only [sum_neg_distrib]

private def scalarJets : AddSubgroup Scalar where
  carrier := {f | HasPolynomialJets f}
  zero_mem' := jets_const 0
  add_mem' := jets_add
  neg_mem' {f} hf := by
    change HasPolynomialJets (-f)
    have h := jets_sub (jets_const (ι := I) 0) hf
    change HasPolynomialJets ((0 : Scalar) - f) at h
    rwa [zero_sub] at h

private theorem gaussianG0_add (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {f g : Scalar} (hf : HasPolynomialJets f) (hg : HasPolynomialJets g) :
    gaussianG0 P m (f + g) = gaussianG0 P m f + gaussianG0 P m g := by
  funext z i
  have hf' := GaussianAngleDerivative.proof P m z f hP hf i
  have hg' := GaussianAngleDerivative.proof P m z g hP hg i
  simp only [gaussianG0, Pi.add_apply, mul_add]
  simp_rw [integral_add (hf'.2 _).1 (hg'.2 _).1]
  exact integral_add hf'.1 hg'.1

private noncomputable def scalarHomotopy (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef) :
    scalarJets (I := I) →+ Field where
  toFun f := gaussianG0 P m f
  map_zero' := by
    funext z i
    simp [gaussianG0]
  map_add' f g := gaussianG0_add P m hP f.property g.property

omit [DecidableEq I] in
private theorem jets_contract {w F : Field}
    (hw : ∀ i, HasPolynomialJets (fun z => w z i))
    (hF : ∀ i, HasPolynomialJets (fun z => F z i)) : HasPolynomialJets (contract w F) := by
  have h : contract w F = ∑ i, (fun z => w z i) * fun z => F z i := by
    funext z
    simp only [contract, Finset.sum_apply, Pi.mul_apply]
  rw [h]
  exact jets_sum univ fun i _ => jets_mul (hw i) (hF i)

private theorem jets_div {d F : Field}
    (hd : ∀ i, HasPolynomialJets (fun z => d z i))
    (hF : ∀ i, HasPolynomialJets (fun z => F z i)) : HasPolynomialJets (coordDiv d F) := by
  have h : coordDiv d F =
      ∑ i, (((fun z => d z i) * fun z => F z i) - coordDeriv i (fun z => F z i)) := by
    funext z
    simp only [coordDiv, Finset.sum_apply, Pi.sub_apply, Pi.mul_apply]
  rw [h]
  exact jets_sum univ fun i _ => jets_sub (jets_mul (hd i) (hF i)) (jets_coordDeriv (hF i) i)

omit [DecidableEq I] in
private theorem contract_add (w F G : Field) :
    contract w (F + G) = contract w F + contract w G := by
  funext z
  simp only [contract, Pi.add_apply, mul_add, sum_add_distrib]

private noncomputable def scalarStep (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    (W : Scalar) (hW : HasPolynomialJets W) : AddMonoid.End (scalarJets (I := I)) where
  toFun f := ⟨spinInverseStep P m W f, by
    change HasPolynomialJets (-contract (grad W) (gaussianG0 P m f))
    exact scalarJets.neg_mem (jets_contract (jets_coordDeriv hW) (jets_gaussianG0 P m f.property))⟩
  map_zero' := by
    apply Subtype.ext
    funext z
    simp [spinInverseStep, gaussianG0]
  map_add' f g := by
    apply Subtype.ext
    change -contract (grad W) (gaussianG0 P m (↑f + ↑g)) =
      -contract (grad W) (gaussianG0 P m f) + -contract (grad W) (gaussianG0 P m g)
    rw [gaussianG0_add P m hP f.property g.property, contract_add, neg_add]

private theorem scalarStep_pow (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    (W : Scalar) (hW : HasPolynomialJets W) (f : scalarJets (I := I)) (h : ℕ) :
    (↑((scalarStep P m hP W hW ^ h) f) : Scalar) =
      (spinInverseStep P m W)^[h] (↑f : Scalar) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, Function.iterate_succ_apply']
    change spinInverseStep P m W _ = _
    rw [ih]

private theorem gaussianG1_skew (P : Matrix I I ℝ) (m : I → ℝ) (F : Field)
    (z : I → ℝ) (i j : I) : gaussianG1 P m F z i j = -gaussianG1 P m F z j i := by
  unfold gaussianG1
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only
  rw [← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with ζ
  unfold wedgeCoeffs
  ring

private theorem div_neg (d F : Field) : coordDiv d (-F) = -coordDiv d F := by
  funext z
  simp only [coordDiv, coordDeriv, Pi.neg_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hneg : (fun x => -F x i) = -(fun x => F x i) := rfl
  rw [hneg, fderiv_neg, neg_apply]
  ring

private theorem div_score_add (d w F : Field) :
    coordDiv (d + w) F = coordDiv d F + contract w F := by
  funext z
  simp only [coordDiv, contract, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem divTwo_sum {α : Type*} (s : Finset α) (d : Field) {C : α → Tensor}
    (hC : ∀ a ∈ s, ∀ i j, HasPolynomialJets (fun z => C a z i j)) :
    coordDivTwo d (∑ a ∈ s, C a) = ∑ a ∈ s, coordDivTwo d (C a) := by
  funext z j
  simp only [coordDivTwo, coordDiv, Finset.sum_apply]
  simp_rw [coordDeriv_sum s (fun a ha => hC a ha _ j), mul_sum, ← sum_sub_distrib]
  exact sum_comm

omit [DecidableEq I] in
private theorem contract_sub (w F G : Field) :
    contract w (F - G) = contract w F - contract w G := by
  funext z
  simp only [contract, Pi.sub_apply, mul_sub, sum_sub_distrib]

omit [DecidableEq I] in
private theorem jets_chartScore (H : Matrix I I ℝ) (linear : I → ℝ) (i : I) :
    HasPolynomialJets (fun z => (H *ᵥ z + linear) i) := by
  let f (j : I) (z : I → ℝ) := H i j * z j
  have h : (fun z => (H *ᵥ z + linear) i) = (∑ j, f j) + fun _ => linear i := by
    funext z
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, f]
  rw [h]
  exact jets_add (jets_sum univ (fun j _ => jets_mul (jets_const (H i j)) (jets_proj j)))
    (jets_const (linear i))

private noncomputable def vectorError (P : Matrix I I ℝ) (m : I → ℝ) (d F : Field) :
    Field :=
  -contractTwo (d - gaussianScore m P) (gaussianG1 P m F) -
    gaussianG0 P m (contract (d - gaussianScore m P) F)

private theorem jets_vectorError (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {d F : Field} (hd : ∀ i, HasPolynomialJets (fun z => d z i))
    (hF : ∀ i, HasPolynomialJets (fun z => F z i)) (j : I) :
    HasPolynomialJets (fun z => vectorError P m d F z j) := by
  have hw (i : I) : HasPolynomialJets (fun z => (d - gaussianScore m P) z i) :=
    jets_sub (hd i) (jets_score P m i)
  have h1 := (GaussianHomotopyVector.proof P m F hP hF).2.1
  have h2 := jets_contract hw (fun i => h1 i j)
  exact jets_sub (scalarJets.neg_mem h2) (jets_gaussianG0 P m (jets_contract hw hF) j)

private theorem jets_vectorIterate (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {W : Scalar} (hW : HasPolynomialJets W) {F : Field}
    (hF : ∀ i, HasPolynomialJets (fun z => F z i)) (h : ℕ) (j : I) :
    HasPolynomialJets (fun z => ((liftInverseVectorStep P m W)^[h] F) z j) := by
  induction h generalizing j with
  | zero => exact hF j
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    have hj := (GaussianHomotopyVector.proof P m _ hP ih).2.1
    exact scalarJets.neg_mem (jets_contract (jets_coordDeriv hW) (fun i => hj i j))

private theorem vector_homotopy_discrepancy (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {d F : Field} (hd : ∀ i, HasPolynomialJets (fun z => d z i))
    (hF : ∀ i, HasPolynomialJets (fun z => F z i)) :
    coordDivTwo d (gaussianG1 P m F) + gaussianG0 P m (coordDiv d F) =
      F - vectorError P m d F := by
  let g := gaussianScore m P
  let e := d - g
  have hscore : d = g + e := by dsimp [e]; abel
  have hdiv : coordDiv d F = coordDiv g F + contract e F := by
    conv_lhs => rw [hscore]
    exact div_score_add g e F
  have htwo : coordDivTwo d (gaussianG1 P m F) =
      coordDivTwo g (gaussianG1 P m F) + contractTwo e (gaussianG1 P m F) := by
    funext z j
    exact congrFun ((congrArg (fun d => coordDiv d _) hscore).trans
      (div_score_add g e _)) z
  have hh := GaussianHomotopyVector.proof P m F hP hF
  have h : coordDivTwo g (gaussianG1 P m F) + gaussianG0 P m (coordDiv g F) = F :=
    funext fun z => funext fun j => hh.2.2 z j
  have he (i : I) : HasPolynomialJets (fun z => e z i) :=
    jets_sub (hd i) (jets_score P m i)
  rw [hdiv, htwo, gaussianG0_add P m hP hh.1 (jets_contract he hF)]
  change _ = F - (-contractTwo e (gaussianG1 P m F) - gaussianG0 P m (contract e F))
  calc
    _ = (coordDivTwo g (gaussianG1 P m F) + gaussianG0 P m (coordDiv g F)) +
        contractTwo e (gaussianG1 P m F) + gaussianG0 P m (contract e F) := by abel
    _ = _ := by rw [h]; abel

private theorem div_vectorStep (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {W : Scalar} (hW : HasPolynomialJets W) {d F : Field}
    (hd : ∀ i, HasPolynomialJets (fun z => d z i))
    (hF : ∀ i, HasPolynomialJets (fun z => F z i)) :
    coordDiv d (liftInverseVectorStep P m W F) =
      spinInverseStep P m W (coordDiv d F) + contract (grad W) F -
        contract (grad W) (vectorError P m d F) := by
  have h := vector_homotopy_discrepancy P m hP hd hF
  have hh : coordDivTwo d (gaussianG1 P m F) =
      F - vectorError P m d F - gaussianG0 P m (coordDiv d F) := by rw [← h, add_sub_cancel_right]
  change coordDiv d (-contractTwo (grad W) (gaussianG1 P m F)) =
    -contract (grad W) (gaussianG0 P m (coordDiv d F)) + _ - _
  rw [div_neg, div_contractTwo d hW (GaussianHomotopyVector.proof P m F hP hF).2.1
    (gaussianG1_skew P m F), neg_neg, hh, contract_sub, contract_sub]
  abel

private theorem contract_vectorStep (P : Matrix I I ℝ) (m : I → ℝ) (W : Scalar)
    (F : Field) : contract (grad W) (liftInverseVectorStep P m W F) = 0 := by
  change contract (grad W) (-contractTwo (grad W) (gaussianG1 P m F)) = 0
  have hn (G : Field) : contract (grad W) (-G) = -contract (grad W) G := by
    funext z
    simp only [contract, Pi.neg_apply, mul_neg, sum_neg_distrib]
  rw [hn, contract_contractTwo _ (gaussianG1_skew P m F), neg_zero]

private theorem vector_step_residual (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {W : Scalar} {d F : Field} (hd : ∀ i, HasPolynomialJets (fun z => d z i))
    (hF : ∀ i, HasPolynomialJets (fun z => F z i)) :
    F - coordDivTwo (d + grad W) (gaussianG1 P m F) =
      liftInverseVectorStep P m W F + gaussianG0 P m (coordDiv d F) + vectorError P m d F := by
  have h := vector_homotopy_discrepancy P m hP hd hF
  have htwo : coordDivTwo (d + grad W) (gaussianG1 P m F) =
      coordDivTwo d (gaussianG1 P m F) - liftInverseVectorStep P m W F := by
    funext z j
    simpa only [liftInverseVectorStep, Pi.sub_apply, sub_neg_eq_add, Pi.add_apply,
      coordDivTwo, contract, grad] using
      congrFun (div_score_add d (grad W) (fun y i => gaussianG1 P m F y i j)) z
  rw [htwo]
  have hf : F = coordDivTwo d (gaussianG1 P m F) + gaussianG0 P m (coordDiv d F) +
      vectorError P m d F := by rw [h, sub_add_cancel]
  conv_lhs =>
    arg 1
    rw [hf]
  abel

/-- Solve the scalar recurrence and sum its iterates, including the accumulated defects. -/
private theorem sum_of_divergence_recurrence {M : Type*} [AddCommGroup M]
    (T : AddMonoid.End M) (q e : ℕ → M) (a : M)
    (hfirst : q 1 = T (q 0) + a - e 0)
    (hnext : ∀ h, q (h + 2) = T (q (h + 1)) - e (h + 1)) (J : ℕ) :
    ∑ h ∈ range (J + 1), q h =
      (∑ h ∈ range (J + 1), (T ^ h) (q 0 + a)) - (T ^ J) a -
        ∑ h ∈ range J, ∑ k ∈ range (h + 1), (T ^ k) (e (h - k)) := by
  let row (h : ℕ) := ∑ k ∈ range (h + 1), (T ^ k) (e (h - k))
  have hrow (h : ℕ) : row (h + 1) = e (h + 1) + T (row h) := by
    simp only [row, sum_range_succ' (fun k => (T ^ k) (e (h + 1 - k))) (h + 1),
      pow_zero, AddMonoid.End.one_apply, Nat.sub_zero, Nat.add_sub_add_right, map_sum]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun k _ => by rw [pow_succ']; rfl
  have hq (h : ℕ) : q (h + 1) = (T ^ (h + 1)) (q 0) + (T ^ h) a - row h := by
    induction h with
    | zero => simpa [row] using hfirst
    | succ h ih =>
      rw [hnext h, ih, hrow, map_sub, map_add,
        pow_succ' T (h + 1), pow_succ' T h]
      simp only [AddMonoid.End.coe_mul, Function.comp_apply]
      abel
  change _ = _ - _ - ∑ h ∈ range J, row h
  rw [sum_range_succ' q J]
  simp_rw [hq, map_add, sum_sub_distrib, sum_add_distrib]
  rw [sum_range_succ' (fun h => (T ^ h) (q 0)) J,
    sum_range_succ (fun h => (T ^ h) a) J]
  simp only [pow_zero, AddMonoid.End.one_apply]
  abel

private theorem sum_vector_divergences (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {W : Scalar} (hW : HasPolynomialJets W) {d F : Field}
    (hd : ∀ i, HasPolynomialJets (fun z => d z i))
    (hF : ∀ i, HasPolynomialJets (fun z => F z i)) (J : ℕ) :
    let X := fun h => (liftInverseVectorStep P m W)^[h] F
    let T₀ := spinInverseStep P m W
    let E := contract (grad W)
    let r := fun y => ∑ h ∈ range J, ∑ k ∈ range (h + 1),
      (T₀^[k] (E (vectorError P m d (X (h - k))))) y
    ∑ h ∈ range (J + 1), gaussianG0 P m (coordDiv d (X h)) =
      (∑ h ∈ range (J + 1), gaussianG0 P m (T₀^[h] (coordDiv (d + grad W) F))) -
        gaussianG0 P m (T₀^[J] (E F)) - gaussianG0 P m r := by
  intro X T₀ E r
  let T := scalarStep P m hP W hW
  let A := scalarHomotopy P m hP
  have hj h := jets_vectorIterate P m hP hW hF h
  let q (h : ℕ) : scalarJets (I := I) := ⟨coordDiv d (X h), jets_div hd (hj h)⟩
  let a : scalarJets (I := I) := ⟨E F, jets_contract (jets_coordDeriv hW) hF⟩
  let e (h : ℕ) : scalarJets (I := I) :=
    ⟨E (vectorError P m d (X h)),
      jets_contract (jets_coordDeriv hW) (jets_vectorError P m hP hd (hj h))⟩
  have hX (h : ℕ) : X (h + 1) = liftInverseVectorStep P m W (X h) :=
    Function.iterate_succ_apply' (liftInverseVectorStep P m W) h F
  have hq (h : ℕ) : (↑(q (h + 1)) : Scalar) = ↑(T (q h)) + E (X h) - ↑(e h) := by
    change coordDiv d (X (h + 1)) = T₀ (coordDiv d (X h)) + E (X h) - ↑(e h)
    rw [hX]
    exact div_vectorStep P m hP hW hd (hj h)
  have hfirst : q 1 = T (q 0) + a - e 0 := Subtype.ext (hq 0)
  have hnext (h : ℕ) : q (h + 2) = T (q (h + 1)) - e (h + 1) := by
    have hz : E (X (h + 1)) = 0 :=
      (congrArg E (hX h)).trans (contract_vectorStep P m W (X h))
    apply Subtype.ext
    change (↑(q (h + 2)) : Scalar) = ↑(T (q (h + 1))) - ↑(e (h + 1))
    rw [hq (h + 1), hz, add_zero]
  have hbase : (↑(q 0 + a) : Scalar) = coordDiv (d + grad W) F :=
    (div_score_add d (grad W) F).symm
  have hpow (f : scalarJets (I := I)) (h : ℕ) : (↑((T ^ h) f) : Scalar) = T₀^[h] (↑f : Scalar) :=
    scalarStep_pow P m hP W hW f h
  have hr : (↑(∑ h ∈ range J, ∑ k ∈ range (h + 1), (T ^ k) (e (h - k))) : Scalar) = r := by
    let inc := (scalarJets (I := I)).subtype
    change inc _ = r
    simp only [map_sum]
    funext y
    simp only [Finset.sum_apply, r]
    refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
    exact congrFun (hpow (e (h - k)) k) y
  have hh := congrArg A (sum_of_divergence_recurrence T q e a hfirst hnext J)
  rw [map_sub, map_sub, map_sum, map_sum] at hh
  have hfront :
      (∑ h ∈ range (J + 1), A ((T ^ h) (q 0 + a))) =
        ∑ h ∈ range (J + 1), gaussianG0 P m (T₀^[h] (coordDiv (d + grad W) F)) :=
    sum_congr rfl fun h _ => congrArg (gaussianG0 P m)
      ((hpow (q 0 + a) h).trans (congrArg (T₀^[h]) hbase))
  rw [hfront] at hh
  calc
    _ = _ := hh
    _ = _ := by
      change _ - gaussianG0 P m (↑((T ^ J) a)) - gaussianG0 P m (↑_) = _
      rw [hpow, hr]

private theorem sum_vector_residuals (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    (W : Scalar) (hW : HasPolynomialJets W) {d F : Field}
    (hd : ∀ i, HasPolynomialJets (fun z => d z i))
    (hF : ∀ i, HasPolynomialJets (fun z => F z i)) (J : ℕ) :
    let X := fun h => (liftInverseVectorStep P m W)^[h] F
    F - coordDivTwo (d + grad W) (∑ h ∈ range (J + 1), gaussianG1 P m (X h)) =
      X (J + 1) + (∑ h ∈ range (J + 1), gaussianG0 P m (coordDiv d (X h))) +
        ∑ h ∈ range (J + 1), vectorError P m d (X h) := by
  intro X
  have hj h := jets_vectorIterate P m hP hW hF h
  have hX (h : ℕ) : X (h + 1) = liftInverseVectorStep P m W (X h) :=
    Function.iterate_succ_apply' (liftInverseVectorStep P m W) h F
  have hterm (h : ℕ) :
      coordDivTwo (d + grad W) (gaussianG1 P m (X h)) =
        X h - X (h + 1) - gaussianG0 P m (coordDiv d (X h)) - vectorError P m d (X h) := by
    have hv := vector_step_residual (W := W) P m hP hd (hj h)
    change X h - _ = _ at hv
    rw [← hX h] at hv
    calc
      _ = X h - (X h - coordDivTwo (d + grad W) (gaussianG1 P m (X h))) := by abel
      _ = _ := by rw [hv]; abel
  have htel : (∑ h ∈ range (J + 1), (X h - X (h + 1))) = F - X (J + 1) := by
    rw [sum_sub_distrib, sum_range_succ' X J, sum_range_succ (fun h => X (h + 1)) J]
    change _ + F - _ = _
    abel
  rw [divTwo_sum _ _ (fun h _ => (GaussianHomotopyVector.proof P m (X h) hP (hj h)).2.1)]
  simp_rw [hterm]
  rw [sum_sub_distrib, sum_sub_distrib, htel]
  abel

end LiftVectorSeries

open Bg LiftVectorSeries in
theorem LiftVectorSeries.proof : LiftVectorSeries.Stmt := by
  intro I _ _ P H m linear W F J hP _ hW hF
  let d : (I → ℝ) → I → ℝ := fun z => H *ᵥ z + linear
  let X := fun h => (liftInverseVectorStep P m W)^[h] F
  have hd := jets_chartScore H linear
  have hj h := jets_vectorIterate P m hP hW hF h
  have hU : liftInverseVector P m W F J =
      ∑ h ∈ range (J + 1), gaussianG1 P m (X h) := by
    funext z i j
    simp only [liftInverseVector, Finset.sum_apply, X]
  refine ⟨fun i j => ?_, fun z j => ?_⟩
  · have hcoord : (fun z => liftInverseVector P m W F J z i j) =
        ∑ h ∈ range (J + 1), fun z => gaussianG1 P m (X h) z i j := by
      funext z
      rw [hU]
      simp only [Finset.sum_apply]
    rw [hcoord]
    exact Bg.Homotopy.jets_sum (range (J + 1))
      (fun h _ => (GaussianHomotopyVector.proof P m (X h) hP (hj h)).2.1 i j)
  · have hs := sum_vector_residuals P m hP W hW (d := d) hd hF J
    have ht := sum_vector_divergences P m hP hW (d := d) hd hF J
    dsimp only at hs ht
    rw [ht] at hs
    have hh := congrFun (congrFun hs z) j
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at hh
    let T₀ := spinInverseStep P m W
    let E := contract (grad W)
    let ε := vectorError P m d
    let r := fun y => ∑ h ∈ range J, ∑ k ∈ range (h + 1), (T₀^[k] (E (ε (X (h - k))))) y
    change F z j - coordDivTwo (d + grad W) (liftInverseVector P m W F J) z j =
      X (J + 1) z j +
        (∑ h ∈ range (J + 1), gaussianG0 P m (T₀^[h] (coordDiv (d + grad W) F)) z j) -
        gaussianG0 P m (T₀^[J] (E F)) z j +
        (∑ h ∈ range (J + 1), ε (X h) z j) - gaussianG0 P m r z j
    rw [hU]
    linear_combination hh

end SigmaModel
