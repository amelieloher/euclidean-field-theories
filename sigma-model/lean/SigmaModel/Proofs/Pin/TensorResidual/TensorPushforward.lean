module

public import SigmaModel.Proofs.Pin.TensorResidual.ChartGeometry
public import SigmaModel.Proofs.Pin.TensorResidual.RotationContraction
public import SigmaModel.Proofs.Pin.TensorResidual.CoordinateDivergence
public import SigmaModel.Proofs.Lift.Uncut.WordGerm
public import SigmaModel.Proofs.Lift.Growth.WordBounds

/-! Pointwise divergence of a tensor in the parent chart (PinTensorResidual,
L4485–L4493). The clipped readout supplies a smooth extension of the tensor. -/

public section

open scoped Matrix RealInnerProductSpace Topology
open ContinuousLinearMap Filter Matrix
namespace SigmaModel.PinTensorResidual

open Bg LiftPushforward
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

private abbrev Q := fun z => ambientConfig (D.read V z)

omit [Fintype Y] [DecidableEq X] in
private theorem read_site_deriv (S : ChartScale D) (z v : Coords X n) (x : X) :
    fderiv ℝ (fun y => (D.read V y x : Amb n)) z v = fderiv ℝ (Q D V) z v x := by
  let P := (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n)
  have h := P.hasFDerivAt.comp z ((read_smooth D V S).differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun F : Coords X n →L[ℝ] Amb n => F v) h.fderiv

omit [Fintype X] [Fintype Y] [DecidableEq X] in
private theorem plane_coord_inner (a : RotPlane n) (q u : Amb n) :
    liftPlaneCoord a (spinGenerator q u) = inner ℝ (planeGenerator a q) u := by
  simp [liftPlaneCoord, spinMatrix, spinGenerator, planeGenerator,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    inner_sub_left, real_inner_smul_left, real_inner_comm q]
  ring

/-- An ambiently smooth extension of the coefficients of the chart differential. -/
private def B (u : X → Amb n) (a : LiftLabel X n) (i : X × Fin n) : ℝ :=
  inner ℝ (planeGenerator a.2 (u a.1))
    (fderiv ℝ (Q D V) (coordMap D V u) (Pi.single i 1) a.1)

omit [Fintype Y] in
private theorem B_smooth (S : ChartScale D) (a : LiftLabel X n) (i : X × Fin n) :
    ContDiff ℝ (⊤ : ENat) (fun u => B D V u a i) := by
  let P := (ContinuousLinearMap.proj a.1 : (X → Amb n) →L[ℝ] Amb n)
  let L := ContinuousLinearMap.apply ℝ (X → Amb n) (Pi.single i 1 : Coords X n)
  have hread : ContDiff ℝ (⊤ : ENat) (fun u => fderiv ℝ (Q D V) (coordMap D V u)) :=
    ((read_smooth D V S).fderiv_right (by simp)).comp (coordMap D V).contDiff
  exact ((planeGenerator a.2).contDiff.comp P.contDiff).inner ℝ
    (P.contDiff.comp (L.contDiff.comp hread))

omit [Fintype Y] in
private theorem B_contract (S : ChartScale D) (q : Config X n)
    (hread : D.read V (D.coordinates q V) = q)
    (i : X × Fin n) (test : (X → Amb n) →L[ℝ] ℝ) :
    ∑ a, B D V (ambientConfig q) a i * test (rotMap a (ambientConfig q)) =
      coordDeriv i (fun z => test (Q D V z)) (D.coordinates q V) := by
  let u := ambientConfig q
  let z := D.coordinates q V
  let v := fderiv ℝ (Q D V) z (Pi.single i 1)
  have hv (x : X) : inner ℝ (q x : Amb n) (v x) = 0 := by
    have h := read_deriv_tangent D V S z (Pi.single i 1) x
    rwa [hread] at h
  have hB a : B D V u a i = inner ℝ (planeGenerator a.2 (q a.1)) (v a.1) := by
    rfl
  change ∑ a, B D V u a i * test (rotMap a u) = _
  simp_rw [hB]
  rw [← generator_linear_test]
  have he : (fun x => liftGenerator
      (fun a => inner ℝ (planeGenerator a.2 (q a.1)) (v a.1)) x (u x)) = v := by
    funext x
    simp only [liftGenerator, _root_.sum_apply, _root_.smul_apply]
    exact horizontal_reconstruct (q x) (v x) (hv x)
  rw [he]
  unfold coordDeriv
  have h := test.hasFDerivAt.comp z
    ((read_smooth D V S).differentiable (by simp) z).hasFDerivAt
  exact (congrArg (fun L : Coords X n →L[ℝ] ℝ => L (Pi.single i 1)) h.fderiv).symm

private def tensor (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (u : X → Amb n) : Matrix (LiftLabel X n) (LiftLabel X n) ℝ :=
  Matrix.of fun b a => ∑ i, ∑ j,
    B D V u b i * C (coordMap D V u) i j * B D V u a j

omit [Fintype Y] in
private theorem tensor_smooth (S : ChartScale D)
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (hC : ∀ i j, ContDiff ℝ (⊤ : ENat) (fun z => C z i j)) (b a : LiftLabel X n) :
    ContDiff ℝ (⊤ : ENat) (fun u => tensor D V C u b a) := by
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact ((B_smooth D V S b i).mul ((hC i j).comp (coordMap D V).contDiff)).mul
    (B_smooth D V S a j)

omit [Fintype Y] in
private theorem tensor_skew (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (hC : ∀ z i j, C z i j = -C z j i) (u : X → Amb n) (b a : LiftLabel X n) :
    tensor D V C u b a = -tensor D V C u a b := by
  unfold tensor
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hC _ i j]
  ring

private def contractGrad (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (f : Coords X n → ℝ) (z : Coords X n) : Coords X n :=
  fun i => ∑ j, C z i j * coordDeriv j f z

omit [Fintype Y] in
private theorem contractGrad_smooth
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (hC : ∀ i j, ContDiff ℝ (⊤ : ENat) (fun z => C z i j))
    (f : Coords X n → ℝ) (hf : ContDiff ℝ (⊤ : ENat) f) :
    ContDiff ℝ (⊤ : ENat) (contractGrad C f) := by
  apply contDiff_pi.mpr
  intro i
  refine ContDiff.sum fun j _ => (hC i j).mul ?_
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

omit [Fintype Y] in
private theorem contractGrad_invariant
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (hC : ∀ z, C (D.tangent V *ᵥ z) = C z)
    (f : Coords X n → ℝ) (hf : Differentiable ℝ f)
    (hfp : ∀ z, f (D.tangent V *ᵥ z) = f z) (z : Coords X n) :
    contractGrad C f (D.tangent V *ᵥ z) = contractGrad C f z := by
  funext i
  simp only [contractGrad, hC, coordDeriv,
    fderiv_projected_arg (D.tangent V) (tangent_idem D V) hf hfp z]

omit [Fintype Y] in
private def contractField
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (hC : ∀ i j, ContDiff ℝ (⊤ : ENat) (fun z => C z i j))
    (hCp : ∀ z, C (D.tangent V *ᵥ z) = C z)
    (f : Coords X n → ℝ) (hf : ContDiff ℝ (⊤ : ENat) f)
    (hfp : ∀ z, f (D.tangent V *ᵥ z) = f z) : ParentField D V where
  val z := D.tangent V *ᵥ contractGrad C f z
  smooth := (D.tangent V).mulVecLin.toContinuousLinearMap.contDiff.comp
    (contractGrad_smooth C hC f hf)
  arg_projected z := by
    rw [contractGrad_invariant D V C hCp f (hf.differentiable (by simp)) hfp z]
  value_projected z := by rw [Matrix.mulVec_mulVec, tangent_idem D V]

omit [Fintype Y] in
private theorem tensor_contract (S : ChartScale D)
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (q : Config X n) (hread : D.read V (D.coordinates q V) = q)
    (test : (X → Amb n) →L[ℝ] ℝ) (b : LiftLabel X n) :
    ∑ a, tensor D V C (ambientConfig q) b a * test (rotMap a (ambientConfig q)) =
      inner ℝ (planeGenerator b.2 (q b.1))
      (fderiv ℝ (Q D V) (D.coordinates q V)
        (contractGrad C (fun z => test (Q D V z)) (D.coordinates q V)) b.1) := by
  let z := D.coordinates q V
  let u := ambientConfig q
  let f := fun z => test (Q D V z)
  have hsum : ∑ a, tensor D V C u b a * test (rotMap a u) =
      ∑ i, B D V u b i * contractGrad C f z i := by
    simp only [tensor, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    change B D V u b i * (∑ j, C z i j * ∑ a, B D V u a j * test (rotMap a u)) =
      B D V u b i * contractGrad C f z i
    simp_rw [show ∀ j, ∑ a, B D V u a j * test (rotMap a u) = coordDeriv j f z from
      fun j => B_contract D V S q hread j test]
    rfl
  rw [hsum]
  let w := contractGrad C f z
  have hw : w = ∑ i, w i • (Pi.single i 1 : Coords X n) := by
    ext i
    simp [Pi.single_apply]
  change (∑ i, B D V u b i * w i) = inner ℝ (planeGenerator b.2 (q b.1))
    (fderiv ℝ (Q D V) z w b.1)
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, inner_sum,
    real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  unfold B
  rw [← coordinates_eq]
  change inner ℝ (planeGenerator b.2 (q b.1))
    (fderiv ℝ (Q D V) z (Pi.single i 1) b.1) * w i = _
  ring

/-- The open-chart tensor written in the rotation basis. -/
@[expose] def pushTensor (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (q : Config X n) : Matrix (LiftLabel X n) (LiftLabel X n) ℝ :=
  let z := D.coordinates q V
  let A := Matrix.of fun (a : LiftLabel X n) i =>
    liftPlaneCoord a.2 (spinGenerator (q a.1)
      (fderiv ℝ (fun w => D.openRead V w a.1) z (Pi.single i 1)))
  liftTensor A (C z)

omit [Fintype Y] in
private theorem pushTensor_eq (S : ChartScale D)
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (q : Config X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) (D.coordinates q V) x‖ < scale D ^ 60) :
    pushTensor D V C q = tensor D V C (ambientConfig q) := by
  ext b a
  simp only [pushTensor, liftTensor, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul, tensor]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [plane_coord_inner, B, ← coordinates_eq, ambientConfig]
  rw [← read_fderiv_eq_open D V S _ hz b.1, ← read_fderiv_eq_open D V S _ hz a.1,
    read_site_deriv D V S, read_site_deriv D V S]

omit [Fintype Y] [DecidableEq X] in
private theorem good_near (q : Config X n)
    (hh : ∀ x, 0 < inner ℝ (pole D V x : Amb n) (q x : Amb n))
    (hz : ∀ x, ‖spinChartProject (pole D V x) (D.coordinates q V) x‖ < scale D ^ 60) :
    ∀ᶠ r in 𝓝 q,
      (∀ x, 0 < inner ℝ (pole D V x : Amb n) (r x : Amb n)) ∧
      ∀ x, ‖spinChartProject (pole D V x) (D.coordinates r V) x‖ < scale D ^ 60 := by
  have hc : Continuous (fun r : Config X n => ambientConfig r) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have h₁ (x : X) : Continuous (fun r : Config X n =>
      inner ℝ (pole D V x : Amb n) (r x : Amb n)) :=
    continuous_const.inner ((continuous_apply x).comp hc)
  have h₂ (x : X) : Continuous (fun r : Config X n =>
      ‖spinChartProject (pole D V x) (D.coordinates r V) x‖) := by
    simp_rw [coordinates_eq, chartProject_eq]
    exact ((SpinOutput.project (pole D V x)).continuous.comp
      ((LiftFlatScore.siteVector x).continuous.comp ((coordMap D V).continuous.comp hc))).norm
  filter_upwards [Filter.eventually_all.mpr fun x =>
    continuousAt_const.eventually_lt (h₁ x).continuousAt (hh x),
    Filter.eventually_all.mpr fun x =>
    (h₂ x).continuousAt.eventually_lt continuousAt_const (hz x)] with r h₁' h₂'
  exact ⟨h₁', h₂'⟩

omit [Fintype Y] [DecidableEq X] in
private theorem chart_readback (S : ChartScale D) (q : Config X n)
    (hh : ∀ x, 0 < inner ℝ (pole D V x : Amb n) (q x : Amb n))
    (hz : ∀ x, ‖spinChartProject (pole D V x) (D.coordinates q V) x‖ < scale D ^ 60) :
    D.read V (D.coordinates q V) = q := by
  funext x
  apply Subtype.ext
  rw [read_open_eq D V S _ (fun x => (hz x).le), coordinates_graph D V S q x (hh x)]

omit [Fintype Y] in
private theorem pinDiv_local_congr (U : Config X n → ℝ)
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (S : ChartScale D) (q : Config X n)
    (hh : ∀ x, 0 < inner ℝ (pole D V x : Amb n) (q x : Amb n))
    (hz : ∀ x, ‖spinChartProject (pole D V x) (D.coordinates q V) x‖ < scale D ^ 60) :
    pinDiv U (pushTensor D V C) q =
      pinDiv U (fun r => tensor D V C (ambientConfig r)) q := by
  funext a
  have he (b : LiftLabel X n) :
      liftBasisDeriv b (fun r => pushTensor D V C r b a) q =
        liftBasisDeriv b (fun r => tensor D V C (ambientConfig r) b a) q := by
    unfold liftBasisDeriv
    refine LiftUncutSmoothProof.local_ambient_word [(b.1, planeGenerator b.2)] (by
      simpa [LocWord.IsUnit] using LiftGrowth.plane_unit b.2) q
      (fun u => tensor D V C u b a) (fun r => pushTensor D V C r b a) ?_
    filter_upwards [good_near D V q hh hz] with r hr
    rw [pushTensor_eq D V S C r hr.2]
  simp only [pinDiv, liftDiv, pushTensor_eq D V S C q hz, he]

omit [Fintype Y] in
private theorem tensor_contract_correction (S : ChartScale D)
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (hC : ∀ i j, ContDiff ℝ (⊤ : ENat) (fun z => C z i j))
    (hCp : ∀ z, C (D.tangent V *ᵥ z) = C z)
    (test : (X → Amb n) →L[ℝ] ℝ) (q : Config X n)
    (hh : ∀ x, 0 < inner ℝ (pole D V x : Amb n) (q x : Amb n))
    (hz : ∀ x, ‖spinChartProject (pole D V x) (D.coordinates q V) x‖ < scale D ^ 60)
    (b : LiftLabel X n) :
    let f := fun z => test (Q D V z)
    let w := contractField D V C hC hCp f (test.contDiff.comp (read_smooth D V S))
      (fun z => congrArg (fun q => test (ambientConfig q)) (read_projected D V z))
    ∑ a, tensor D V C (ambientConfig q) b a * test (rotMap a (ambientConfig q)) =
      -correction D V w q b := by
  intro f w
  rw [tensor_contract D V S C q (chart_readback D V S q hh hz) test]
  simp only [correction, plane_coord_inner, inner_neg_right, neg_neg]
  rw [← read_fderiv_eq_open D V S _ hz,
    read_site_deriv D V S]
  change _ = inner ℝ (planeGenerator b.2 (q b.1))
    (fderiv ℝ (Q D V) (D.coordinates q V)
      (D.tangent V *ᵥ contractGrad C f (D.coordinates q V)) b.1)
  rw [read_deriv_projected D V S]

omit [Fintype X] [Fintype Y] [DecidableEq X] in
private theorem basis_neg (b : LiftLabel X n) (f : Config X n → ℝ) (q : Config X n) :
    liftBasisDeriv b (fun r => -f r) q = -liftBasisDeriv b f q := by
  unfold liftBasisDeriv locWordDeriv
  change iteratedFDeriv ℝ 1 _ _ _ = -iteratedFDeriv ℝ 1 _ _ _
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, fderiv_fun_neg, _root_.neg_apply]

/-- The pointwise tensor divergence in the open chart, tested against a linear
ambient functional. The scalar chart divergence includes the area Jacobian. -/
theorem tensor_divergence (S : ChartScale D)
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (hC : ∀ i j, ContDiff ℝ (⊤ : ENat) (fun z => C z i j))
    (hCp : ∀ z, C (D.tangent V *ᵥ z) = C z)
    (hskew : ∀ z i j, C z i j = -C z j i)
    (z : Coords X n) (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (hTz : D.tangent V *ᵥ z = z)
    (hH : (D.precision V)ᵀ = D.precision V)
    (hW : DifferentiableAt ℝ (D.perturbation V) z)
    (U : (X → Amb n) → ℝ) (hU : Differentiable ℝ U)
    (htrace : ∀ q, U (ambientConfig q) = D.action q + D.cost q V)
    (test : (X → Amb n) →L[ℝ] ℝ) :
    let q := D.read V z
    let score := fun y i => (D.precision V *ᵥ y) i + D.drift V i +
      coordDeriv i (D.perturbation V) y
    D.tangent V *ᵥ score z = score z →
    test (fun x => liftGenerator (pinDiv (fun r => D.action r + D.cost r V)
      (pushTensor D V C) q) x (q x)) =
        ∑ j, coordDivTwo score (fun y i j => C y i j) z j *
          coordDeriv j (fun y => test (ambientConfig (D.read V y))) z := by
  intro q score hscore
  let action := fun r => D.action r + D.cost r V
  let f := fun z => test (Q D V z)
  have hf : ContDiff ℝ (⊤ : ENat) f := test.contDiff.comp (read_smooth D V S)
  have hfp (z : Coords X n) : f (D.tangent V *ᵥ z) = f z :=
    congrArg (fun q => test (ambientConfig q)) (read_projected D V z)
  let w := contractField D V C hC hCp f hf hfp
  have hh := read_height_pos D V S z (fun x => (hz x).le)
  have hqz : D.coordinates q V = z := by rw [coordinates_read D V S z (fun x => (hz x).le), hTz]
  have hzq : ∀ x, ‖spinChartProject (pole D V x) (D.coordinates q V) x‖ < scale D ^ 60 := by
    simpa only [hqz] using hz
  rw [pinDiv_local_congr D V action C S q hh hzq,
    rotation_div_contract action (tensor D V C) q test
      (fun a b => (tensor_smooth D V S C hC a b).differentiable (by simp))
      (tensor_skew D V C hskew _)]
  let G (u : X → Amb n) (b : LiftLabel X n) :=
    ∑ a, tensor D V C u b a * test (rotMap a u)
  have he (r : Config X n)
      (hr : (∀ x, 0 < inner ℝ (pole D V x : Amb n) (r x : Amb n)) ∧
        ∀ x, ‖spinChartProject (pole D V x) (D.coordinates r V) x‖ < scale D ^ 60)
      (b : LiftLabel X n) : G (ambientConfig r) b = -correction D V w r b :=
    tensor_contract_correction D V S C hC hCp test r hr.1 hr.2 b
  have hder (b : LiftLabel X n) :
      liftBasisDeriv b (fun r => G (ambientConfig r) b) q =
        -liftBasisDeriv b (fun r => correction D V w r b) q := by
    have h := LiftUncutSmoothProof.local_ambient_word [(b.1, planeGenerator b.2)] (by
      simpa [LocWord.IsUnit] using LiftGrowth.plane_unit b.2) q
      (fun u => -G u b) (fun r => correction D V w r b) (by
        filter_upwards [good_near D V q hh hzq] with r hr
        rw [he r hr b, neg_neg])
    change liftBasisDeriv b (fun r => correction D V w r b) q =
      liftBasisDeriv b (fun r => -G (ambientConfig r) b) q at h
    rw [basis_neg] at h
    linarith
  have hcontract : liftDiv action (fun r b => G (ambientConfig r) b) q =
      -liftDiv action (correction D V w) q := by
    unfold liftDiv
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    change G (ambientConfig q) b * liftBasisDeriv b action q -
      liftBasisDeriv b (fun r => G (ambientConfig r) b) q = _
    rw [he q ⟨hh,hzq⟩ b, hder]
    ring
  change liftDiv action (fun r b => G (ambientConfig r) b) q = _
  rw [hcontract, correction_divergence D V S w z hz hH hW U hU htrace, neg_neg]
  have hwval : w.val = (fun y => D.tangent V *ᵥ contractGrad C f y) := rfl
  rw [hwval]
  have hdiv := div_project_value (D.tangent V) (tangent_symm D V)
    score (contractGrad C f) z hscore hTz
    ((contractGrad_smooth C hC f hf).differentiable (by simp) z)
    (contractGrad_invariant D V C hCp f (hf.differentiable (by simp)) hfp)
  have hpair := div_gradient_contract score (fun y i j => C y i j) f z
    (fun i j => (hC i j).differentiable (by simp) z) (hskew z)
    (hf.contDiffAt.of_le (by simp))
  convert hdiv.trans hpair using 1
  unfold score
  congr 1
  funext y i
  congr 2

end
end SigmaModel.PinTensorResidual
