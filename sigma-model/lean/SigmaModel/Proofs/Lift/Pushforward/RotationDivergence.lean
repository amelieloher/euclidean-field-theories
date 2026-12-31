module

public import SigmaModel.Proofs.Lift.Pushforward.ParentChart
public import SigmaModel.Proofs.Tools.History.RotationDerivative

/-! Divergence of a parent-chart field in the rotation basis (L4050). -/

public section

open scoped Matrix RealInnerProductSpace Topology
open Filter ContinuousLinearMap
namespace SigmaModel.LiftPushforward

open Bg Classical
open LiftFlatScore (siteVector)

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

/-- A smooth field on the parent coordinates that ignores and has zero components
in their normal directions. -/
structure ParentField where
  val : Coords X n → Coords X n
  smooth : ContDiff ℝ (⊤ : ENat) val
  arg_projected : ∀ z, val (D.tangent V *ᵥ z) = val z
  value_projected : ∀ z, D.tangent V *ᵥ val z = val z

variable (w : ParentField D V)

omit [Fintype Y] in
theorem field_tangent (z : Coords X n) (x : X) :
    inner ℝ (pole D V x : Amb n) (siteVector x (w.val z)) = 0 := by
  rw [← w.value_projected z, projection_site]
  exact ambientProj_inner _ _

omit [Fintype Y] in
theorem field_deriv_projected (z : Coords X n) :
    fderiv ℝ w.val (D.tangent V *ᵥ z) = fderiv ℝ w.val z := by
  let T := D.tangent V
  let b := T *ᵥ z - z
  have he : ∀ y, w.val (y + b) = w.val y := by
    intro y
    rw [← w.arg_projected (y + b), ← w.arg_projected y]
    simp [b, T, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, tangent_idem]
  have hz : z + b = T *ᵥ z := by dsimp [b]; abel
  have hd := ((w.smooth.differentiable (by simp) (z+b)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).add_const b))
  have hd' := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (he y).symm)
  simpa [hz] using hd'.unique (w.smooth.differentiable (by simp) z).hasFDerivAt

/-- Insert a vector at a single site into the full coordinate array. -/
@[expose] def siteEmbed (x : X) : Amb n →L[ℝ] Coords X n :=
  ContinuousLinearMap.pi fun i =>
    if i.1 = x then EuclideanSpace.proj i.2 else 0

omit [Fintype X] [Fintype Y] in
private theorem coordMap_single (x : X) (v : Amb n) :
    coordMap D V (Function.update (fun _ => 0) x v) =
      (noise D)⁻¹ • siteEmbed x (ambientProj (pole D V x) v) := by
  classical
  funext ⟨y,j⟩
  by_cases h : y = x
  · subst y
    simp [coordMap, siteEmbed]
  · simp [coordMap, siteEmbed, h]

omit [Fintype X] in
private theorem siteEmbed_axis (x : X) (j : Fin n) :
    siteEmbed x (EuclideanSpace.single j 1 : Amb n) = Pi.single (x,j) 1 := by
  classical
  funext ⟨y,k⟩
  by_cases h : y = x <;> simp [siteEmbed, h, Pi.single_apply, Prod.mk.injEq]

/-- The diagonal block of the coordinate differential at a site. -/
@[expose] def siteDifferential (z : Coords X n) (x : X) : Amb n →L[ℝ] Amb n :=
  (siteVector x).comp ((fderiv ℝ w.val z).comp (siteEmbed x))

omit [Fintype Y] in
private theorem siteDifferential_tangent (z : Coords X n) (x : X) (v : Amb n) :
    inner ℝ (pole D V x : Amb n) (siteDifferential D V w z x v) = 0 := by
  let L := (innerSL ℝ (pole D V x : Amb n)).comp (siteVector x)
  have he : (fun z => L (w.val z)) = fun _ => 0 := funext fun z => field_tangent D V w z x
  have hd := L.hasFDerivAt.comp z (w.smooth.differentiable (by simp) z).hasFDerivAt
  change HasFDerivAt (fun z => L (w.val z)) _ z at hd
  rw [he] at hd
  have h := congrArg (fun T : Coords X n →L[ℝ] ℝ => T (siteEmbed x v))
    (hd.unique (hasFDerivAt_const (0 : ℝ) z))
  exact h

omit [Fintype Y] in
theorem siteDifferential_trace (z : Coords X n) (x : X) :
    (∑ j : Fin n, siteDifferential D V w z x (EuclideanSpace.single j 1) j) =
      ∑ j : Fin n, coordDeriv (x,j) (fun y => w.val y (x,j)) z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [siteDifferential, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    siteEmbed_axis, LiftFlatScore.siteVector_apply, coordDeriv]
  have hd := (ContinuousLinearMap.proj (x,j) : Coords X n →L[ℝ] ℝ).hasFDerivAt.comp z
    (w.smooth.differentiable (by simp) z).hasFDerivAt
  change HasFDerivAt (fun y => w.val y (x,j)) _ z at hd
  rw [hd.fderiv]
  rfl

/-- The horizontal negative pushforward of a coordinate field. -/
@[expose] def correction (q : Config X n) (a : LiftLabel X n) : ℝ :=
  let z := D.coordinates q V
  let u := -(fderiv ℝ (fun y => D.openRead V y a.1) z (w.val z))
  liftPlaneCoord a.2 (spinGenerator (q a.1) u)

private theorem planeCoord_inner (a : RotPlane n) (q u : Amb n) :
    liftPlaneCoord a (spinGenerator q u) = inner ℝ (planeGenerator a q) u := by
  simp [liftPlaneCoord, spinMatrix, spinGenerator, planeGenerator,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    inner_sub_left, real_inner_smul_left, real_inner_comm q]
  ring

omit [Fintype Y] in
theorem correction_horizontal (S : ChartScale D) (q : Config X n) (a : LiftLabel X n)
    (h : 0 < inner ℝ (pole D V a.1 : Amb n) (q a.1 : Amb n)) :
    correction D V w q a = -(noise D) * inner ℝ (planeGenerator a.2 (q a.1))
      (horizontal (pole D V a.1) (q a.1) (siteVector a.1 (w.val (D.coordinates q V)))) := by
  simp only [correction, planeCoord_inner, inner_neg_right]
  rw [graph_deriv_horizontal D V _ _ q a.1 (coordinates_graph D V S q a.1 h).symm
    (coordinates_open D V S q a.1 h) (field_tangent D V w _ _), real_inner_smul_right]
  ring

omit [Fintype Y] in
private theorem correction_deriv (S : ChartScale D) (q : Config X n) (a : LiftLabel X n)
    (h : 0 < inner ℝ (pole D V a.1 : Amb n) (q a.1 : Amb n)) :
    let e := pole D V a.1
    let p := q a.1
    let z := D.coordinates q V
    let v := siteVector a.1 (w.val z)
    let R := planeGenerator a.2
    let u := horizontal e p v
    let M := siteDifferential D V w z a.1
    liftBasisDeriv a (fun q' => correction D V w q' a) q =
      -(noise D) * (inner ℝ (R (R p)) u + inner ℝ (R p)
        (horizontal e p ((noise D)⁻¹ • M (ambientProj e (R p)))) -
        inner ℝ (R p) u / inner ℝ (e : Amb n) (p : Amb n) * inner ℝ (R p) (e : Amb n)) := by
  classical
  let e := pole D V a.1
  let p := q a.1
  let z := D.coordinates q V
  let v := siteVector a.1 (w.val z)
  let R := planeGenerator a.2
  let M := siteDifferential D V w z a.1
  let r := LocFreeMoment.rotateSite a.1 R (Harmonics.plane_skew a.2)
  let γ (t : ℝ) := ambientConfig (r t q)
  have hγ0 : γ 0 = ambientConfig q := congrArg ambientConfig
    (LocFreeMoment.rotateSite_zero a.1 R _ q)
  have hγ := LocFreeMoment.hasDerivAt_ambientRotate a.1 R (Harmonics.plane_skew a.2) q
  change HasDerivAt γ (Function.update (fun _ => 0) a.1 (R p)) 0 at hγ
  have hp := (ContinuousLinearMap.proj a.1 : (X → Amb n) →L[ℝ] Amb n).hasFDerivAt
    (x := γ 0) |>.comp_hasDerivAt 0 hγ
  have hp' : HasDerivAt (fun t => γ t a.1) (R p) 0 := by
    simpa [Function.comp_def] using hp
  let L := (siteVector a.1).comp (fderiv ℝ w.val z)
  have hz : coordMap D V (γ 0) = z := by rw [hγ0, ← coordinates_eq]
  have hη := (siteVector a.1).hasFDerivAt.comp_hasDerivAt 0
    (((w.smooth.differentiable (by simp) (coordMap D V (γ 0))).hasFDerivAt).comp_hasDerivAt 0
      ((coordMap D V).hasFDerivAt.comp_hasDerivAt 0 hγ))
  have hη' : HasDerivAt (fun t => siteVector a.1 (w.val (coordMap D V (γ t))))
      ((noise D)⁻¹ • M (ambientProj e (R p))) 0 := by
    rw [hz, coordMap_single D V] at hη
    simpa [M, siteDifferential, e, Function.comp_def] using hη
  have hc := horizontal_coeff_hasDerivAt e p a.2 v
    ((noise D)⁻¹ • M (ambientProj e (R p))) h.ne'
    (by rw [hγ0]; rfl) (by rw [hz]) hp' hη'
  have hc' := hc.const_mul (-(noise D))
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < inner ℝ (e : Amb n) (γ t a.1) := by
    have hi := (hasDerivAt_const (0 : ℝ) (e : Amb n)).inner ℝ hp'
    exact continuousAt_const.eventually_lt hi.continuousAt (by rw [hγ0]; exact h)
  apply LocFreeMoment.locWordDeriv_eq_of_hasDeriv a.1 R (Harmonics.plane_skew a.2)
  apply hc'.congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  rw [correction_horizontal D V w S _ a ht, coordinates_eq, horizontal_apply]
  rfl

omit [Fintype Y] in
theorem correction_deriv_sum (S : ChartScale D) (q : Config X n)
    (h : ∀ x, 0 < inner ℝ (pole D V x : Amb n) (q x : Amb n)) :
    let z := D.coordinates q V
    (∑ a, liftBasisDeriv a (fun q' => correction D V w q' a) q) =
      -(∑ i, coordDeriv i (fun y => w.val y i) z) -
        ∑ x, noise D * inner ℝ (q x : Amb n) (siteVector x (w.val z)) /
          inner ℝ (pole D V x : Amb n) (q x : Amb n) ^ 2 := by
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [correction_deriv D V w S q _ (h _)]
  simp only [← Finset.mul_sum]
  simp_rw [horizontal_slope_sum (pole D V _) (q _) (noise D) _
    (field_tangent D V w _ _) (h _).ne' _ (siteDifferential_tangent D V w _ _),
    siteDifferential_trace D V w]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  field_simp [S.noise_pos.ne']
  ring

omit [Fintype Y] in
private theorem rotation_deriv_ambient (U : (X → Amb n) → ℝ)
    (hU : Differentiable ℝ U) (q : Config X n) (a : LiftLabel X n) :
    liftBasisDeriv a (fun q' => U (ambientConfig q')) q =
      fderiv ℝ U (ambientConfig q) (ContinuousLinearMap.single ℝ (fun _ : X => Amb n)
        a.1 (planeGenerator a.2 (q a.1))) := by
  rw [Tools.liftBasisDeriv_eq_rotDeriv a hU q]
  rfl

omit [Fintype Y] in
theorem correction_action_sum (S : ChartScale D) (q : Config X n)
    (h : ∀ x, 0 < inner ℝ (pole D V x : Amb n) (q x : Amb n))
    (U : (X → Amb n) → ℝ) (hU : Differentiable ℝ U) :
    let z := D.coordinates q V
    (∑ a, correction D V w q a * liftBasisDeriv a (fun q' => U (ambientConfig q')) q) =
      -(fderiv ℝ U (ambientConfig q) (fun x => noise D •
        horizontal (pole D V x) (q x) (siteVector x (w.val z)))) := by
  let z := D.coordinates q V
  let u (x : X) := horizontal (pole D V x) (q x) (siteVector x (w.val z))
  let L := fderiv ℝ U (ambientConfig q)
  change (∑ a, correction D V w q a *
    liftBasisDeriv a (fun q' => U (ambientConfig q')) q) = -(L (fun x => noise D • u x))
  have hu : (∑ x : X, ContinuousLinearMap.single ℝ (fun _ : X => Amb n) x
      (noise D • u x)) = fun x => noise D • u x := by
    funext x
    simp [ContinuousLinearMap.single_apply, Finset.sum_apply, Pi.single_apply, smul_ite]
  rw [← hu, map_sum, ← Finset.sum_neg_distrib, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [correction_horizontal D V w S q _ (h _), rotation_deriv_ambient U hU q]
  change (∑ a : RotPlane n, -(noise D) * inner ℝ (planeGenerator a (q x)) (u x) *
    L (ContinuousLinearMap.single ℝ (fun _ : X => Amb n) x (planeGenerator a (q x)))) = _
  let K := L.comp (ContinuousLinearMap.single ℝ (fun _ : X => Amb n) x)
  change (∑ a : RotPlane n, -(noise D) * inner ℝ (planeGenerator a (q x)) (u x) *
    K (planeGenerator a (q x))) = -K (noise D • u x)
  calc
    _ = -(noise D) * K (∑ a : RotPlane n,
        inner ℝ (planeGenerator a (q x)) (u x) • planeGenerator a (q x)) := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [map_smul, smul_eq_mul, mul_assoc]
    _ = _ := by
      rw [horizontal_reconstruct (q x) (u x) (horizontal_tangent _ _ (h x).ne' _),
        map_smul, smul_eq_mul]
      ring

end
end SigmaModel.LiftPushforward
