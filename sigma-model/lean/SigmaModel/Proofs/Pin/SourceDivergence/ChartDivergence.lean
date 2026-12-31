module

public import SigmaModel.Proofs.Lift.Pushforward.CoordinateScore
public import SigmaModel.Statements.Pin.Auxiliary

/-! PinSourceDivergence, L4436–L4445. One rotation in the parent chart,
including the derivative of the area term. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg LiftPushforward LiftFlatScore
open scoped RealInnerProductSpace Matrix Topology

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

theorem horizontal_proj_inverse (e q : Sph n) (u : Amb n)
    (hu : inner ℝ (q : Amb n) u = 0)
    (h : inner ℝ (e : Amb n) (q : Amb n) ≠ 0) :
    horizontal e q (ambientProj e u) = u := by
  rw [horizontal_apply, ambientProj_apply, spinProj, inner_sub_right, real_inner_smul_right,
    hu, zero_sub]
  rw [show inner ℝ (q : Amb n) (e : Amb n) = inner ℝ (e : Amb n) (q : Amb n) from
    real_inner_comm _ _]
  have he : -(inner ℝ (e : Amb n) u * inner ℝ (e : Amb n) (q : Amb n)) /
      inner ℝ (e : Amb n) (q : Amb n) = -inner ℝ (e : Amb n) u := by
    rw [neg_div, mul_div_cancel_right₀ _ h]
  rw [he, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- The parent-coordinate velocity obtained by projecting one site rotation. -/
def chartRotation [DecidableEq X] (a : LiftLabel X n) (z : Coords X n) : Coords X n :=
  coordMap D V (siteGenerator a.1 (planeGenerator a.2) (ambientConfig (D.read V z)))

omit [Fintype Y] in
theorem chartRotation_tangent [DecidableEq X] (a : LiftLabel X n) (z : Coords X n) :
    D.tangent V *ᵥ chartRotation D V a z = chartRotation D V a z :=
  coordMap_projected D V _

omit [Fintype Y] in
theorem chartRotation_site [DecidableEq X] (a : LiftLabel X n) (z : Coords X n) (x : X) :
    siteVector x (chartRotation D V a z) =
      (noise D)⁻¹ • ambientProj (pole D V x)
        (siteGenerator a.1 (planeGenerator a.2) (ambientConfig (D.read V z)) x) :=
  coordMap_site D V _ x

omit [Fintype Y] in
theorem chartRotation_push [DecidableEq X] (S : ChartScale D) (a : LiftLabel X n)
    (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ ≤ scale D ^ 60) (x : X) :
    noise D • horizontal (pole D V x) (D.read V z x)
        (siteVector x (chartRotation D V a z)) =
      siteGenerator a.1 (planeGenerator a.2) (ambientConfig (D.read V z)) x := by
  let q := D.read V z
  let u := siteGenerator a.1 (planeGenerator a.2) (ambientConfig q) x
  rw [chartRotation_site, map_smul, smul_smul, mul_inv_cancel₀ S.noise_pos.ne', one_smul]
  apply horizontal_proj_inverse
  · by_cases h : x = a.1
    · subst x
      change inner ℝ (q a.1 : Amb n) u = 0
      have he : u = planeGenerator a.2 (q a.1) := by simp [u, siteGenerator, ambientConfig]
      rw [he]
      have hs := Harmonics.plane_skew a.2 (q a.1 : Amb n) (q a.1 : Amb n)
      rw [real_inner_comm] at hs
      linarith
    · simp [siteGenerator, h]
  · exact (read_height_pos D V S z hz x).ne'

/-- Differentiation of the quadratic action against a coordinate axis. -/
theorem quadratic_coordDeriv {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hH : Hᵀ = H) (d z : I → ℝ) (i : I) :
    coordDeriv i (fun y => (∑ a, y a * (H *ᵥ y) a) / 2 + ∑ a, d a * y a) z =
      (H *ᵥ z) i + d i := by
  let v : I → ℝ := Pi.single i 1
  have h (a : I) : HasDerivAt (fun t : ℝ => z a + t * v a) (v a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v a) |>.const_add (z a)
  have hquad := (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
      ((h a).mul_const (H a b)).mul (h b)).div_const 2
  have hd := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => (h a).const_mul (d a)
  have hsym (a b : I) : H a b = H b a := congrFun (congrFun hH b) a
  let F := fun y : I → ℝ => (∑ a, y a * (H *ᵥ y) a) / 2 + ∑ a, d a * y a
  have hf : Differentiable ℝ F := by
    unfold F Matrix.mulVec dotProduct
    fun_prop
  have hlin : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
  have hc := (hf (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hlin
  simp only [zero_smul, add_zero] at hc
  have he : HasDerivAt (fun t : ℝ => F (z + t • v)) ((H *ᵥ z) i + d i) 0 := by
    convert hquad.add hd using 1
    · funext t
      simp [F, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
    · simp only [zero_mul, add_zero]
      simp only [Finset.sum_add_distrib, v, Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [hsym _ i, mul_comm (z _)]
      have hs : (∑ a, ∑ b, if a = i then H a b * z b else 0) = ∑ b, H i b * z b := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro a _ ha
          simp [ha]
        · simp
      rw [hs]
      ring
  exact he.unique hc |>.symm

/-- Trace of the projected skew rotation in graph coordinates. The trace is
exactly the contraction with the logarithmic graph-area derivative. -/
theorem projected_rotation_trace (e q : Sph n) (A : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) :
    (∑ j : Fin n, ambientProj e (A (horizontal e q
      (ambientProj e (EuclideanSpace.single j 1)))) j) =
      inner ℝ (e : Amb n) (A q) / inner ℝ (e : Amb n) (q : Amb n) := by
  have hzero (j : Fin n) :
      ambientProj e (A (ambientProj e (EuclideanSpace.single j 1))) j = 0 := by
    let v := ambientProj e (EuclideanSpace.single j 1)
    have he : inner ℝ (ambientProj e (A v)) (EuclideanSpace.single j 1) =
        (ambientProj e (A v)) j := by
      rw [EuclideanSpace.inner_single_right]
      simp
    change (ambientProj e (A v)) j = 0
    rw [← he, ambientProj_symm]
    change inner ℝ (A v) v = 0
    have hs := hA v v
    have heq : inner ℝ (A v) v = inner ℝ v (A v) := real_inner_comm _ _
    linarith
  simp only [horizontal_apply, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, hzero, zero_sub, Finset.sum_neg_distrib]
  have hae : ambientProj e (A e) = A e := by
    apply ambientProj_eq_self
    have hs := hA (e : Amb n) (e : Amb n)
    have heq : inner ℝ (A (e : Amb n)) (e : Amb n) =
        inner ℝ (e : Amb n) (A e) := real_inner_comm _ _
    linarith
  rw [hae]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have he : (∑ j : Fin n, inner ℝ (q : Amb n)
      (ambientProj e (EuclideanSpace.single j 1)) * (A e) j) =
      inner ℝ (q : Amb n) (A e) := by
    simp_rw [← ambientProj_symm, EuclideanSpace.inner_single_right]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    have h' : inner ℝ (ambientProj e (q : Amb n)) (A e) =
        inner ℝ (q : Amb n) (A e) := by rw [ambientProj_symm, hae]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      star_trivial, starRingEnd_apply, one_mul, mul_comm] using h'
  rw [he, ← neg_div]
  congr 1
  have hs := hA (e : Amb n) (q : Amb n)
  have heq : inner ℝ (q : Amb n) (A e) = inner ℝ (A e) (q : Amb n) :=
    real_inner_comm _ _
  linarith

open Filter

omit [Fintype Y] in
private theorem read_plateau (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60) :
    ∀ᶠ y in 𝓝 z, ∀ x, (D.read V y x : Amb n) = D.openRead V y x := by
  have hp (x : X) : Continuous (fun y : Coords X n =>
      ‖spinChartProject (pole D V x) y x‖) := by
    simp_rw [chartProject_eq]
    exact ((SpinOutput.project (pole D V x)).continuous.comp (siteVector x).continuous).norm
  filter_upwards [Filter.eventually_all.mpr (fun x =>
    (hp x).continuousAt.eventually_lt continuousAt_const (hz x))] with y hy
  exact read_open_eq D V S y (fun x => (hy x).le)

private theorem axis_site [DecidableEq X] (x : X) (j : Fin n) :
    siteVector x (Pi.single (x,j) 1 : Coords X n) = EuclideanSpace.single j 1 := by
  ext k
  simp [siteVector_apply, Pi.single_apply]

omit [Fintype Y] in
private theorem read_axis_deriv [DecidableEq X] (S : ChartScale D)
    (z : Coords X n) (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (x : X) (j : Fin n) :
    fderiv ℝ (fun y => (D.read V y x : Amb n)) z (Pi.single (x,j) 1) =
      noise D • horizontal (pole D V x) (D.read V z x)
        (ambientProj (pole D V x) (EuclideanSpace.single j 1)) := by
  have hnear : (fun y => (D.read V y x : Amb n)) =ᶠ[𝓝 z] (fun y => D.openRead V y x) :=
    (read_plateau D V S z hz).mono fun y hy => hy x
  rw [hnear.fderiv_eq]
  have hsmall : |noise D| * ‖spinChartProject (pole D V x) z x‖ < 1 := by
    rw [abs_of_pos S.noise_pos]
    exact (mul_le_mul_of_nonneg_left (hz x).le S.noise_pos.le).trans_lt (by linarith [S.small])
  let v : Coords X n := Pi.single (x,j) 1
  let w := D.tangent V *ᵥ v
  have hw : inner ℝ (pole D V x : Amb n) (siteVector x w) = 0 := by
    rw [projection_site]
    exact ambientProj_inner _ _
  have hder := graph_deriv_horizontal D V z w (D.read V z) x
    (read_open_eq D V S z (fun x => (hz x).le) x) hsmall hw
  have he : fderiv ℝ (fun y => D.openRead V y x) z v =
      fderiv ℝ (fun y => D.openRead V y x) z w := by
    rw [(openRead_deriv D V z x hsmall).fderiv]
    simp only [ContinuousLinearMap.comp_apply, w, projection_site]
    congr 1
    apply Subtype.ext
    change ambientProj (pole D V x) (siteVector x v) =
      ambientProj (pole D V x) (ambientProj (pole D V x) (siteVector x v))
    exact (ambientProj_idem _ _).symm
  rw [he, hder, projection_site, axis_site]

omit [Fintype Y] in
/-- Trace of the derivative of a basis velocity in the open parent chart. -/
theorem chartRotation_trace [DecidableEq X] (S : ChartScale D)
    (z : Coords X n) (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (a : LiftLabel X n) :
    (∑ i, coordDeriv i (fun y => chartRotation D V a y i) z) =
      inner ℝ (pole D V a.1 : Amb n) (planeGenerator a.2 (D.read V z a.1)) /
        inner ℝ (pole D V a.1 : Amb n) (D.read V z a.1 : Amb n) := by
  have hval (x : X) (j : Fin n) (y : Coords X n) :
      chartRotation D V a y (x,j) =
        if x = a.1 then (noise D)⁻¹ *
          ambientProj (pole D V x) (planeGenerator a.2 (D.read V y x)) j else 0 := by
    have he := congrArg (fun v : Amb n => v j) (chartRotation_site D V a y x)
    rw [siteVector_apply] at he
    rw [he]
    by_cases hx : x = a.1 <;> simp [siteGenerator, hx, ambientConfig, PiLp.smul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a.1]
  · simp_rw [hval, ite_true]
    have hd (j : Fin n) :
        coordDeriv (a.1,j) (fun y => (noise D)⁻¹ *
          ambientProj (pole D V a.1) (planeGenerator a.2 (D.read V y a.1)) j) z =
        ambientProj (pole D V a.1) (planeGenerator a.2 (horizontal (pole D V a.1)
          (D.read V z a.1) (ambientProj (pole D V a.1) (EuclideanSpace.single j 1)))) j := by
      let T := ((EuclideanSpace.proj j).comp (ambientProj (pole D V a.1))).comp
        (planeGenerator a.2)
      have hr : DifferentiableAt ℝ (fun y => (D.read V y a.1 : Amb n)) z := by
        have he : (fun y => (D.read V y a.1 : Amb n)) =ᶠ[𝓝 z] (fun y => D.openRead V y a.1) :=
          (read_plateau D V S z hz).mono fun _ hy => hy _
        refine DifferentiableAt.congr_of_eventuallyEq ?_ he
        have hsmall : |noise D| * ‖spinChartProject (pole D V a.1) z a.1‖ < 1 := by
          rw [abs_of_pos S.noise_pos]
          exact (mul_le_mul_of_nonneg_left (hz a.1).le S.noise_pos.le).trans_lt
            (by linarith [S.small])
        exact (openRead_deriv D V z a.1 hsmall).differentiableAt
      have hc := (T.hasFDerivAt.comp z hr.hasFDerivAt).const_mul (noise D)⁻¹
      change HasFDerivAt (fun y => (noise D)⁻¹ * T (D.read V y a.1)) _ z at hc
      unfold coordDeriv
      rw [show (fun y => (noise D)⁻¹ *
          ambientProj (pole D V a.1) (planeGenerator a.2 (D.read V y a.1)) j) =
            fun y => (noise D)⁻¹ * T (D.read V y a.1) from rfl, hc.fderiv]
      simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
      rw [read_axis_deriv D V S z hz, map_smul, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ S.noise_pos.ne', one_mul]
      rfl
    simp_rw [hd]
    exact projected_rotation_trace _ _ _ (Harmonics.plane_skew a.2)
  · intro x _ hx
    simp_rw [hval, ite_eq_right hx]
    simp [coordDeriv]
  · simp

private theorem coord_deriv_sum {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (z v : I → ℝ) :
    (∑ i, coordDeriv i f z * v i) = fderiv ℝ f z v := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : I → ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  simp [coordDeriv, mul_comm]

omit [Fintype Y] in
theorem read_differentiable (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60) :
    DifferentiableAt ℝ (fun y => ambientConfig (D.read V y)) z := by
  apply differentiableAt_pi.mpr
  intro x
  have hnear : (fun y => (D.read V y x : Amb n)) =ᶠ[𝓝 z] (fun y => D.openRead V y x) :=
    (read_plateau D V S z hz).mono fun _ h => h x
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hnear
  have hsmall : |noise D| * ‖spinChartProject (pole D V x) z x‖ < 1 := by
    rw [abs_of_pos S.noise_pos]
    exact (mul_le_mul_of_nonneg_left (hz x).le S.noise_pos.le).trans_lt
      (by linarith [S.small])
  exact (openRead_deriv D V z x hsmall).differentiableAt

omit [Fintype Y] in
private theorem read_deriv_rotation [DecidableEq X] (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (a : LiftLabel X n) :
    fderiv ℝ (fun y => ambientConfig (D.read V y)) z (chartRotation D V a z) =
      siteGenerator a.1 (planeGenerator a.2) (ambientConfig (D.read V z)) := by
  funext x
  have hr := read_differentiable D V S z hz
  have hnear : (fun y => (D.read V y x : Amb n)) =ᶠ[𝓝 z] (fun y => D.openRead V y x) :=
    (read_plateau D V S z hz).mono fun _ h => h x
  have hd := ((ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n).hasFDerivAt.comp z
    hr.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (D.read V y x : Amb n)) z =
    (ContinuousLinearMap.proj x).comp (fderiv ℝ (fun y => ambientConfig (D.read V y)) z) at hd
  have he := congrArg (fun A : Coords X n →L[ℝ] Amb n => A (chartRotation D V a z)) hd
  rw [hnear.fderiv_eq] at he
  change (fderiv ℝ (fun y => D.openRead V y x) z) (chartRotation D V a z) =
    (fderiv ℝ (fun y => ambientConfig (D.read V y)) z) (chartRotation D V a z) x at he
  rw [← he]
  have hsmall : |noise D| * ‖spinChartProject (pole D V x) z x‖ < 1 := by
    rw [abs_of_pos S.noise_pos]
    exact (mul_le_mul_of_nonneg_left (hz x).le S.noise_pos.le).trans_lt
      (by linarith [S.small])
  have hw : inner ℝ (pole D V x : Amb n) (siteVector x (chartRotation D V a z)) = 0 := by
    rw [← chartRotation_tangent D V a z, projection_site]
    exact ambientProj_inner _ _
  rw [graph_deriv_horizontal D V z _ (D.read V z) x
    (read_open_eq D V S z (fun x => (hz x).le) x) hsmall hw]
  exact chartRotation_push D V S a z (fun x => (hz x).le) x

omit [Fintype Y] in
open Classical in
theorem chartRotation_chain (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (a : LiftLabel X n) (U : (X → Amb n) → ℝ) (hU : Differentiable ℝ U) :
    (∑ i, coordDeriv i (fun y => U (ambientConfig (D.read V y))) z *
      chartRotation D V a z i) =
      liftBasisDeriv a (fun q => U (ambientConfig q)) (D.read V z) := by
  classical
  rw [coord_deriv_sum, Tools.liftBasisDeriv_eq_rotDeriv a hU]
  rw [show (fun y => U (ambientConfig (D.read V y))) =
      U ∘ (fun y => ambientConfig (D.read V y)) from rfl,
    fderiv_comp z (hU _) (read_differentiable D V S z hz)]
  simp only [ContinuousLinearMap.comp_apply, rotDeriv]
  rw [read_deriv_rotation D V S z hz]

open Classical in
/-- Score contraction with a chart rotation, minus its Euclidean derivative trace,
equals the physical rotation score. -/
theorem chartRotation_div (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (a : LiftLabel X n) (hH : (D.precision V)ᵀ = D.precision V)
    (hW : DifferentiableAt ℝ (D.perturbation V) z)
    (U : (X → Amb n) → ℝ) (hU : Differentiable ℝ U)
    (htrace : ∀ q, U (ambientConfig q) = D.action q + D.cost q V) :
    coordDiv (fun y i => (D.precision V *ᵥ y) i + D.drift V i +
      coordDeriv i (D.perturbation V) y) (chartRotation D V a) z =
        liftBasisDeriv a (fun q => D.action q + D.cost q V) (D.read V z) := by
  classical
  let q := D.read V z
  have h := coordinate_score D V S z (chartRotation D V a z) hz
    (chartRotation_tangent D V a z) hH hW U hU htrace
  dsimp only at h
  simp_rw [chartRotation_push D V S a z (fun x => (hz x).le)] at h
  have he : (∑ x, noise D * inner ℝ (q x : Amb n) (siteVector x (chartRotation D V a z)) /
      inner ℝ (pole D V x : Amb n) (q x : Amb n) ^ 2) =
      -(inner ℝ (pole D V a.1 : Amb n) (planeGenerator a.2 (q a.1)) /
        inner ℝ (pole D V a.1 : Amb n) (q a.1 : Amb n)) := by
    rw [Finset.sum_eq_single a.1]
    · rw [chartRotation_site, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ S.noise_pos.ne',
        one_mul]
      have hvel : siteGenerator a.1 (planeGenerator a.2) (ambientConfig q) a.1 =
          planeGenerator a.2 (q a.1) := by simp [siteGenerator, ambientConfig]
      rw [hvel, ambientProj_apply, spinProj, inner_sub_right, real_inner_smul_right]
      have hk := Harmonics.plane_skew a.2 (q a.1 : Amb n) (q a.1 : Amb n)
      have hk' : inner ℝ (q a.1 : Amb n) (planeGenerator a.2 (q a.1)) = 0 := by
        have hsym : inner ℝ (planeGenerator a.2 (q a.1)) (q a.1 : Amb n) =
            inner ℝ (q a.1 : Amb n) (planeGenerator a.2 (q a.1)) := real_inner_comm _ _
        linarith
      rw [hk', zero_sub, show inner ℝ (q a.1 : Amb n) (pole D V a.1 : Amb n) =
        inner ℝ (pole D V a.1 : Amb n) (q a.1 : Amb n) from real_inner_comm _ _]
      field_simp [(read_height_pos D V S z (fun x => (hz x).le) a.1).ne']
    · intro x _ hx
      rw [chartRotation_site]
      simp [siteGenerator, hx]
    · simp
  unfold coordDiv
  rw [Finset.sum_sub_distrib]
  dsimp only
  rw [h, he, chartRotation_trace D V S z hz a]
  have ht : (fun q => D.action q + D.cost q V) = fun q => U (ambientConfig q) :=
    funext fun q => (htrace q).symm
  rw [ht, Tools.liftBasisDeriv_eq_rotDeriv a hU, rotDeriv]
  ring

omit [Fintype Y] in
open Classical in
theorem chartRotation_differentiable (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (a : LiftLabel X n) : DifferentiableAt ℝ (chartRotation D V a) z := by
  exact (coordMap D V).differentiableAt.comp z
    ((siteGenerator a.1 (planeGenerator a.2)).differentiableAt.comp z
      (read_differentiable D V S z hz))

open Classical in
/-- The negative divergence of the chart pullback of a rotation field agrees
with its physical negative divergence, for a smooth coefficient trace. -/
theorem chart_weighted_div (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (hH : (D.precision V)ᵀ = D.precision V)
    (hW : DifferentiableAt ℝ (D.perturbation V) z)
    (U : (X → Amb n) → ℝ) (hU : Differentiable ℝ U)
    (htrace : ∀ q, U (ambientConfig q) = D.action q + D.cost q V)
    (B : LiftLabel X n → (X → Amb n) → ℝ) (hB : ∀ a, Differentiable ℝ (B a)) :
    coordDiv (fun y i => (D.precision V *ᵥ y) i + D.drift V i +
      coordDeriv i (D.perturbation V) y)
      (fun y i => ∑ a, B a (ambientConfig (D.read V y)) * chartRotation D V a y i) z =
        liftDiv (fun q => D.action q + D.cost q V)
          (fun q a => B a (ambientConfig q)) (D.read V z) := by
  classical
  let s := fun y i => (D.precision V *ᵥ y) i + D.drift V i +
    coordDeriv i (D.perturbation V) y
  let b := fun a y => B a (ambientConfig (D.read V y))
  let r := chartRotation D V
  have hb (a : LiftLabel X n) : DifferentiableAt ℝ (b a) z :=
    (hB a _).comp z (read_differentiable D V S z hz)
  have hr (a : LiftLabel X n) (i : LiftChart.Coord X n) :
      DifferentiableAt ℝ (fun y => r a y i) z :=
    (ContinuousLinearMap.proj i : Coords X n →L[ℝ] ℝ).differentiableAt.comp z
      (chartRotation_differentiable D V S z hz a)
  have hprod (a : LiftLabel X n) (i : LiftChart.Coord X n) :
      coordDeriv i (fun y => b a y * r a y i) z =
        coordDeriv i (b a) z * r a z i + b a z * coordDeriv i (fun y => r a y i) z := by
    unfold coordDeriv
    rw [fderiv_fun_mul (hb a) (hr a i)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum (i : LiftChart.Coord X n) :
      coordDeriv i (fun y => ∑ a, b a y * r a y i) z =
        ∑ a, coordDeriv i (fun y => b a y * r a y i) z := by
    unfold coordDeriv
    have h (a : LiftLabel X n) : DifferentiableAt ℝ (fun y => b a y * r a y i) z :=
      (hb a).mul (hr a i)
    rw [fderiv_fun_sum (fun a _ => h a), sum_apply]
  change coordDiv s (fun y i => ∑ a, b a y * r a y i) z = _
  unfold coordDiv
  dsimp only
  simp_rw [hsum, hprod, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  unfold liftDiv
  apply Finset.sum_congr rfl
  intro a _
  have he := chartRotation_div D V S z hz a hH hW U hU htrace
  change coordDiv s (r a) z = _ at he
  have hc := chartRotation_chain D V S z hz a (B a) (hB a)
  change (∑ i, coordDeriv i (b a) z * r a z i) =
    liftBasisDeriv a (fun q => B a (ambientConfig q)) (D.read V z) at hc
  calc
    _ = b a z * coordDiv s (r a) z -
        ∑ i, coordDeriv i (b a) z * r a z i := by
      unfold coordDiv
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [he,hc]

omit [Fintype Y] in
open Classical in
/-- Chart pullback in terms of the individual projected rotation velocities. -/
theorem chartRotation_sum (z : Coords X n) (B : LiftLabel X n → ℝ) (i : LiftChart.Coord X n) :
    (∑ a, B a * chartRotation D V a z i) =
      ((noise D)⁻¹ • spinProj (pole D V i.1 : Amb n)
        (liftGenerator B i.1 (D.read V z i.1)) : Amb n) i.2 := by
  classical
  let q := D.read V z
  have he (a : LiftLabel X n) : chartRotation D V a z i =
      ((noise D)⁻¹ • ambientProj (pole D V i.1)
        (siteGenerator a.1 (planeGenerator a.2) (ambientConfig q) i.1) : Amb n) i.2 := by
    have he := congrArg (fun v : Amb n => v i.2) (chartRotation_site D V a z i.1)
    rw [siteVector_apply] at he
    exact he
  simp_rw [he]
  let T := (noise D)⁻¹ • ((EuclideanSpace.proj i.2).comp (ambientProj (pole D V i.1)))
  change (∑ a, B a * T (siteGenerator a.1 (planeGenerator a.2) (ambientConfig q) i.1)) = _
  have hs : (∑ a, B a • siteGenerator a.1 (planeGenerator a.2) (ambientConfig q) i.1) =
      liftGenerator B i.1 (q i.1) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
    · simp [siteGenerator, liftGenerator, ambientConfig, sum_apply, smul_apply]
    · intro x _ hx
      simp [siteGenerator, Ne.symm hx]
    · simp
  simp_rw [← smul_eq_mul, ← map_smul T]
  rw [← map_sum, hs]
  change (noise D)⁻¹ * ambientProj (pole D V i.1) (liftGenerator B i.1 (q i.1)) i.2 = _
  rw [ambientProj_apply, PiLp.smul_apply, smul_eq_mul]

end

end SigmaModel.PinSourceDivergenceProof

