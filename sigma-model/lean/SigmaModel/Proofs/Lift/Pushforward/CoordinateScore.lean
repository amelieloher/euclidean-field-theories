module

public import SigmaModel.Proofs.Lift.Pushforward.RotationDivergence
public import SigmaModel.Proofs.Lift.Pushforward.Precision

/-! The coordinate score in the graph chart includes its area Jacobian, L3877 and L4050. -/

public section

open scoped Matrix RealInnerProductSpace Topology
open Filter ContinuousLinearMap Matrix
namespace SigmaModel.LiftPushforward

open Bg Classical
open LiftFlatScore (siteVector)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem fderiv_sum_coord (W : (I → ℝ) → ℝ) (z v : I → ℝ) :
    fderiv ℝ W z v = ∑ i, coordDeriv i W z * v i := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : I → ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp [coordDeriv, mul_comm]

omit [DecidableEq I] in
private theorem quadratic_line_deriv (H : Matrix I I ℝ) (hH : Hᵀ = H)
    (d z v : I → ℝ) :
    HasDerivAt (fun t : ℝ => spinChartQuadratic H (-d) (z + t • v))
      (∑ i, ((H *ᵥ z) i + d i) * v i) 0 := by
  have h (i : I) : HasDerivAt (fun t : ℝ => z i + t * v i) (v i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v i) |>.const_add (z i)
  have hquad := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      ((h i).mul_const (H i j)).mul (h j)).div_const 2
  have hd := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (h i).mul_const (d i)
  have he := hquad.add hd
  convert he using 1
  · funext t
    simp [spinChartQuadratic, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, sub_neg_eq_add, smul_eq_mul]
  · simp only [zero_mul, add_zero]
    have hsym i j : H i j = H j i := (congrFun (congrFun hH j) i)
    simp only [Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.sum_mul, add_mul]
    have hsum : ∑ i, ∑ j, z i * H i j * v j = ∑ i, ∑ j, H i j * z j * v i := by
      rw [Finset.sum_comm]
      congr 1
      funext i
      congr 1
      funext j
      rw [hsym j i]
      ring
    have hsum' : ∑ i, ∑ j, v i * H i j * z j = ∑ i, ∑ j, H i j * z j * v i := by
      congr 1
      funext i
      congr 1
      funext j
      ring
    rw [hsum, hsum']
    simp_rw [mul_comm (v _) (d _)]
    ring

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

omit [Fintype X] [Fintype Y] in
private theorem open_norm (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60) (x : X) :
    |noise D| * ‖spinChartProject (pole D V x) z x‖ < 1 := by
  rw [abs_of_pos S.noise_pos]
  exact (mul_le_mul_of_nonneg_left (hz x).le S.noise_pos.le).trans_lt (by linarith [S.small])

omit [Fintype Y] in
private theorem chart_near (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60) :
    ∀ᶠ y in 𝓝 z, ∀ x, ‖spinChartProject (pole D V x) y x‖ ≤ scale D ^ 60 := by
  apply Filter.eventually_all.mpr
  intro x
  have hc : Continuous (fun y : Coords X n => ‖spinChartProject (pole D V x) y x‖) := by
    simp_rw [chartProject_eq]
    exact ((SpinOutput.project (pole D V x)).continuous.comp (siteVector x).continuous).norm
  exact (hc.continuousAt.eventually_lt continuousAt_const (hz x)).mono fun _ h => h.le

omit [Fintype Y] in
private theorem chart_line_deriv (S : ChartScale D) (z v : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (hv : D.tangent V *ᵥ v = v) :
    HasDerivAt (fun t : ℝ => fun x => D.openRead V (z + t • v) x)
      (fun x => noise D • horizontal (pole D V x) (D.read V z x) (siteVector x v)) 0 := by
  apply hasDerivAt_pi.mpr
  intro x
  have hd := (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
  have hd' : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by simpa using hd
  have h₀ := openRead_deriv D V z x (open_norm D V S z hz x)
  have h₁ := (show HasFDerivAt _ _ (z + (0 : ℝ) • v) from by simpa using h₀)
    |>.comp_hasDerivAt 0 hd'
  have hvt : inner ℝ (pole D V x : Amb n) (siteVector x v) = 0 := by
    rw [← hv, projection_site]
    exact ambientProj_inner _ _
  have h₂ := graph_deriv_horizontal D V z v (D.read V z) x
    (read_open_eq D V S z (fun x => (hz x).le) x) (open_norm D V S z hz x) hvt
  rw [(openRead_deriv D V z x (open_norm D V S z hz x)).fderiv] at h₂
  simpa only [Function.comp_def, h₂] using h₁

omit [Fintype Y] in
private theorem area_line_deriv (S : ChartScale D) (z v : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (hv : D.tangent V *ᵥ v = v) (x : X) :
    HasDerivAt (fun t : ℝ =>
      Real.log (1 - noise D ^ 2 * ‖spinChartProject (pole D V x) (z + t • v) x‖ ^ 2) / 2)
      (-(noise D) * inner ℝ (D.read V z x : Amb n) (siteVector x v) /
        inner ℝ (pole D V x : Amb n) (D.read V z x : Amb n) ^ 2) 0 := by
  let e := pole D V x
  let q := D.read V z x
  let t₀ := spinChartProject e z x
  let u := siteVector x v
  have hvt : inner ℝ (e : Amb n) u = 0 := by
    dsimp [u]
    rw [← hv, projection_site]
    exact ambientProj_inner _ _
  have hp : 0 < 1 - noise D ^ 2 * ‖t₀‖ ^ 2 := by
    have h := open_norm D V S z hz x
    rw [abs_of_pos S.noise_pos] at h
    rw [← mul_pow]
    nlinarith [mul_nonneg S.noise_pos.le (norm_nonneg t₀)]
  let P := (SpinOutput.project e).comp (siteVector x)
  have hlin : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
  have hproj := P.hasFDerivAt.comp_hasDerivAt 0 hlin
  have hproj' : HasDerivAt (fun t : ℝ => spinChartProject e (z + t • v) x) (P v) 0 := by
    apply hproj.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t => chartProject_eq D V (z+t•v) x
  have hnorm := hproj'.norm_sq
  have hr := (hnorm.const_mul (noise D ^ 2)).const_sub 1
  have hr' : HasDerivAt (fun t : ℝ =>
      1 - noise D ^ 2 * ‖spinChartProject e (z+t•v) x‖ ^ 2)
      (-(noise D ^ 2 * (2 * inner ℝ t₀ (P v)))) 0 := by
    simpa [t₀] using hr
  have hl := (hr'.log (by simpa [t₀] using hp.ne')).div_const 2
  have hq : (q : Amb n) = D.openRead V z x := read_open_eq D V S z (fun x => (hz x).le) x
  have hh : inner ℝ (e : Amb n) (q : Amb n) ^ 2 =
      1 - noise D ^ 2 * ‖t₀‖ ^ 2 := by
    rw [hq, openRead_height, LiftFlatScore.height]
    exact Real.sq_sqrt hp.le
  have hi : inner ℝ (q : Amb n) u = noise D * inner ℝ (t₀ : Amb n) u := by
    rw [hq, openRead_graph, LiftFlatScore.graphPoint]
    change inner ℝ (LiftFlatScore.height (noise D) (t₀ : Amb n) • (e : Amb n) +
      noise D • (t₀ : Amb n)) u = _
    simp [inner_add_left, real_inner_smul_left, hvt]
  have hPv : (P v : Amb n) = u := ambientProj_eq_self _ hvt
  convert hl using 1
  rw [hi, hh]
  simp only [zero_smul, add_zero]
  rw [Submodule.coe_inner, hPv]
  change _ = -(noise D ^ 2 * (2 * inner ℝ (t₀ : Amb n) u)) /
    (1 - noise D ^ 2 * ‖t₀‖ ^ 2) / 2
  ring

private theorem quad_proj_deriv (z v : Coords X n) (hv : D.tangent V *ᵥ v = v)
    (hH : (D.precision V)ᵀ = D.precision V) :
    HasDerivAt (fun t : ℝ => spinChartQuadratic (D.precision V) (-D.drift V)
      (D.tangent V *ᵥ (z + t • v)))
      (∑ i, ((D.precision V *ᵥ z) i + D.drift V i) * v i) 0 := by
  have hd := quadratic_line_deriv (D.precision V) hH (D.drift V) (D.tangent V *ᵥ z) v
  have he : D.precision V *ᵥ (D.tangent V *ᵥ z) =
      D.tangent V *ᵥ (D.precision V *ᵥ z) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (precision_commutes D V).eq]
  have hdot : (D.tangent V *ᵥ (D.precision V *ᵥ z)) ⬝ᵥ v =
      (D.precision V *ᵥ z) ⬝ᵥ v := by
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, tangent_symm D V, hv,
      dotProduct_comm]
  convert hd using 1
  · funext t
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv]
  · rw [he]
    simp only [add_mul, Finset.sum_add_distrib]
    exact congrArg (fun r : ℝ => r + ∑ i, D.drift V i * v i) hdot.symm

/-- In the clipping plateau, the coordinate score contracts against a tangent
velocity as the spin action derivative plus the area derivative. -/
theorem coordinate_score (S : ChartScale D) (z v : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (hv : D.tangent V *ᵥ v = v) (hH : (D.precision V)ᵀ = D.precision V)
    (hW : DifferentiableAt ℝ (D.perturbation V) z)
    (U : (X → Amb n) → ℝ) (hU : Differentiable ℝ U)
    (htrace : ∀ q, U (ambientConfig q) = D.action q + D.cost q V) :
    let q := D.read V z
    (∑ i, ((D.precision V *ᵥ z) i + D.drift V i +
      coordDeriv i (D.perturbation V) z) * v i) =
      fderiv ℝ U (ambientConfig q) (fun x => noise D •
        horizontal (pole D V x) (q x) (siteVector x v)) -
        ∑ x, noise D * inner ℝ (q x : Amb n) (siteVector x v) /
          inner ℝ (pole D V x : Amb n) (q x : Amb n) ^ 2 := by
  let q := D.read V z
  let γ (t : ℝ) (x : X) := D.openRead V (z+t•v) x
  let u (x : X) := noise D • horizontal (pole D V x) (q x) (siteVector x v)
  have hγ : HasDerivAt γ u 0 := chart_line_deriv D V S z v hz hv
  have hγ₀ : γ 0 = ambientConfig q := by
    funext x
    change D.openRead V (z + (0 : ℝ) • v) x = (q x : Amb n)
    rw [zero_smul, add_zero]
    exact (read_open_eq D V S z (fun x => (hz x).le) x).symm
  have hU' := (hU (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hγ₀] at hU'
  have ha := HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) =>
    area_line_deriv D V S z v hz hv x
  have hquad := quad_proj_deriv D V z v hv hH
  have hall := (hU'.add ha).sub hquad
  have hlin : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
  have hlin0 : z + (0 : ℝ) • v = z := by simp
  have hW' := ((show DifferentiableAt ℝ (D.perturbation V) (z + (0 : ℝ) • v) from
    by rw [hlin0]; exact hW).hasFDerivAt).comp_hasDerivAt 0 hlin
  rw [hlin0] at hW'
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x,
      ‖spinChartProject (pole D V x) (z + t • v) x‖ ≤ scale D ^ 60 := by
    have hcont := hlin.continuousAt
    change Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 (z + (0 : ℝ) • v)) at hcont
    rw [hlin0] at hcont
    exact hcont.eventually (chart_near D V z hz)
  have he := hall.congr_of_eventuallyEq (f₁ := fun t => D.perturbation V (z+t•v)) (by
    filter_upwards [hnear] with t ht
    have hclip (x : X) : D.clip V (z+t•v) x =
        (spinChartProject (pole D V x) (z+t•v) x : Amb n) := by
      unfold LiftChart.clip
      rw [(SpinOutput.clip_properties _ (pow_pos (zero_lt_one.trans S.log_pos) 3)).2.2]
      simpa [← pow_mul] using ht x
    have hc : (fun i : X × Fin n => D.clip V (z+t•v) i.1 i.2) =
        D.tangent V *ᵥ (z+t•v) := by
      funext ⟨x,j⟩
      rw [hclip, LiftUncut.tangent_mulVec]
      rfl
    have hread : γ t = ambientConfig (D.read V (z+t•v)) := by
      funext x
      exact (read_open_eq D V S _ ht x).symm
    unfold LiftChart.perturbation
    dsimp only
    rw [hc]
    simp [hclip, Function.comp_def, hread, htrace])
  have hder := he.unique hW'
  rw [fderiv_sum_coord] at hder
  change _ = fderiv ℝ U (ambientConfig q) u - _
  simp only [add_mul, Finset.sum_add_distrib]
  simp only [neg_mul, neg_div, Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib] at hder
  linarith

/-- Pushforward of a negative tangent coordinate field to the rotations of the spins.
The negative coordinate divergence uses the full chart score. -/
theorem correction_divergence (S : ChartScale D) (w : ParentField D V) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (hH : (D.precision V)ᵀ = D.precision V)
    (hW : DifferentiableAt ℝ (D.perturbation V) z)
    (U : (X → Amb n) → ℝ) (hU : Differentiable ℝ U)
    (htrace : ∀ q, U (ambientConfig q) = D.action q + D.cost q V) :
    liftDiv (fun q => D.action q + D.cost q V) (correction D V w) (D.read V z) =
      -coordDiv (fun y i => (D.precision V *ᵥ y) i + D.drift V i +
        coordDeriv i (D.perturbation V) y) w.val z := by
  let q := D.read V z
  have hh := read_height_pos D V S z (fun x => (hz x).le)
  have hcoord := coordinates_read D V S z (fun x => (hz x).le)
  have hscore := coordinate_score D V S z (w.val z) hz (w.value_projected z) hH hW U hU htrace
  have hact := correction_action_sum D V w S q hh U hU
  have hdiv := correction_deriv_sum D V w S q hh
  have htrace' : (fun q => D.action q + D.cost q V) = fun q => U (ambientConfig q) :=
    funext fun q => (htrace q).symm
  have hd : (∑ i, coordDeriv i (fun y => w.val y i) (D.tangent V *ᵥ z)) =
      ∑ i, coordDeriv i (fun y => w.val y i) z := by
    simp only [Fintype.sum_prod_type, ← siteDifferential_trace D V w]
    simp only [siteDifferential, field_deriv_projected D V w]
  dsimp only at hact hdiv hscore
  rw [hcoord, w.arg_projected z] at hact
  rw [hcoord, w.arg_projected z, hd] at hdiv
  unfold liftDiv coordDiv
  rw [htrace', Finset.sum_sub_distrib, hact, hdiv, Finset.sum_sub_distrib]
  linarith

end
end SigmaModel.LiftPushforward
