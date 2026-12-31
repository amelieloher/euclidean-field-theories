module

public import SigmaModel.Proofs.Spin.Divergence.ChartField
public import SigmaModel.Proofs.Spin.Divergence.SphereWeak
public import SigmaModel.Proofs.Loc.FreeMoment.Bayes
public import SigmaModel.Proofs.Lift.Pushforward.RotationDivergence
import SigmaModel.Proofs.Bg.Gauss2.Inverse.Weak

/-!
# Trace of the cutoff field in the graph chart

L3358–L3364. The sphere rotation frame contributes the logarithmic
graph area derivative to the Euclidean trace of the inverse field.
-/

public section

open Filter ContinuousLinearMap
open scoped Matrix RealInnerProductSpace Topology

namespace SigmaModel.SpinDivergence.ChartTransfer

open Bg LiftPushforward LiftFlatScore

noncomputable section

variable {X G : Type} [Fintype X] [Fintype G] {n : ℕ} (D : ChartTransfer X G n)

@[expose] def effective (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (z : X × Fin n → ℝ) (x : X) : Amb n :=
  D.cutoff z • ambientProj D.pole (siteVector x (u z))

omit [Fintype G] in
theorem effective_smooth (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (hu : ContDiff ℝ 1 u)
    (x : X) : ContDiff ℝ 1 (fun z => D.effective u z x) :=
  D.cutoff_smooth.smul ((ambientProj D.pole).contDiff.comp ((siteVector x).contDiff.comp hu))

omit [Fintype G] in
theorem effective_tangent (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (z : X × Fin n → ℝ) (x : X) :
    inner ℝ (D.pole : Amb n) (D.effective u z x) = 0 := by
  simp [effective, real_inner_smul_right, ambientProj_inner]

omit [Fintype G] in
theorem field_label (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (q : Config G n)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n)) (x : X) :
    D.field u (ambientConfig q) (D.label x) =
      D.noise • horizontal D.pole (q (D.label x))
        (D.effective u (D.coords (ambientConfig q)) x) := by
  classical
  rw [D.field_on_sphere, ite_eq_left hpos]
  rw [Finset.sum_eq_single x]
  · by_cases hχ : D.cutoff (D.coords (ambientConfig q)) = 0
    · simp [effective, hχ]
    · rw [D.graph_velocity q hχ hpos]
      simp [effective, smul_smul, mul_comm]
  · intro y hy hne
    exact (hne (D.label.injective (Finset.mem_filter.mp hy).2)).elim
  · intro hx
    exact (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)).elim

omit [Fintype G] in
theorem field_outside (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (x : G) (hx : x ∉ Set.range D.label) (p : G → Amb n) : D.field u p x = 0 := by
  classical
  unfold field
  have he : Finset.univ.filter (fun y => D.label y = x) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro y _ h
    exact hx ⟨y,h⟩
  simp only [he, Finset.sum_empty, smul_zero]

omit [Fintype G] in
theorem field_tangent (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (q : Config G n) (x : G) :
    inner ℝ (q x : Amb n) (D.field u (ambientConfig q) x) = 0 := by
  classical
  by_cases hx : x ∈ Set.range D.label
  · obtain ⟨y,rfl⟩ := hx
    by_cases hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n)
    · rw [D.field_label u q hpos y, real_inner_smul_right, horizontal_tangent _ _
        (hpos y).ne', mul_zero]
    · rw [D.field_on_sphere, ite_eq_right hpos, inner_zero_right]
  · rw [D.field_outside u x hx, inner_zero_right]

open Classical in
omit [Fintype X] [Fintype G] in
private theorem coords_single (x : X) (v : Amb n) :
    D.coords (Pi.single (D.label x) v) =
      D.noise⁻¹ • siteEmbed x (ambientProj D.pole v) := by
  funext ⟨y,j⟩
  by_cases hy : y = x
  · subst y
    simp [coords,siteEmbed]
  · have hne : D.label y ≠ D.label x := fun h => hy (D.label.injective h)
    simp [coords,siteEmbed, hy, hne, Pi.single_eq_of_ne]

open Classical in
omit [Fintype X] in
private theorem siteEmbed_basis (x : X) (j : Fin n) :
    siteEmbed x (EuclideanSpace.single j 1 : Amb n) = Pi.single (x,j) 1 := by
  classical
  funext ⟨y,k⟩
  by_cases h : y = x <;> simp [siteEmbed, h, Pi.single_apply, Prod.mk.injEq]

def effectiveDerivative (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (z : X × Fin n → ℝ) (x : X) : Amb n →L[ℝ] Amb n :=
  (fderiv ℝ (fun z => D.effective u z x) z).comp (siteEmbed x)

omit [Fintype G] in
theorem effectiveDerivative_tangent (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (hu : ContDiff ℝ 1 u) (z : X × Fin n → ℝ) (x : X) (v : Amb n) :
    inner ℝ (D.pole : Amb n) (D.effectiveDerivative u z x v) = 0 := by
  let L := innerSL ℝ (D.pole : Amb n)
  have he : (fun z => L (D.effective u z x)) = fun _ => 0 :=
    funext fun z => D.effective_tangent u z x
  have hd := L.hasFDerivAt.comp z
    (D.effective_smooth u hu x |>.differentiable one_ne_zero z).hasFDerivAt
  change HasFDerivAt (fun z => L (D.effective u z x)) _ z at hd
  rw [he] at hd
  have h := congrArg (fun T : (X × Fin n → ℝ) →L[ℝ] ℝ => T (siteEmbed x v))
    (hd.unique (hasFDerivAt_const (0 : ℝ) z))
  exact h

open Classical in
/-- The rotation slope at a returned site in the positive hemisphere. -/
theorem rotation_coeff_slope
    (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (hu : ContDiff ℝ 1 u)
    (q : Config G n) (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n))
    (x : X) (a : RotPlane n) :
    let p := q (D.label x)
    let z := D.coords (ambientConfig q)
    let v := D.effective u z x
    let M := D.effectiveDerivative u z x
    let R := planeGenerator a
    let U := horizontal D.pole p v
    rotDeriv (D.label x) R (fun w => inner ℝ (R (w (D.label x)))
      (D.field u w (D.label x))) (ambientConfig q) =
      D.noise * (inner ℝ (R (R p)) U +
        inner ℝ (R p) (horizontal D.pole p (D.noise⁻¹ • M (ambientProj D.pole (R p)))) -
        inner ℝ (R p) U / inner ℝ (D.pole : Amb n) (p : Amb n) *
          inner ℝ (R p) (D.pole : Amb n)) := by
  intro p z v M R U
  let y := D.label x
  let q' := LocFreeMoment.rotateSite y R (Harmonics.plane_skew a)
  let γ := fun t : ℝ => ambientConfig (q' t q)
  have hγ0 : γ 0 = ambientConfig q :=
    congrArg ambientConfig (LocFreeMoment.rotateSite_zero y R _ q)
  have hγ := LocFreeMoment.hasDerivAt_ambientRotate y R (Harmonics.plane_skew a) q
  change HasDerivAt γ (Pi.single y (R (q y))) 0 at hγ
  have hp : HasDerivAt (fun t => γ t y) (R p) 0 := by
    simpa only [Function.comp_def, proj_apply, Pi.single_eq_same] using
      (ContinuousLinearMap.proj y : (G → Amb n) →L[ℝ] Amb n).hasFDerivAt.comp_hasDerivAt 0 hγ
  let η := fun t => D.effective u (D.coords (γ t)) x
  have hz : D.coords (γ 0) = z := by rw [hγ0]
  have hη' := ((D.effective_smooth u hu x).differentiable one_ne_zero
    (D.coords (γ 0))).hasFDerivAt.comp_hasDerivAt 0
      (D.coords.hasFDerivAt.comp_hasDerivAt 0 hγ)
  have hη : HasDerivAt η (D.noise⁻¹ • M (ambientProj D.pole (R p))) 0 := by
    rw [hz, show y = D.label x from rfl, D.coords_single] at hη'
    dsimp only [M, effectiveDerivative]
    simpa only [η, Function.comp_def, map_smul, ContinuousLinearMap.comp_apply, p] using hη'
  have hc := (horizontal_coeff_hasDerivAt D.pole p a v
    (D.noise⁻¹ • M (ambientProj D.pole (R p))) (hpos x).ne'
    (show γ 0 y = (p : Amb n) by rw [hγ0]; rfl)
    (show η 0 = v by rw [show η 0 = D.effective u (D.coords (γ 0)) x from rfl, hz])
    hp hη).const_mul D.noise
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ a : X, 0 <
      inner ℝ (D.pole : Amb n) (q' t q (D.label a) : Amb n) := by
    apply Filter.eventually_all.mpr
    intro a
    have hz' : 0 < inner ℝ (D.pole : Amb n) (γ 0 (D.label a)) := by
      rw [hγ0]
      exact hpos a
    exact continuousAt_const.eventually_lt
      ((continuousAt_const.inner ((continuous_apply (D.label a)).continuousAt.comp
        hγ.continuousAt))) hz'
  have hd : HasDerivAt (fun t => inner ℝ (R (γ t y)) (D.field u (γ t) y))
      (D.noise * (inner ℝ (R (R p)) U +
        inner ℝ (R p) (horizontal D.pole p (D.noise⁻¹ • M (ambientProj D.pole (R p)))) -
        inner ℝ (R p) U / inner ℝ (D.pole : Amb n) (p : Amb n) *
          inner ℝ (R p) (D.pole : Amb n))) 0 := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [hnear] with t ht
    change inner ℝ (R (ambientConfig (q' t q) y)) (D.field u (ambientConfig (q' t q)) y) = _
    rw [show y = D.label x from rfl, D.field_label u (q' t q) ht x,
      horizontal_apply, real_inner_smul_right]
    rfl
  let F := fun w : G → Amb n => inner ℝ (R (w y)) (D.field u w y)
  have hF : ContDiff ℝ 1 F := ((R.contDiff.comp (contDiff_apply ℝ _ y)).inner ℝ
    ((contDiff_apply ℝ _ y).comp (D.field_smooth u hu)))
  have hFγ := (hF.differentiable one_ne_zero (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hγ0] at hFγ
  change HasDerivAt (fun t => F (γ t)) _ 0 at hFγ
  exact hFγ.unique hd

open Classical in
omit [Fintype G] in
theorem effective_trace (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (hu : ContDiff ℝ 1 u) (z : X × Fin n → ℝ) (x : X) :
    (∑ j : Fin n, D.effectiveDerivative u z x (EuclideanSpace.single j 1) j) =
      ∑ j : Fin n, coordDeriv (x,j) (fun w => D.effective u w x j) z := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  rw [effectiveDerivative, ContinuousLinearMap.comp_apply, siteEmbed_basis, coordDeriv]
  have hd := (EuclideanSpace.proj j).hasFDerivAt.comp z
    (D.effective_smooth u hu x |>.differentiable one_ne_zero z).hasFDerivAt
  change HasFDerivAt (fun w => D.effective u w x j) _ z at hd
  rw [hd.fderiv]
  rfl

open Classical in
/-- The sum of rotation derivatives of the coefficients is the ordinary
coordinate trace plus the area correction. -/
theorem rotation_trace (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (hu : ContDiff ℝ 1 u) (q : Config G n)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n)) :
    let z := D.coords (ambientConfig q)
    (∑ y : G, ∑ a : RotPlane n, rotDeriv y (planeGenerator a)
      (fun w => inner ℝ (planeGenerator a (w y)) (D.field u w y)) (ambientConfig q)) =
      (∑ i : X × Fin n, coordDeriv i (fun w => D.effective u w i.1 i.2) z) +
      ∑ x : X, D.noise * inner ℝ (q (D.label x) : Amb n) (D.effective u z x) /
        inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n) ^ 2 := by
  intro z
  let f := fun y : G => ∑ a : RotPlane n, rotDeriv y (planeGenerator a)
    (fun w => inner ℝ (planeGenerator a (w y)) (D.field u w y)) (ambientConfig q)
  have hnull (y : G) (hy : y ∉ Set.range D.label) : f y = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have he : (fun w => inner ℝ (planeGenerator a (w y)) (D.field u w y)) =
        (fun _ => (0 : ℝ)) := by
      funext w
      rw [D.field_outside u y hy w, inner_zero_right]
    rw [he]
    simp [rotDeriv]
  have hsum : (∑ y : G, f y) = ∑ x : X, f (D.label x) := by
    rw [← Finset.sum_map Finset.univ D.label]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    apply hnull
    simpa using hy
  have hlocal (x : X) :
      f (D.label x) =
        (∑ j : Fin n, coordDeriv (x,j) (fun w => D.effective u w x j) z) +
        D.noise * inner ℝ (q (D.label x) : Amb n) (D.effective u z x) /
          inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n) ^ 2 := by
    dsimp only [f]
    simp_rw [D.rotation_coeff_slope u hu q hpos x, ← Finset.mul_sum]
    rw [horizontal_slope_sum D.pole (q (D.label x)) D.noise (D.effective u z x)
      (D.effective_tangent u z x) (hpos x).ne' (D.effectiveDerivative u z x)
      (D.effectiveDerivative_tangent u hu z x), D.effective_trace u hu z x]
    field_simp [D.noise_pos.ne']
  change (∑ y, f y) = _
  rw [hsum]
  simp_rw [hlocal, Finset.sum_add_distrib, Fintype.sum_prod_type]

/-- The area part of the negative log density in the auxiliary chart. -/
@[expose] def chartArea (z : X × Fin n → ℝ) : ℝ :=
  (∑ x, Real.log (1 - D.noise ^ 2 * ‖spinChartClip D.σ
    (spinChartProject D.pole z x)‖ ^ 2)) / 2

omit [Fintype G] in
theorem chart_area_height (z : X × Fin n → ℝ) :
    D.chartArea z = ∑ x, Real.log (inner ℝ (D.pole : Amb n)
      (spinChartReadAmbient D.pole D.noise D.σ z x : Amb n)) := by
  have hσ : 0 < D.σ := by linarith [D.sigma_ge]
  rw [chartArea, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  let v := spinChartClip D.σ (spinChartProject D.pole z x)
  have hv : inner ℝ (D.pole : Amb n) (v : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hsmall : D.noise * ‖v‖ < 1 := by
    exact (mul_le_mul_of_nonneg_left
      ((SpinOutput.clip_properties D.pole hσ).2.1 _) D.noise_pos.le).trans_lt
      (D.small.trans_lt (by norm_num))
  have hpos : 0 ≤ 1 - D.noise ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    nlinarith [mul_nonneg D.noise_pos.le (norm_nonneg v)]
  rw [spinChartReadAmbient, (SpinOutput.chart_point_graph D.pole D.noise_pos.le hσ
    (D.small.trans_lt (by norm_num))).1, spinGraphChart]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ‖(D.pole : Amb n)‖ = 1 by simp, one_pow, mul_one]
  change Real.log (1 - D.noise ^ 2 * ‖v‖ ^ 2) / 2 =
    Real.log (Real.sqrt (1 - ‖D.noise • v‖ ^ 2) +
      inner ℝ (D.pole : Amb n) (D.noise • (v : Amb n)))
  rw [real_inner_smul_right, hv, mul_zero, add_zero, norm_smul,
    Real.norm_of_nonneg D.noise_pos.le, mul_pow,
    Real.log_sqrt hpos]

omit [Fintype G] in
theorem chart_area_deriv (q : Config G n)
    (hχ : D.cutoff (D.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n))
    (v : X × Fin n → ℝ) (hv : ∀ x, inner ℝ (D.pole : Amb n) (siteVector x v) = 0) :
    let z := D.coords (ambientConfig q)
    fderiv ℝ D.chartArea z v =
      -(∑ x : X, D.noise * inner ℝ (q (D.label x) : Amb n) (siteVector x v) /
        inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n) ^ 2) := by
  intro z
  have he : D.chartArea = fun w => ∑ x, Real.log (inner ℝ (D.pole : Amb n)
    (spinChartReadAmbient D.pole D.noise D.σ w x : Amb n)) :=
    funext (D.chart_area_height)
  let r := fun x (w : X × Fin n → ℝ) => (spinChartReadAmbient D.pole D.noise D.σ w x : Amb n)
  have hr (x : X) : DifferentiableAt ℝ (r x) z :=
    ((contDiff_pi.mp (SpinOutput.chart_readout_smooth D.pole D.noise_pos.le
      (by linarith [D.sigma_ge]) (D.small.trans_lt (by norm_num)))) x).differentiable
        (by simp) z
  have hq (x : X) : r x z = q (D.label x) :=
    congrArg Subtype.val (D.read_recovers q hχ hpos x)
  have hD (x : X) : HasFDerivAt (fun w => Real.log (inner ℝ (D.pole : Amb n) (r x w)))
      ((inner ℝ (D.pole : Amb n) (r x z))⁻¹ •
        ((innerSL ℝ (D.pole : Amb n)).comp (fderiv ℝ (r x) z))) z :=
    ((innerSL ℝ (D.pole : Amb n)).hasFDerivAt.comp z (hr x).hasFDerivAt).log
      (by change inner ℝ (D.pole : Amb n) (r x z) ≠ 0
          rw [hq]
          exact (hpos x).ne')
  rw [he, fderiv_fun_sum (fun x _ => (hD x).differentiableAt), _root_.sum_apply,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change fderiv ℝ (fun w => Real.log (inner ℝ (D.pole : Amb n) (r x w))) z v = _
  rw [(hD x).fderiv, _root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    hq]
  change _⁻¹ • inner ℝ (D.pole : Amb n)
    (fderiv ℝ (fun w => (spinChartReadAmbient D.pole D.noise D.σ w x : Amb n)) z v) = _
  rw [D.graph_velocity q hχ hpos x v, ambientProj_eq_self D.pole (hv x),
    real_inner_smul_right, horizontal_apply, inner_sub_right, hv x, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, show ‖(D.pole : Amb n)‖ = 1 by simp,
    one_pow, mul_one, zero_sub, smul_eq_mul]
  ring

omit [Fintype G] in
theorem chart_area_smooth : ContDiff ℝ 1 D.chartArea := by
  have he : D.chartArea = fun w => ∑ x, Real.log (inner ℝ (D.pole : Amb n)
    (spinChartReadAmbient D.pole D.noise D.σ w x : Amb n)) :=
    funext (D.chart_area_height)
  rw [he]
  apply ContDiff.sum
  intro x _
  have hs := (contDiff_pi.mp (SpinOutput.chart_readout_smooth (X := X) D.pole
    D.noise_pos.le (by linarith [D.sigma_ge]) (D.small.trans_lt (by norm_num)))) x
  apply ((innerSL ℝ (D.pole : Amb n)).contDiff.comp (hs.of_le (by simp))).log
  intro z
  let v := spinChartClip D.σ (spinChartProject D.pole z x)
  have hv : inner ℝ (D.pole : Amb n) (v : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hσ : 0 < D.σ := by linarith [D.sigma_ge]
  have hsmall : D.noise * ‖v‖ < 1 :=
    (mul_le_mul_of_nonneg_left
      ((SpinOutput.clip_properties D.pole hσ).2.1 _) D.noise_pos.le).trans_lt
      (D.small.trans_lt (by norm_num))
  have hpos : 0 < 1 - D.noise ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    nlinarith [mul_nonneg D.noise_pos.le (norm_nonneg v)]
  change inner ℝ (D.pole : Amb n) (spinChartReadAmbient D.pole D.noise D.σ z x : Amb n) ≠ 0
  rw [spinChartReadAmbient, (SpinOutput.chart_point_graph D.pole D.noise_pos.le hσ
    (D.small.trans_lt (by norm_num))).1, spinGraphChart]
  change inner ℝ (D.pole : Amb n) (Real.sqrt (1 - ‖D.noise • v‖ ^ 2) •
    (D.pole : Amb n) + D.noise • (v : Amb n)) ≠ 0
  simp only [inner_add_right, real_inner_smul_right, hv, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, show ‖(D.pole : Amb n)‖ = 1 by simp, one_pow, mul_one,
    norm_smul, Real.norm_of_nonneg D.noise_pos.le, mul_pow]
  exact (Real.sqrt_pos.mpr hpos).ne'

open Classical in
/-- On the support of the hemisphere cutoff, the difference of the two
action scores is the only change from the coordinate divergence. -/
theorem density_transfer (A : (G → Amb n) → ℝ)
    (A₀ : (X × Fin n → ℝ) → ℝ) (hA₀ : ContDiff ℝ 1 A₀)
    (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (hu : ContDiff ℝ 1 u)
    (q : Config G n)
    (hχ : D.cutoff (D.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n)) :
    let z := D.coords (ambientConfig q)
    let v := fun i : X × Fin n => D.effective u z i.1 i.2
    let s := fun w i => coordDeriv i (fun w => A₀ w + D.chartArea w) w
    fderiv ℝ A (ambientConfig q) (D.field u (ambientConfig q)) -
      (∑ y : G, ∑ a : RotPlane n, rotDeriv y (planeGenerator a)
        (fun w => inner ℝ (planeGenerator a (w y)) (D.field u w y)) (ambientConfig q)) =
      coordDiv s (fun w i => D.effective u w i.1 i.2) z +
        (fderiv ℝ A (ambientConfig q) (D.field u (ambientConfig q)) - fderiv ℝ A₀ z v) := by
  intro z v s
  have hv (x : X) : siteVector x v = D.effective u z x := by
    ext j
    exact siteVector_apply x v j
  have htan (x : X) : inner ℝ (D.pole : Amb n) (siteVector x v) = 0 := by
    rw [hv]
    exact D.effective_tangent u z x
  have hscore : (∑ i : X × Fin n, s z i * v i) =
      fderiv ℝ A₀ z v + fderiv ℝ D.chartArea z v := by
    rw [← GaussianInverse.fderiv_eq_coord_sum]
    rw [fderiv_fun_add (hA₀.differentiable one_ne_zero z)
      (D.chart_area_smooth.differentiable one_ne_zero z), _root_.add_apply]
  rw [D.rotation_trace u hu q hpos]
  unfold coordDiv
  rw [Finset.sum_sub_distrib]
  change _ = (∑ i, s z i * v i) - _ + _
  rw [hscore, D.chart_area_deriv q hχ hpos v htan]
  simp_rw [hv]
  ring

end

end SigmaModel.SpinDivergence.ChartTransfer
