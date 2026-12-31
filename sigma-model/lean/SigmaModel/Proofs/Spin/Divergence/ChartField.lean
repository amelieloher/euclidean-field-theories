module

public import SigmaModel.Proofs.Spin.Output.Readout
public import SigmaModel.Proofs.Spin.Contraction.ChartReadout
public import SigmaModel.Proofs.Lift.Pushforward.SphereTrace
public import SigmaModel.Proofs.Lift.FlatScore.ParentGeometry
public import SigmaModel.Proofs.Tools.CommonChart.Differential
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# A smooth extension of the cutoff chart field

L3358–L3364. A fixed pole is used for the entire auxiliary input
square, whose sites inject into the actual input period.
-/

public section

open Filter
open scoped RealInnerProductSpace Topology

namespace SigmaModel.SpinDivergence

open Bg LiftPushforward LiftFlatScore SpinOutput ContinuousLinearMap

noncomputable section

/-- The geometric data of the positive-hemisphere transfer. -/
structure ChartTransfer (X G : Type) (n : ℕ) where
  label : X ↪ G
  pole : Sph n
  noise : ℝ
  σ : ℝ
  noise_pos : 0 < noise
  sigma_ge : 2 ≤ σ
  small : noise * (2 * σ ^ 20) ≤ 1 / 2

namespace ChartTransfer

variable {X G : Type} [Fintype X] [Fintype G] {n : ℕ} (D : ChartTransfer X G n)

@[expose] def coords : (G → Amb n) →L[ℝ] (X × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    D.noise⁻¹ • ((EuclideanSpace.proj i.2).comp
      ((ambientProj D.pole).comp (ContinuousLinearMap.proj (D.label i.1))))

omit [Fintype G] in
theorem coords_site (p : G → Amb n) (x : X) :
    siteVector x (D.coords p) = D.noise⁻¹ • spinProj D.pole (p (D.label x)) := by
  ext j
  simp [coords, siteVector_apply, ambientProj_apply]

@[expose] def cutoff (z : X × Fin n → ℝ) : ℝ :=
  ∏ x : X, Bg.descendingCutoff 1 2 (‖siteVector x z‖ / D.σ ^ 16)

omit [Fintype G] in
theorem cutoff_nonneg (z : X × Fin n → ℝ) : 0 ≤ D.cutoff z := by
  obtain ⟨_,_,h⟩ := Bg.RescaledCutoff.proof 0
  exact Finset.prod_nonneg fun x _ => (h 1 2 (by norm_num)).2.1 _ |>.1

omit [Fintype G] in
theorem cutoff_le_one (z : X × Fin n → ℝ) : D.cutoff z ≤ 1 := by
  obtain ⟨_,_,h⟩ := Bg.RescaledCutoff.proof 0
  exact Finset.prod_le_one₀ (fun x _ => (h 1 2 (by norm_num)).2.1 _ |>.1)
    (fun x _ => (h 1 2 (by norm_num)).2.1 _ |>.2)

omit [Fintype G] in
theorem cutoff_support {z : X × Fin n → ℝ} (hz : D.cutoff z ≠ 0) (x : X) :
    ‖siteVector x z‖ < 2 * D.σ ^ 16 := by
  obtain ⟨_,_,h⟩ := Bg.RescaledCutoff.proof 0
  by_contra! H
  apply hz
  exact Finset.prod_eq_zero (Finset.mem_univ x) ((h 1 2 (by norm_num)).2.2.2.1 _
    ((le_div_iff₀ (pow_pos (by linarith [D.sigma_ge] : 0 < D.σ) 16)).2 H))

omit [Fintype G] in
theorem cutoff_smooth : ContDiff ℝ 1 D.cutoff := by
  obtain ⟨_,_,h⟩ := Bg.RescaledCutoff.proof 0
  have hχ : ContDiff ℝ 1 (Bg.descendingCutoff 1 2) :=
    (h 1 2 (by norm_num)).1.of_le (by simp)
  unfold cutoff
  apply contDiff_prod
  intro x _
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : siteVector x z = 0
  · apply contDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq
    have hnear : ∀ᶠ w in 𝓝 z, ‖siteVector x w‖ < D.σ ^ 16 :=
      (siteVector x).continuous.norm.continuousAt.eventually_lt continuousAt_const
        (by rw [hz,norm_zero]; exact pow_pos (by linarith [D.sigma_ge]) _)
    filter_upwards [hnear] with w hw
    exact (h 1 2 (by norm_num)).2.2.1 _
      ((div_le_one (pow_pos (by linarith [D.sigma_ge]) 16)).2 hw.le)
  · exact hχ.contDiffAt.comp z (((siteVector x).contDiff.contDiffAt.norm ℝ hz).div_const _)

def gate (p : G → Amb n) : ℝ :=
  ∏ x : X, (1 - Bg.descendingCutoff 0 (1 / 2)
    (inner ℝ (D.pole : Amb n) (p (D.label x))))

theorem gate_smooth : ContDiff ℝ 1 D.gate := by
  obtain ⟨_,_,h⟩ := Bg.RescaledCutoff.proof 0
  have hχ : ContDiff ℝ 1 (Bg.descendingCutoff 0 (1/2)) :=
    (h 0 (1/2) (by norm_num)).1.of_le (by simp)
  unfold gate
  apply contDiff_prod
  intro x _
  exact contDiff_const.sub (hχ.comp ((innerSL ℝ (D.pole : Amb n)).contDiff.comp
    (contDiff_apply ℝ _ (D.label x))))

omit [Fintype G] in
theorem gate_zero {p : G → Amb n} (x : X)
    (h : inner ℝ (D.pole : Amb n) (p (D.label x)) ≤ 0) : D.gate p = 0 := by
  obtain ⟨_,_,H⟩ := Bg.RescaledCutoff.proof 0
  unfold gate
  exact Finset.prod_eq_zero (Finset.mem_univ x)
    (by rw [(H 0 (1/2) (by norm_num)).2.2.1 _ h, sub_self])

omit [Fintype G] in
theorem gate_one {p : G → Amb n}
    (h : ∀ x, 1/2 ≤ inner ℝ (D.pole : Amb n) (p (D.label x))) :
    D.gate p = 1 := by
  obtain ⟨_,_,H⟩ := Bg.RescaledCutoff.proof 0
  unfold gate
  exact Finset.prod_eq_one fun x _ => by rw [(H 0 (1/2) (by norm_num)).2.2.2.1 _ (h x), sub_zero]

open Classical in
/-- The global C¹ extension of the cutoff field. -/
@[expose] def field (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (p : G → Amb n) (x : G) : Amb n :=
  let z := D.coords p
  (D.gate p * D.cutoff z) • ∑ y ∈ Finset.univ.filter (fun y => D.label y = x),
    fderiv ℝ (fun w => (spinChartReadAmbient D.pole D.noise D.σ w y : Amb n)) z (u z)

theorem field_smooth (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (D.field u) := by
  classical
  apply contDiff_pi.mpr
  intro x
  have hread := SpinOutput.chart_readout_smooth (X := X) D.pole D.noise_pos.le
    (by linarith [D.sigma_ge]) (D.small.trans_lt (by norm_num))
  change ContDiff ℝ 1 (fun p : G → Amb n => (D.gate p * D.cutoff (D.coords p)) •
    ∑ y ∈ Finset.univ.filter (fun y => D.label y = x),
      fderiv ℝ (fun w => (spinChartReadAmbient D.pole D.noise D.σ w y : Amb n))
        (D.coords p) (u (D.coords p)))
  have hgate := D.gate_smooth.mul (D.cutoff_smooth.comp D.coords.contDiff)
  apply hgate.smul
  apply ContDiff.sum
  intro y _
  exact (((contDiff_pi.mp hread y).fderiv_right (m := 1) (by simp)).comp
    D.coords.contDiff).clm_apply (hu.comp D.coords.contDiff)

omit [Fintype X] [Fintype G] in
private theorem sigma_power (h : 2 ≤ D.σ) : 2 * D.σ ^ 16 ≤ D.σ ^ 20 := by
  rw [show (20 : ℕ) = 16 + 4 by decide, pow_add, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (2 : ℝ)^4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h _

omit [Fintype G] in
theorem height_large (q : Config G n)
    (hχ : D.cutoff (D.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n)) (x : X) :
    1/2 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n) := by
  let p := q (D.label x)
  have h := D.cutoff_support hχ x
  rw [D.coords_site, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr D.noise_pos.le)] at h
  have hp : ‖spinProj D.pole (p : Amb n)‖ < 1/2 := by
    have ht := (div_lt_iff₀ D.noise_pos).mp (by
      rw [inv_mul_eq_div] at h
      exact h)
    change ‖spinProj D.pole (p : Amb n)‖ < _
    exact ht.trans_le (by
      calc
        _ ≤ D.noise * (2 * D.σ ^ 20) := by
          rw [mul_comm _ D.noise]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by linarith [D.sigma_ge]) (show 16 ≤ 20 by decide))
              (by norm_num)) D.noise_pos.le
        _ ≤ _ := D.small)
  have he : ‖spinProj D.pole (p : Amb n)‖ ^ 2 =
      1 - inner ℝ (D.pole : Amb n) (p : Amb n) ^ 2 := by
    rw [spinProj, norm_sub_sq_real, norm_smul, real_inner_smul_right]
    simp only [show ‖(p : Amb n)‖ = 1 by simp, show ‖(D.pole : Amb n)‖ = 1 by simp,
      mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm (p : Amb n) D.pole]
    ring
  nlinarith [hpos x, norm_nonneg (spinProj D.pole (p : Amb n))]

omit [Fintype G] in
theorem gate_nonneg (p : G → Amb n) : 0 ≤ D.gate p := by
  obtain ⟨_,_,h⟩ := Bg.RescaledCutoff.proof 0
  exact Finset.prod_nonneg fun x _ => sub_nonneg.mpr ((h 0 (1/2) (by norm_num)).2.1 _).2

theorem field_zero_jet (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (hu : ContDiff ℝ 1 u)
    (p : G → Amb n) (h : D.gate p * D.cutoff (D.coords p) = 0) :
    D.field u p = 0 ∧ fderiv ℝ (D.field u) p = 0 := by
  classical
  let χ := fun p : G → Amb n => D.gate p * D.cutoff (D.coords p)
  have hχ : ContDiff ℝ 1 χ :=
    D.gate_smooth.mul (D.cutoff_smooth.comp D.coords.contDiff)
  have hmin : IsLocalMin χ p := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    intro y _
    exact h.le.trans (mul_nonneg (D.gate_nonneg y) (D.cutoff_nonneg (D.coords y)))
  let V := fun (p : G → Amb n) (x : G) =>
    ∑ y ∈ Finset.univ.filter (fun y => D.label y = x),
      fderiv ℝ (fun w => (spinChartReadAmbient D.pole D.noise D.σ w y : Amb n))
        (D.coords p) (u (D.coords p))
  have hread := SpinOutput.chart_readout_smooth (X := X) D.pole D.noise_pos.le
    (by linarith [D.sigma_ge]) (D.small.trans_lt (by norm_num))
  have hV : ContDiff ℝ 1 V := by
    apply contDiff_pi.mpr
    intro x
    apply ContDiff.sum
    intro y _
    exact (((contDiff_pi.mp hread y).fderiv_right (m := 1) (by simp)).comp
      D.coords.contDiff).clm_apply (hu.comp D.coords.contDiff)
  have he : D.field u = fun p => χ p • V p := rfl
  rw [he]
  change χ p = 0 at h
  refine ⟨by simp [h], ?_⟩
  rw [fderiv_fun_smul (hχ.differentiable one_ne_zero p) (hV.differentiable one_ne_zero p),
    h, hmin.fderiv_eq_zero]
  simp

omit [Fintype G] in
open Classical in
/-- On the sphere the smooth extension is exactly the field with the
positive-hemisphere gate used by the fixed definition. -/
theorem field_on_sphere (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (q : Config G n) (x : G) :
    let z := D.coords (ambientConfig q)
    D.field u (ambientConfig q) x =
      if ∀ y, 0 < inner ℝ (D.pole : Amb n) (q (D.label y) : Amb n) then
        D.cutoff z • ∑ y ∈ Finset.univ.filter (fun y => D.label y = x),
          fderiv ℝ (fun w => (spinChartReadAmbient D.pole D.noise D.σ w y : Amb n)) z (u z)
      else 0 := by
  classical
  intro z
  unfold field
  dsimp only
  by_cases hpos : ∀ y, 0 < inner ℝ (D.pole : Amb n) (q (D.label y) : Amb n)
  · rw [ite_eq_left hpos]
    by_cases hχ : D.cutoff z = 0
    · change (D.gate (ambientConfig q) * D.cutoff z) • _ = D.cutoff z • _
      simp only [hχ, mul_zero, zero_smul]
    · have hgate := D.gate_one (p := ambientConfig q)
        fun y => (D.height_large q hχ hpos y).le
      rw [hgate, one_mul]
  · rw [ite_eq_right hpos]
    push Not at hpos
    obtain ⟨y,hy⟩ := hpos
    have hg := D.gate_zero (p := ambientConfig q) y hy
    rw [hg, zero_mul, zero_smul]

omit [Fintype G] in
theorem tangent_coord_lt_clip (q : Config G n)
    (hχ : D.cutoff (D.coords (ambientConfig q)) ≠ 0) (x : X) :
    ‖spinChartProject D.pole (D.coords (ambientConfig q)) x‖ < D.σ ^ 20 := by
  have h := D.cutoff_support hχ x
  have hproj : ‖spinChartProject D.pole (D.coords (ambientConfig q)) x‖ ≤
      ‖siteVector x (D.coords (ambientConfig q))‖ := by
    have he : spinChartProject D.pole (D.coords (ambientConfig q)) x =
        project D.pole (siteVector x (D.coords (ambientConfig q))) := by
      apply Subtype.ext
      rw [project_coe]
      change spinProj D.pole (WithLp.toLp 2 fun j => D.coords (ambientConfig q) (x,j)) = _
      congr 1
      ext j
      exact (siteVector_apply x (D.coords (ambientConfig q)) j).symm
    rw [he]
    exact project_norm_le _ _
  exact hproj.trans_lt (h.trans_le (D.sigma_power D.sigma_ge))

omit [Fintype G] in
theorem read_recovers (q : Config G n)
    (hχ : D.cutoff (D.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n))
    (x : X) : spinChartReadAmbient D.pole D.noise D.σ (D.coords (ambientConfig q)) x =
      q (D.label x) := by
  let q₀ : Config X n := fun y => q (D.label y)
  have hsize : ‖D.noise⁻¹ • spinProj D.pole (q₀ x : Amb n)‖ ≤ D.σ ^ 20 := by
    change ‖D.noise⁻¹ • spinProj D.pole (ambientConfig q (D.label x))‖ ≤ _
    rw [← D.coords_site]
    exact (D.cutoff_support hχ x).le.trans (D.sigma_power D.sigma_ge)
  have h := SpinContraction.chart_readout_recovers D.pole q₀ x (by linarith [D.sigma_ge])
    D.noise_pos.ne' (by rw [abs_of_pos D.noise_pos]; exact D.small.trans_lt (by norm_num))
    (hpos x).le hsize
  exact h

omit [Fintype G] in
theorem graph_velocity (q : Config G n)
    (hχ : D.cutoff (D.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n))
    (x : X) (u : X × Fin n → ℝ) :
    let z := D.coords (ambientConfig q)
    fderiv ℝ (fun w => (spinChartReadAmbient D.pole D.noise D.σ w x : Amb n)) z u =
      D.noise • horizontal D.pole (q (D.label x)) (ambientProj D.pole (siteVector x u)) := by
  intro z
  let L := (project D.pole).comp (siteVector x)
  have he (w : X × Fin n → ℝ) : L w = spinChartProject D.pole w x := by
    apply Subtype.ext
    change spinProj D.pole (siteVector x w) =
      spinProj D.pole (WithLp.toLp 2 fun j => w (x,j))
    congr 1
    ext j
    exact siteVector_apply x w j
  have hz : ‖L z‖ < D.σ ^ 20 := by rw [he]; exact D.tangent_coord_lt_clip q hχ x
  have hσ : 0 < D.σ := by linarith [D.sigma_ge]
  have hsmall : |D.noise| * (2 * D.σ ^ 20) < 1 := by
    rw [abs_of_pos D.noise_pos]
    exact D.small.trans_lt (by norm_num)
  have hsmall' : |D.noise| * ‖L z‖ < 1 := by
    refine (mul_le_mul_of_nonneg_left (hz.le.trans ?_) (abs_nonneg _)).trans_lt hsmall
    linarith [pow_nonneg hσ.le 20]
  have hnear : (fun w => (spinChartReadAmbient D.pole D.noise D.σ w x : Amb n)) =ᶠ[𝓝 z]
      fun w => LiftFlatScore.graphPoint D.pole D.noise (L w : Amb n) := by
    filter_upwards [L.continuous.norm.continuousAt.eventually_lt continuousAt_const hz] with w hw
    rw [spinChartReadAmbient, (chart_point_graph D.pole D.noise_pos.le hσ
      (D.small.trans_lt (by norm_num))).1, ← he, (clip_properties D.pole hσ).2.2 _ hw.le]
    simp [spinGraphChart, LiftFlatScore.graphPoint, LiftFlatScore.height,
      norm_smul, mul_pow, sq_abs]
  have hD := (Tools.hasFDerivAt_graphPoint D.pole D.noise (L z) hsmall').comp z L.hasFDerivAt
  change HasFDerivAt (fun w => graphPoint D.pole D.noise (L w : Amb n)) _ z at hD
  rw [hnear.fderiv_eq, hD.fderiv]
  let v := ambientProj D.pole (siteVector x u)
  have hv : inner ℝ (D.pole : Amb n) v = 0 := ambientProj_inner _ _
  have hL : (L u : Amb n) = v := rfl
  have hq : LiftFlatScore.graphPoint D.pole D.noise (L z : Amb n) =
      (q (D.label x) : Amb n) :=
    (hnear.eq_of_nhds.symm.trans (congrArg Subtype.val (D.read_recovers q hχ hpos x)))
  have hh : inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n) =
      LiftFlatScore.height D.noise (L z : Amb n) := by
    rw [← hq, LiftFlatScore.graphPoint, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right.mp (L z).property]
  have hv' : inner ℝ (q (D.label x) : Amb n) v =
      D.noise * inner ℝ (L z : Amb n) v := by
    rw [← hq, LiftFlatScore.graphPoint]
    simp [inner_add_left, real_inner_smul_left, hv]
  simp only [ContinuousLinearMap.comp_apply, Tools.graphDifferential, _root_.sub_apply,
    _root_.smul_apply, Submodule.subtypeL_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, Submodule.coe_inner, hL, horizontal_apply, hh, smul_sub, smul_smul]
  congr 2
  change _ = D.noise * (inner ℝ (q (D.label x) : Amb n) v /
    height D.noise (L z : Amb n))
  rw [hv']
  ring

end ChartTransfer

end

end SigmaModel.SpinDivergence
