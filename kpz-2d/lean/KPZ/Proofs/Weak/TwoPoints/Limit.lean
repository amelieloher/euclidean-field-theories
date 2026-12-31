module

public import KPZ.Statements.Weak.TwoPointsSteps
import KPZ.Proofs.Weak.TwoPoints.Limit.Transfer
import KPZ.Proofs.Weak.TwoPoints.Limit.Near
import KPZ.Proofs.Weak.TwoPoints.Limit.Far
import KPZ.Proofs.Weak.TwoPoints.Density
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec08.Resolvent.HeatKernel

/-!
# Paper 1, Remark 6.7: step 2, the limit `ε → 0`, `L → ∞` of the coefficient of order one

`KPZ.Weak.twoPoints_limit : KPZ.Weak.TwoPoints.Limit.Stmt`. For a bounded continuous test `f`,
`∫ f d(twoPointsTorusFirstOrder η d l) → ∫ f d(twoPointsLimit)` as `d → 0⁺`, `l → ∞`.

Proof. Both sides are integrals over `(ℝ²)²` of `Q(y,z) (∫_{σ>1} k(σ; y, z) dσ) f(y, z)`, with
`Q = 1_{cell²} p^l_1 ⊗ p^l_1`, `k = K_{d,l}` (the bracket of `(e.ex.a)` on the torus, smoothed by
`ρ_d`) on the torus, and `Q = p_1 ⊗ p_1`, `k` the integrand of `(e.ex.a)` on the plane. Cut the
`σ`-integral at `1 + δ`:
* `σ ∈ (1, 1+δ]`: at most `24 δ ‖f‖_∞` on the torus (uniformly; `Limit/Near.lean`) and `C δ ‖f‖_∞`
  on the plane;
* `σ > 1 + δ`: the bracket is `O(δ⁻² (1+|y|²)(1+|z|²) σ⁻²)` uniformly in `d, l` (Fourier series of
  the periodised heat kernel, cancellation of the four constants; `Limit/Bracket.lean`), the
  smoothed periodised kernels converge pointwise (`Limit/Pointwise.lean`), and dominated
  convergence applies (`Limit/Far.lean`).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Weak.TwoPoints.LimitAux

variable (η : Mollifier)

/-- The near estimate on the torus, on `(ℝ²)²` with the indicator weight. -/
theorem lintegral_torus_near_le' {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (δ : ℝ) :
    ∫⁻ p : Plane × Plane, ENNReal.ofReal (cellHeat l p.1 * cellHeat l p.2) *
      (∫⁻ σ in Ioc 1 (1 + δ), ‖torusK η d l σ p.1 p.2‖ₑ) ≤ 24 * ENNReal.ofReal δ := by
  refine le_trans (le_of_eq ?_) (lintegral_torus_near_le η hd hl hlt δ)
  have hpt (p : Plane × Plane) : ENNReal.ofReal (cellHeat l p.1 * cellHeat l p.2) *
      (∫⁻ σ in Ioc 1 (1 + δ), ‖torusK η d l σ p.1 p.2‖ₑ) =
      (cell l ×ˢ cell l).indicator (fun p => ENNReal.ofReal (periodize l (heatKernel 1) p.1 *
        periodize l (heatKernel 1) p.2) * ∫⁻ σ in Ioc 1 (1 + δ), ‖torusK η d l σ p.1 p.2‖ₑ) p := by
    unfold cellHeat
    by_cases h1 : p.1 ∈ cell l <;> by_cases h2 : p.2 ∈ cell l <;>
      simp [indicator, h1, h2, mem_prod]
  simp_rw [hpt]
  rw [lintegral_indicator ((Maps.measurableSet_cell l).prod (Maps.measurableSet_cell l)),
    Measure.volume_eq_prod, Measure.prod_restrict]

/-- The weight `Q W` on the torus is integrable, uniformly dominated by a Gaussian. -/
theorem integrable_cellHeat_weight {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    Integrable (fun p : Plane × Plane => cellHeat l p.1 * cellHeat l p.2 * weight p.1 p.2) := by
  have hQm : Measurable (fun p : Plane × Plane => cellHeat l p.1 * cellHeat l p.2) :=
    ((measurable_cellHeat l).comp measurable_fst).mul ((measurable_cellHeat l).comp measurable_snd)
  have hWm : Measurable (fun p : Plane × Plane => weight p.1 p.2) := by unfold weight; fun_prop
  refine (integrable_gauss_prod.const_mul (216 ^ 2)).mono'
      ((hQm.mul hWm).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  have c1 := cellHeat_mul_le hl hlt p.1
  have c2 := cellHeat_mul_le hl hlt p.2
  have h0 := cellHeat_nonneg l p.1
  have h0' := cellHeat_nonneg l p.2
  have hw := weight_pos p.1 p.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc cellHeat l p.1 * cellHeat l p.2 * weight p.1 p.2 =
      (cellHeat l p.1 * (1 + ‖p.1‖ ^ 2)) * (cellHeat l p.2 * (1 + ‖p.2‖ ^ 2)) := by
        unfold weight; ring
    _ ≤ (216 * Real.exp (-(1 / 8) * ‖p.1‖ ^ 2)) * (216 * Real.exp (-(1 / 8) * ‖p.2‖ ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- The splitting on the torus. -/
theorem split_torus {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : Plane × Plane → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (hgM : ∀ p, |g p| ≤ M) :
    Integrable (fun p : Plane × Plane => cellHeat l p.1 * cellHeat l p.2 *
      (∫ σ in Ioi 1, torusK η d l σ p.1 p.2) * g p) ∧
    Integrable (fun p : Plane × Plane => cellHeat l p.1 * cellHeat l p.2 *
      (∫ σ in Ioi (1 + δ), torusK η d l σ p.1 p.2) * g p) ∧
    (∫ p : Plane × Plane, cellHeat l p.1 * cellHeat l p.2 *
      (∫ σ in Ioi 1, torusK η d l σ p.1 p.2) * g p) =
      (∫ p : Plane × Plane, cellHeat l p.1 * cellHeat l p.2 *
        (∫ σ in Ioc 1 (1 + δ), torusK η d l σ p.1 p.2) * g p) +
      ∫ p : Plane × Plane, cellHeat l p.1 * cellHeat l p.2 *
        (∫ σ in Ioi (1 + δ), torusK η d l σ p.1 p.2) * g p ∧
    |∫ p : Plane × Plane, cellHeat l p.1 * cellHeat l p.2 *
      (∫ σ in Ioc 1 (1 + δ), torusK η d l σ p.1 p.2) * g p| ≤ M * (24 * δ) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hQm : Measurable (fun p : Plane × Plane => cellHeat l p.1 * cellHeat l p.2) :=
    ((measurable_cellHeat l).comp measurable_fst).mul ((measurable_cellHeat l).comp measurable_snd)
  have hk : StronglyMeasurable (Function.uncurry
      (fun (p : Plane × Plane) (σ : ℝ) => torusK η d l σ p.1 p.2)) :=
    stronglyMeasurable_torusK η d l
  have hfar : ∀ (p : Plane × Plane) (σ : ℝ), 1 + δ ≤ σ →
      |torusK η d l σ p.1 p.2| ≤ 42 / δ ^ 2 * weight p.1 p.2 * (σ ^ 2)⁻¹ :=
    fun p σ hσ => abs_torusK_le_far η hd hd1 hl0 hlt hδ hδ1 hσ p.1 p.2
  have hE : 24 * ENNReal.ofReal δ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have h := split_near_far (μ := volume) hk hQm (fun p => mul_nonneg (cellHeat_nonneg l _)
      (cellHeat_nonneg l _)) hg hM hgM hδ (by positivity : (0 : ℝ) ≤ 42 / δ ^ 2)
    (fun p => (weight_pos p.1 p.2).le) hfar (integrable_cellHeat_weight hl hlt) hE
    (lintegral_torus_near_le' η hd hl hlt δ)
  have e : (24 * ENNReal.ofReal δ).toReal = 24 * δ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
    norm_num
  rw [e] at h
  exact h

theorem measurable_heat_one : Measurable (heatKernel 1) :=
  resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id)

/-- The weight `Q W` on the plane is integrable. -/
theorem integrable_heat_weight :
    Integrable (fun p : Plane × Plane => heatKernel 1 p.1 * heatKernel 1 p.2 * weight p.1 p.2) := by
  have hQm : Measurable (fun p : Plane × Plane => heatKernel 1 p.1 * heatKernel 1 p.2) :=
    (measurable_heat_one.comp measurable_fst).mul (measurable_heat_one.comp measurable_snd)
  have hWm : Measurable (fun p : Plane × Plane => weight p.1 p.2) := by unfold weight; fun_prop
  refine (integrable_gauss_prod.const_mul (216 ^ 2)).mono'
      ((hQm.mul hWm).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  have c1 := heat_one_mul_le p.1
  have c2 := heat_one_mul_le p.2
  have h0 := resolvent_heatKernel_nonneg zero_le_one p.1
  have h0' := resolvent_heatKernel_nonneg zero_le_one p.2
  have hw := weight_pos p.1 p.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc heatKernel 1 p.1 * heatKernel 1 p.2 * weight p.1 p.2 =
      (heatKernel 1 p.1 * (1 + ‖p.1‖ ^ 2)) * (heatKernel 1 p.2 * (1 + ‖p.2‖ ^ 2)) := by
        unfold weight; ring
    _ ≤ (216 * Real.exp (-(1 / 8) * ‖p.1‖ ^ 2)) * (216 * Real.exp (-(1 / 8) * ‖p.2‖ ^ 2)) := by
        gcongr
    _ = _ := by ring

theorem planeConst_ne_top : 4 * (1 + 10 * (momentMass * momentMass)) ≠ ⊤ := by
  have hM2 : momentMass ≠ ⊤ := lintegral_moment_lt_top.ne
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hM2 hM2)⟩)

include η in
/-- The splitting on the plane. -/
theorem split_plane {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : Plane × Plane → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ p, |g p| ≤ M) :
    (∫ p : Plane × Plane, heatKernel 1 p.1 * heatKernel 1 p.2 *
      (∫ σ in Ioi 1, integrand p σ) * g p) =
      (∫ p : Plane × Plane, heatKernel 1 p.1 * heatKernel 1 p.2 *
        (∫ σ in Ioc 1 (1 + δ), integrand p σ) * g p) +
      ∫ p : Plane × Plane, heatKernel 1 p.1 * heatKernel 1 p.2 *
        (∫ σ in Ioi (1 + δ), integrand p σ) * g p ∧
    |∫ p : Plane × Plane, heatKernel 1 p.1 * heatKernel 1 p.2 *
      (∫ σ in Ioc 1 (1 + δ), integrand p σ) * g p| ≤
      M * ((4 * (1 + 10 * (momentMass * momentMass))).toReal * δ) := by
  have hQm : Measurable (fun p : Plane × Plane => heatKernel 1 p.1 * heatKernel 1 p.2) :=
    (measurable_heat_one.comp measurable_fst).mul (measurable_heat_one.comp measurable_snd)
  have hk : StronglyMeasurable (Function.uncurry integrand) :=
    measurable_integrand.stronglyMeasurable
  have hfar : ∀ (p : Plane × Plane) (σ : ℝ), 1 + δ ≤ σ →
      |integrand p σ| ≤ 42 / δ ^ 2 * weight p.1 p.2 * (σ ^ 2)⁻¹ :=
    fun p σ hσ => abs_integrand_le_far' η hδ hδ1 hσ p.1 p.2
  have hE : 4 * (1 + 10 * (momentMass * momentMass)) * ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.mul_ne_top planeConst_ne_top ENNReal.ofReal_ne_top
  have h := split_near_far (μ := volume) hk hQm (fun p => mul_nonneg
      (resolvent_heatKernel_nonneg zero_le_one _) (resolvent_heatKernel_nonneg zero_le_one _))
    hg hM hgM hδ (by positivity : (0 : ℝ) ≤ 42 / δ ^ 2) (fun p => (weight_pos p.1 p.2).le) hfar
    integrable_heat_weight hE (lintegral_plane_near_le δ)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at h
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem measurable_pair : Measurable (fun X : Fin 2 → Plane => (X 0, X 1)) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

/-- The density of `twoPointsTorusFirstOrder` is measurable. -/
theorem measurable_torusDensity (d : ℝ) (l : ℝ≥0∞) :
    Measurable (fun X : Fin 2 → Plane => periodize l (heatKernel 1) (X 0) *
      periodize l (heatKernel 1) (X 1) * twoPointsTorusKernel η d l (X 0) (X 1)) := by
  have hq := Contraction.periodicHeat_measurable l 1
  have h0 : Measurable (fun X : Fin 2 → Plane => periodize l (heatKernel 1) (X 0)) :=
    hq.comp (f := fun X : Fin 2 → Plane => X 0) (measurable_pi_apply 0)
  have h1 : Measurable (fun X : Fin 2 → Plane => periodize l (heatKernel 1) (X 1)) :=
    hq.comp (f := fun X : Fin 2 → Plane => X 1) (measurable_pi_apply 1)
  have h2 : Measurable (fun X : Fin 2 → Plane => twoPointsTorusKernel η d l (X 0) (X 1)) :=
    (stronglyMeasurable_twoPointsTorusKernel η d l).measurable.comp
      (f := fun X : Fin 2 → Plane => (X 0, X 1)) measurable_pair
  exact (h0.mul h1).mul h2

/-- The density of `twoPointsLimit` is measurable. -/
theorem measurable_twoPointsDensity : Measurable twoPointsDensity := by
  have hK : Measurable (fun p : Plane × Plane => ∫ σ in Ioi 1, integrand p σ) :=
    measurable_integrand.stronglyMeasurable.integral_prod_right'.measurable
  have h0 : Measurable (fun X : Fin 2 → Plane => heatKernel 1 (X 0)) :=
    measurable_heat_one.comp (f := fun X : Fin 2 → Plane => X 0) (measurable_pi_apply 0)
  have h1 : Measurable (fun X : Fin 2 → Plane => heatKernel 1 (X 1)) :=
    measurable_heat_one.comp (f := fun X : Fin 2 → Plane => X 1) (measurable_pi_apply 1)
  have h2 : Measurable (fun X : Fin 2 → Plane => ∫ σ in Ioi 1, integrand (X 0, X 1) σ) :=
    hK.comp (f := fun X : Fin 2 → Plane => (X 0, X 1)) measurable_pair
  exact (h0.mul h1).mul h2

/-- The test integral against `twoPointsTorusFirstOrder` on `(ℝ²)²`. -/
theorem integrateSigned_torus {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {l : ℝ≥0∞} (hl : 1 ≤ l)
    (hlt : l < ⊤) {f : (Fin 2 → Plane) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    integrateSigned (twoPointsTorusFirstOrder η d l) f =
      ∫ p : Plane × Plane, cellHeat l p.1 * cellHeat l p.2 *
        (∫ σ in Ioi 1, torusK η d l σ p.1 p.2) * f (pairEquiv.symm p) := by
  set w : (Fin 2 → Plane) → ℝ := fun X => periodize l (heatKernel 1) (X 0) *
    periodize l (heatKernel 1) (X 1) * twoPointsTorusKernel η d l (X 0) (X 1)
  have hw : Measurable w := measurable_torusDensity η d l
  have h1 := (split_torus η hd hd1 hl hlt one_pos le_rfl (g := fun _ => 1) measurable_const
    zero_le_one (fun _ => by norm_num)).1
  have hwi : IntegrableOn w (twoPointsCell l) := by
    rw [integrableOn_twoPointsCell_iff]
    refine h1.congr (ae_of_all _ fun p => ?_)
    simp only [w, mul_one]
    rw [twoPointsCell_indicator l (fun X => twoPointsTorusKernel η d l (X 0) (X 1)) p]
    rfl
  unfold twoPointsTorusFirstOrder
  rw [integrateSigned_density _ hw hwi hf hM, integral_twoPointsCell]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have he : (fun X : Fin 2 → Plane => w X * f X) = fun X => periodize l (heatKernel 1) (X 0) *
      periodize l (heatKernel 1) (X 1) * (twoPointsTorusKernel η d l (X 0) (X 1) * f X) := by
    funext X
    simp only [w]
    ring
  simp only
  rw [he, twoPointsCell_indicator l _ p, pairEquiv_symm_apply_zero, pairEquiv_symm_apply_one,
    twoPointsTorusKernel_eq]
  ring

/-- The test integral against `twoPointsLimit` on `(ℝ²)²`. -/
theorem integrateSigned_plane {f : (Fin 2 → Plane) → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ X, |f X| ≤ M) :
    integrateSigned twoPointsLimit f = ∫ p : Plane × Plane, heatKernel 1 p.1 * heatKernel 1 p.2 *
      (∫ σ in Ioi 1, integrand p σ) * f (pairEquiv.symm p) := by
  unfold twoPointsLimit
  rw [integrateSigned_density _ measurable_twoPointsDensity integrable_twoPointsDensity hf hM, integral_plane_pair]
  rfl

end KPZ.Weak.TwoPoints.LimitAux

namespace KPZ.Weak

open TwoPoints.LimitAux

/-- **Step 2 of Remark 6.7 of paper 1** (`r.twopoints`, `paper-weak/sections/06-expansion.tex:
363-373`, the claim at `:70-77`): the coefficients of order one at cutoff `d` and side `l`
converge, against bounded continuous tests, to the measure with density `p_1(y) p_1(z) a(y,z)`
as `d → 0⁺` and `l → ∞`. -/
public theorem twoPoints_limit : TwoPoints.Limit.Stmt := by
  intro η f hf hb
  obtain ⟨M, hM⟩ := hb
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set g : Plane × Plane → ℝ := fun p => f (pairEquiv.symm p)
  have hg : Measurable g := hf.measurable.comp pairEquiv.symm.measurable
  have hgM : ∀ p, |g p| ≤ M := fun p => hM _
  set C := (4 * (1 + 10 * (momentMass * momentMass))).toReal with hCdef
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  rw [integrateSigned_plane hf.measurable hM, Metric.tendsto_nhds]
  intro ε hε
  set K := M * (24 + C) + 1
  have hK : 0 < K := by positivity
  set δ := min 1 (ε / (4 * K))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδK : M * (24 + C) * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * K) := min_le_right _ _
    have h2 : M * (24 + C) ≤ K := by linarith
    calc M * (24 + C) * δ ≤ K * δ := by gcongr
      _ ≤ K * (ε / (4 * K)) := by gcongr
      _ = ε / 4 := by field_simp
  obtain ⟨hLs, hLn⟩ := split_plane η hδ hδ1 hg hM0 hgM
  have hfar := (tendsto_far η hδ hδ1 hg hgM).eventually
    (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 2))
  rw [← hCdef] at hLn
  filter_upwards [hfar, eventually_range] with x hx hr
  obtain ⟨hl, hlt, hl1⟩ := ofReal_range hr.2.2
  rw [Real.dist_eq] at hx
  rw [Real.dist_eq, integrateSigned_torus η hr.1 hr.2.1 hl1 hlt hf.measurable hM]
  obtain ⟨-, -, hTs, hTn⟩ := split_torus η hr.1 hr.2.1 hl1 hlt hδ hδ1 hg hM0 hgM
  change |(∫ p : Plane × Plane, (_ : ℝ) * g p) - ∫ p : Plane × Plane, (_ : ℝ) * g p| < ε
  rw [hTs, hLs]
  obtain ⟨a1, a2⟩ := abs_le.mp hTn
  obtain ⟨b1, b2⟩ := abs_le.mp hLn
  obtain ⟨c1, c2⟩ := abs_lt.mp hx
  have e1 : M * (24 * δ) + M * (C * δ) = M * (24 + C) * δ := by ring
  rw [abs_lt]
  constructor <;> linarith

end KPZ.Weak
