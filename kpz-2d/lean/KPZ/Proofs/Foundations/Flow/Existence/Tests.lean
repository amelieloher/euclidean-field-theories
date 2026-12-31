module

public import KPZ.Defs.Heights
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Localised tests for the weak KPZ equation

A bump supported inside the open cell can be periodised without
changing its restriction there. The integration by parts can therefore
be done on the plane with a compactly supported factor.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Laplacian Topology

namespace KPZ.Foundations.FlowExistence

private theorem abs_coord_lt {l : ℝ≥0∞} (hl : 0 < l.toReal) (hlt : l < ⊤)
    {x : Plane} (hx : x ∈ cell l) (i : Fin 2) : |x i| < l.toReal / 2 := by
  have hh := hx i
  rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff hl] at hh
  linarith only [hh]

public theorem isOpen_cell (l : ℝ≥0∞) : IsOpen (cell l) := by
  have he : cell l = ⋂ i : Fin 2, {x : Plane | ENNReal.ofReal (2 * |x i|) < l} := by
    ext x
    simp only [cell, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i).abs))
    continuous_const

private theorem sub_lattice_eq_zero_of_mem_cell {l : ℝ≥0∞} (hl : 0 < l.toReal)
    (hlt : l < ⊤) {x b : Plane} (hx : x ∈ cell l) (hb : b ∈ lattice l)
    (hy : x - b ∈ cell l) : b = 0 := by
  obtain ⟨m, rfl⟩ := hb
  have h (i : Fin 2) : m i = 0 := by
    have h₁ := abs_lt.mp (abs_coord_lt hl hlt hx i)
    have h₂ := abs_lt.mp (abs_coord_lt hl hlt hy i)
    change - (l.toReal / 2) < x i - l.toReal * (m i : ℝ) ∧
      x i - l.toReal * (m i : ℝ) < l.toReal / 2 at h₂
    have h₃ : l.toReal * (m i : ℝ) < l.toReal := by linarith only [h₁.2, h₂.1]
    have h₄ : l.toReal * (-1 : ℝ) < l.toReal * (m i : ℝ) := by
      linarith only [h₁.1, h₂.2]
    have h₅ : (m i : ℝ) < 1 := lt_of_mul_lt_mul_left (by simpa only [mul_one] using h₃) hl.le
    have h₆ : (-1 : ℝ) < (m i : ℝ) := lt_of_mul_lt_mul_left h₄ hl.le
    have hm₁ : m i < 1 := by exact_mod_cast h₅
    have hm₂ : -1 < m i := by exact_mod_cast h₆
    omega
  ext i
  change l.toReal * (m i : ℝ) = 0
  simp only [h i, Int.cast_zero, mul_zero]

public theorem local_periodized_bump {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {x : Plane} (b : ContDiffBump x) (hb : Metric.closedBall x b.rOut ⊆ cell l) :
    ContDiff ℝ (⊤ : ℕ∞) (periodize l (b.normed volume)) ∧
    IsPeriodic l (periodize l (b.normed volume)) ∧
    EqOn (periodize l (b.normed volume)) (b.normed volume) (cell l) := by
  have hlt' := ENNReal.toReal_pos hl.ne' hlt.ne
  refine ⟨Profile.contDiff_periodize hl b.contDiff_normed (R := ‖x‖ + b.rOut) ?_,
    fun _ ha y => WeightAux.periodize_add_lattice l _ y ha, ?_⟩
  · intro y hy
    apply Function.notMem_support.mp
    rw [b.support_normed_eq]
    intro hball
    have h := norm_add_le (y - x) x
    rw [sub_add_cancel] at h
    rw [Metric.mem_ball, dist_eq_norm] at hball
    linarith only [hy, h, hball]
  · intro y hy
    let z : lattice l := ⟨0, ⟨0, by ext i; simp⟩⟩
    unfold periodize
    rw [tsum_eq_single z, show (z : Plane) = 0 from rfl, sub_zero]
    intro β hβ
    apply Function.notMem_support.mp
    rw [b.support_normed_eq]
    intro hball
    exact hβ (Subtype.ext (sub_lattice_eq_zero_of_mem_cell hlt' hlt hy β.2
      (hb (Metric.ball_subset_closedBall hball))))

private noncomputable def axis : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun _ _

private noncomputable def D (a : Plane) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x a

private theorem smooth_D (a : Plane) {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (D a f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem compact_D (a : Plane) {f : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (D a f) :=
  (hf.fderiv (𝕜 := ℝ)).comp_left (g := fun w : Plane →L[ℝ] ℝ => w a) (by simp)

private theorem D_D_eq (a : Plane) {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Plane) : D a (D a f) x = iteratedFDeriv ℝ 2 f x ![a, a] := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top 1) x
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp only [D, iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  congr 2

private theorem integral_mul_D_eq_neg {u f : Plane → ℝ} (a : Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) :
    ∫ x, u x * D a f x = - ∫ x, D a u x * f x := by
  have huv := hu.continuous
  have hfv := hf.continuous
  have hi (g h : Plane → ℝ) (hg : Continuous g) (hh : Continuous h) (hc : HasCompactSupport h) :
      Integrable (fun x => g x * h x) volume :=
    (hg.mul hh).integrable_of_hasCompactSupport hc.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi _ _ (smooth_D a hu).continuous hfv hfc)
    (hi _ _ huv (smooth_D a hf).continuous (compact_D a hfc))
    (hi _ _ huv hfv hfc)
    (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)

private theorem integral_laplacian_mul {u f : Plane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) :
    ∫ x, (Δ f) x * u x = ∫ x, f x * (Δ u) x := by
  have he (i : Fin 2) :
      ∫ x, u x * D (axis i) (D (axis i) f) x =
        ∫ x, D (axis i) (D (axis i) u) x * f x := by
    rw [integral_mul_D_eq_neg (axis i) hu (smooth_D _ hf) (compact_D _ hfc),
      integral_mul_D_eq_neg (axis i) (smooth_D _ hu) hf hfc, neg_neg]
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ axis, ← D_D_eq _ hf, ← D_D_eq _ hu,
    Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_comm _ (u _), mul_comm (f _)]
    exact he i
  · intro i _
    exact (hf.continuous.mul (smooth_D _ (smooth_D _ hu)).continuous).integrable_of_hasCompactSupport
      hfc.mul_right
  · intro i _
    exact ((smooth_D _ (smooth_D _ hf)).continuous.mul hu.continuous).integrable_of_hasCompactSupport
      (compact_D _ (compact_D _ hfc)).mul_right

public theorem setIntegral_laplacian_mul_of_eqOn {l : ℝ≥0∞} {u f φ : Plane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ cell l)
    (he : EqOn φ f (cell l)) :
    ∫ x in cell l, (Δ φ) x * u x = ∫ x in cell l, φ x * (Δ u) x := by
  have hφ (x : Plane) (hx : x ∈ cell l) : (Δ φ) x = (Δ f) x := by
    have hm : ∀ᶠ y in 𝓝 x, y ∈ cell l := (isOpen_cell l).mem_nhds hx
    have h : φ =ᶠ[𝓝 x] f := hm.mono fun _ hy => he hy
    have h₁ : iteratedFDeriv ℝ 1 φ =ᶠ[𝓝 x] iteratedFDeriv ℝ 1 f := by
      simp only [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_zero_eq_comp]
      exact ((h.fun_comp _).fderiv (𝕜 := ℝ)).fun_comp _
    have h₂ : iteratedFDeriv ℝ 2 φ x = iteratedFDeriv ℝ 2 f x := by
      simp only [iteratedFDeriv_succ_eq_comp_left (n := 1), Function.comp_apply,
        h₁.fderiv_eq (𝕜 := ℝ)]
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ axis, h₂]
  have hL : Function.support (fun x => (Δ f) x * u x) ⊆ cell l := by
    intro x hx
    by_contra hn
    have hzero : iteratedFDeriv ℝ 2 f x = 0 := by
      have hh := (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) 2).trans hfs
      exact image_eq_zero_of_notMem_tsupport (fun hm => hn (hh hm))
    exact hx (by simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ axis, hzero])
  have hR : Function.support (fun x => f x * (Δ u) x) ⊆ cell l :=
    (Function.support_mul_subset_left _ _).trans (subset_tsupport _ |>.trans hfs)
  have full {g : Plane → ℝ} (hg : Function.support g ⊆ cell l) :
      ∫ x in cell l, g x = ∫ x, g x := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Function.notMem_support.mp fun hxg => hx (hg hxg)
  calc
    _ = ∫ x in cell l, (Δ f) x * u x :=
      setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l) fun x hx => by rw [hφ x hx]
    _ = ∫ x, (Δ f) x * u x := full hL
    _ = ∫ x, f x * (Δ u) x := integral_laplacian_mul hu hf hfc
    _ = ∫ x in cell l, f x * (Δ u) x := (full hR).symm
    _ = _ := setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l) fun x hx => by rw [he hx]

public theorem bump_average_sub_le {l : ℝ≥0∞} {x : Plane}
    (b : ContDiffBump x) (hb : Metric.closedBall x b.rOut ⊆ cell l)
    {f : Plane → ℝ} (hf : Continuous f) {ε : ℝ}
    (hclose : ∀ y ∈ Metric.ball x b.rOut, ‖f y - f x‖ ≤ ε) :
    ‖(∫ y in cell l, b.normed volume y * f y) - f x‖ ≤ ε := by
  let k := b.normed volume
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  have hi : Integrable (fun y => k y * f y) :=
    (b.continuous_normed.mul hf).integrable_of_hasCompactSupport hc.mul_right
  have hk : ∫ y, k y = 1 := b.integral_normed
  have h0 {y : Plane} (hy : y ∉ Metric.ball x b.rOut) : k y = 0 := by
    apply Function.notMem_support.mp
    rwa [b.support_normed_eq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    change k y * f y = 0
    rw [h0 (fun h => hy (hb (Metric.ball_subset_closedBall h))), zero_mul])]
  have he : ∫ y, k y * (f y - f x) = (∫ y, k y * f y) - f x := by
    simp_rw [mul_sub]
    rw [integral_sub hi (b.integrable_normed.mul_const _), integral_mul_const, hk, one_mul]
  rw [← he]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hiε := (b.integrable_normed (μ := volume)).mul_const ε
  have hif : Integrable (fun y => k y * (f y - f x)) volume :=
    (b.continuous_normed.mul (hf.sub continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  refine (integral_mono hif.norm hiε ?_).trans_eq ?_
  · intro y
    change ‖k y * (f y - f x)‖ ≤ k y * ε
    by_cases hy : y ∈ Metric.ball x b.rOut
    · rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ k y from b.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hclose y hy) (b.nonneg_normed y)
    · simp only [h0 hy, zero_mul, norm_zero, le_rfl]
  · rw [integral_mul_const, hk, one_mul]

public theorem bump_average_tendsto {l : ℝ≥0∞} {x : Plane} {b : ℕ → ContDiffBump x}
    (hb : ∀ n, Metric.closedBall x (b n).rOut ⊆ cell l)
    (hsmall : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) {f : Plane → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ y in cell l, (b n).normed volume y * f y) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (by linarith)
  filter_upwards [hsmall.eventually_lt_const hδ] with n hn
  rw [dist_eq_norm]
  exact (bump_average_sub_le (b n) (hb n) hf (ε := ε / 2) (fun y hy => by
    have hh := (hc (Metric.mem_ball.mp hy |>.trans hn)).le
    rwa [dist_eq_norm] at hh)).trans_lt (by linarith)

public theorem exists_cell_bumps {l : ℝ≥0∞} {x : Plane} (hx : x ∈ cell l) :
    ∃ b : ℕ → ContDiffBump x,
      (∀ n, Metric.closedBall x (b n).rOut ⊆ cell l) ∧
        Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hcell⟩ := Metric.isOpen_iff.mp (isOpen_cell l) x hx
  let r (n : ℕ) := ε / 2 * ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let b (n : ℕ) : ContDiffBump x := ⟨r n / 2, r n, by positivity, by linarith only [hr n]⟩
  refine ⟨b, fun n => (Metric.closedBall_subset_ball ?_).trans hcell, ?_⟩
  · have hh : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hR : r n ≤ ε / 2 := by
      simpa only [r, mul_one] using mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ε / 2)
    exact hR.trans_lt (by linarith)
  · change Tendsto r atTop (𝓝 0)
    simpa only [r, Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul (ε / 2)

private theorem exists_sub_mem_closed_cell {l : ℝ≥0∞} (hl : 0 < l.toReal) (hlt : l < ⊤)
    (x : Plane) : ∃ a ∈ lattice l, x - a ∈ closure (cell l) := by
  let m (i : Fin 2) : ℤ := ⌊x i / l.toReal + 1 / 2⌋
  let a : Plane := l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))
  have hs (i : Fin 2) : |(x - a) i| ≤ l.toReal / 2 := by
    have hh := Int.floor_le (x i / l.toReal + 1 / 2)
    have hh' := Int.lt_floor_add_one (x i / l.toReal + 1 / 2)
    have h₁ := mul_le_mul_of_nonneg_right hh hl.le
    have h₂ := mul_lt_mul_of_pos_right hh' hl
    have he : (x i / l.toReal + 1 / 2) * l.toReal = x i + l.toReal / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hl.ne']
      ring
    rw [he] at h₁ h₂
    change |x i - l.toReal * (m i : ℝ)| ≤ _
    change (m i : ℝ) * l.toReal ≤ x i + l.toReal / 2 at h₁
    change x i + l.toReal / 2 < ((m i : ℝ) + 1) * l.toReal at h₂
    exact abs_le.2 ⟨by linarith only [h₁], by linarith only [h₂]⟩
  refine ⟨a, ⟨m, rfl⟩, ?_⟩
  let R (n : ℕ) : ℝ := 1 - ((n : ℝ) + 1)⁻¹
  have hR (n : ℕ) : 0 ≤ R n :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hR' (n : ℕ) : R n < 1 := by dsimp [R]; exact sub_lt_self _ (by positivity)
  have ht : Tendsto R atTop (𝓝 1) := by
    simpa only [R, Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  refine mem_closure_of_tendsto (f := fun n => R n • (x - a))
    (by simpa only [one_smul] using ht.smul (tendsto_const_nhds (x := x - a))) (Eventually.of_forall fun n i => ?_)
  rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff hl]
  change 2 * |R n * (x - a) i| < _
  rw [abs_mul, abs_of_nonneg (hR n)]
  have hh := mul_le_mul_of_nonneg_left (hs i) (hR n)
  have hstrict := mul_lt_mul_of_pos_right (hR' n) (half_pos hl)
  linarith only [hh, hstrict]

public theorem eq_of_eqOn_cell {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfp : IsPeriodic l f) (hgp : IsPeriodic l g) (he : EqOn f g (cell l)) :
    f = g := by
  funext x
  obtain ⟨a, ha, hx⟩ := exists_sub_mem_closed_cell (ENNReal.toReal_pos hl.ne' hlt.ne) hlt x
  have h : f (x - a) = g (x - a) := closure_minimal he (isClosed_eq hf hg) hx
  rw [← sub_add_cancel x a, hfp a ha, hgp a ha, h]

end KPZ.Foundations.FlowExistence
