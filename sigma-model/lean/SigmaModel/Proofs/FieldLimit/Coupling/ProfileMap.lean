module

public import SigmaModel.Statements.FieldLimit.Weights
public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Defs.Gradient
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Linear field tests on integrable profiles, L7890–L7898 and L8155. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldCouplingProof

private theorem integral_anchorWeight {h : E2 → ℝ} (hh : IsAnchorWeight h) : Integrable h := by
  by_contra hn
  have he := integral_undef hn
  rw [hh.integral] at he
  exact one_ne_zero he

/-- The integrable profile domain of the localized field test. -/
def integrableProfiles : Submodule ℝ (E2 → ℝ) where
  carrier := {f | Integrable f volume}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun {f g} (hf : Integrable f volume) (hg : Integrable g volume) => hf.add hg
  smul_mem' := fun c f (hf : Integrable f volume) => hf.const_mul c

theorem localize_integrable {ζ h : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hh : IsAnchorWeight h) (m : ℝ) {f : E2 → ℝ} (hf : Integrable f) :
    Integrable (fieldLocalize ζ h m f) := by
  let cut : E2 → ℝ := fun x => ζ (m⁻¹ • x)
  have hc : Continuous cut := hζ.smooth.continuous.comp
    (show Continuous (fun x : E2 => m⁻¹ • x) by fun_prop)
  have hi : Integrable (cut * f) := by
    apply hf.mono (hc.measurable.aestronglyMeasurable.mul hf.1)
    exact ae_of_all _ fun x => by
      rw [Pi.mul_apply, norm_mul]
      have h := hζ.unitInterval (m⁻¹ • x)
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_of_nonneg h.1]; exact h.2)
  change Integrable (cut * f + fun x => (∫ y, (1 - cut y) * f y) * h x)
  exact hi.add ((integral_anchorWeight hh).const_mul _)

theorem localize_tail_integrable {ζ : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (m : ℝ) {f : E2 → ℝ} (hf : Integrable f) :
    Integrable (fun y => (1 - ζ (m⁻¹ • y)) * f y) := by
  apply hf.mono
  · exact ((continuous_const.sub
      (hζ.smooth.continuous.comp
        (show Continuous (fun x : E2 => m⁻¹ • x) by fun_prop))).aestronglyMeasurable.mul hf.1)
  · exact ae_of_all _ fun x => by
      rw [norm_mul]
      have h := hζ.unitInterval (m⁻¹ • x)
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_of_nonneg (by linarith [h.2])]
        linarith [h.1])

theorem localize_add {ζ h : E2 → ℝ} (hζ : IsFieldCutoff ζ) (m : ℝ)
    {f g : E2 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    fieldLocalize ζ h m (f + g) = fieldLocalize ζ h m f + fieldLocalize ζ h m g := by
  have he : (fun y => (1 - ζ (m⁻¹ • y)) * (f + g) y) =
      (fun y => (1 - ζ (m⁻¹ • y)) * f y) + (fun y => (1 - ζ (m⁻¹ • y)) * g y) := by
    ext y
    simp only [Pi.add_apply]
    ring
  ext x
  unfold fieldLocalize
  rw [he]
  have hsum : (∫ y, ((fun y => (1 - ζ (m⁻¹ • y)) * f y) +
      (fun y => (1 - ζ (m⁻¹ • y)) * g y)) y) =
      (∫ y, (1 - ζ (m⁻¹ • y)) * f y) + ∫ y, (1 - ζ (m⁻¹ • y)) * g y :=
    integral_add (localize_tail_integrable hζ m hf) (localize_tail_integrable hζ m hg)
  rw [hsum]
  simp only [Pi.add_apply]
  ring

theorem localize_smul (ζ h : E2 → ℝ) (m c : ℝ) (f : E2 → ℝ) :
    fieldLocalize ζ h m (c • f) = c • fieldLocalize ζ h m f := by
  have he : (fun y => (1 - ζ (m⁻¹ • y)) * (c • f) y) =
      fun y => c * ((1 - ζ (m⁻¹ • y)) * f y) := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  ext x
  unfold fieldLocalize
  rw [he, integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem localize_support {ζ h : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hh : IsAnchorWeight h) {m : ℝ} (hm : 1 ≤ m) (f : E2 → ℝ)
    (x : E2) (hx : 2 * m < ‖x‖) : fieldLocalize ζ h m f x = 0 := by
  have hm' : 0 < m := by linarith
  have hx' : 2 < ‖m⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm'.le), inv_mul_eq_div,
      lt_div_iff₀ hm']
    exact hx
  have hz := hh.support x (by linarith : 1 < ‖x‖)
  simp [fieldLocalize, hζ.zero _ hx', hz]

/-- All localized profiles use a common finite set of lattice cells, even
when the profiles vary with time. -/
theorem finite_fieldWeight_support {ζ h : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hh : IsAnchorWeight h) {m : ℝ} (hm : 1 ≤ m) :
    ∃ I : Finset Lattice, ∀ (f : E2 → ℝ) z, z ∉ I →
      fieldWeight m⁻¹ (fieldLocalize ζ h m f) z = 0 := by
  classical
  let M : ℤ := ⌈2 * m ^ 2 + 1⌉
  let Q : Set Lattice := {z | ∀ i, z i ∈ Icc (-M) M}
  have hQ : Q.Finite := by
    have he : Q = Set.univ.pi (fun _ : Fin 2 => Icc (-M) M) := by
      ext z
      change (∀ i, z i ∈ Icc (-M) M) ↔ ∀ i ∈ Set.univ, z i ∈ Icc (-M) M
      simp only [Set.mem_univ, true_implies]
    rw [he]
    exact Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine ⟨hQ.toFinset, ?_⟩
  intro f z hz
  unfold fieldWeight Bg.cellMass
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  apply localize_support hζ hh hm f x
  by_contra h
  have hx' : ‖x‖ ≤ 2 * m := le_of_not_gt h
  apply hz
  rw [hQ.mem_toFinset]
  intro i
  have hm' : 0 < m := by linarith
  have hi := hx i
  simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hi
  have hb := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at hb
  have hxlo : -(2 * m) ≤ x i := by linarith [neg_abs_le (x i)]
  have hxhi : x i ≤ 2 * m := by linarith [le_abs_self (x i)]
  have h1 : (z i : ℝ) ≤ m * x i := by
    have := mul_le_mul_of_nonneg_left hi.1 hm'.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm'.ne', one_mul] at this
  have h2 : m * x i < (z i : ℝ) + 1 := by
    have := mul_lt_mul_of_pos_left hi.2 hm'
    rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hm'.ne', one_mul] at this
  have hM : 2 * m ^ 2 + 1 ≤ (M : ℝ) := Int.le_ceil _
  constructor
  · have : -(M : ℝ) ≤ (z i : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hxlo hm'.le]
    exact_mod_cast this
  · have : (z i : ℝ) ≤ (M : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hxhi hm'.le]
    exact_mod_cast this

section Smooth

variable {t w n L : ℕ} [NeZero L] [NeZero t] [NeZero w]
  {ζ h : E2 → ℝ} {ρ : ℝ → ℝ} {c m : ℝ} {S : ℕ → ℝ} {k : ℕ}

omit [NeZero t] [NeZero w] in
/-- All time-dependent tests are finite linear combinations of the same smooth
spatial functions. -/
theorem fieldSmooth_finite (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) (hm : 1 ≤ m) :
    ∃ I : Finset Lattice, ∀ (f : E2 → ℝ) (q : Site t w → Amb n),
      fieldSmoothAmbient (L := L) ρ c S k m ζ h f q =
        Real.sqrt (S k) • ∑ z ∈ I, fieldWeight m⁻¹ (fieldLocalize ζ h m f) z •
          mobDirection (L := L) ρ c S k
            (fun x => q (mobSite (fieldCorner t w (L ^ k) z) x)) := by
  obtain ⟨I, hI⟩ := finite_fieldWeight_support hζ hh hm
  refine ⟨I, fun f q => ?_⟩
  unfold fieldSmoothAmbient
  rw [tsum_eq_sum (s := I) fun z hz => by rw [hI f z hz, zero_smul]]

theorem fieldSmoothAmbient_smooth (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (hm : 1 ≤ m)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (f : E2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fieldSmoothAmbient (t := t) (w := w) (n := n) (L := L) ρ c S k m ζ h f) := by
  obtain ⟨I, hI⟩ := fieldSmooth_finite (t := t) (w := w) (n := n) (L := L)
    (ρ := ρ) (c := c) (S := S) (k := k) hζ hh hm
  rw [funext (hI f)]
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro z _
  apply ContDiff.const_smul
  exact hy.comp (contDiff_pi.mpr fun x => contDiff_apply ℝ (Amb n) _)

omit [NeZero t] [NeZero w] in
theorem fieldSmooth_add (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) (hm : 1 ≤ m)
    {f g : E2 → ℝ} (hf : Integrable f) (hg : Integrable g) (q : Config (Site t w) n) :
    fieldSmooth (L := L) ρ c S k m ζ h (f + g) q =
      fieldSmooth (L := L) ρ c S k m ζ h f q + fieldSmooth (L := L) ρ c S k m ζ h g q := by
  obtain ⟨I, hI⟩ := fieldSmooth_finite (t := t) (w := w) (n := n) (L := L)
    (ρ := ρ) (c := c) (S := S) (k := k) hζ hh hm
  simp only [fieldSmooth, hI, localize_add hζ m hf hg, fieldWeight, Bg.cellMass]
  simp_rw [integral_add' (localize_integrable hζ hh m hf).integrableOn
    (localize_integrable hζ hh m hg).integrableOn, add_smul, Finset.sum_add_distrib]
  rw [smul_add]

omit [NeZero t] [NeZero w] in
theorem fieldSmooth_smul (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) (hm : 1 ≤ m)
    (a : ℝ) (f : E2 → ℝ) (q : Config (Site t w) n) :
    fieldSmooth (L := L) ρ c S k m ζ h (a • f) q =
      a • fieldSmooth (L := L) ρ c S k m ζ h f q := by
  obtain ⟨I, hI⟩ := fieldSmooth_finite (t := t) (w := w) (n := n) (L := L)
    (ρ := ρ) (c := c) (S := S) (k := k) hζ hh hm
  simp only [fieldSmooth, hI, localize_smul, fieldWeight, Bg.cellMass]
  simp_rw [Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- The field tests have a real-linear extension to all profiles in the
complex L² carrier; the extension agrees with the displayed smooth tests
on every integrable profile. -/
theorem fieldSmooth_L2_linear (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) (hm : 1 ≤ m)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] (i : Fin n) :
    ∃ Y : (E2 → ℝ) →ₗ[ℝ] FunL2 μ, ∀ f, Integrable f →
      (Y f : Config (Site t w) n → ℂ) =ᵐ[μ]
        fun q => (fieldSmooth (L := L) ρ c S k m ζ h f q i : ℂ) := by
  let F (f : E2 → ℝ) : Config (Site t w) n → ℂ :=
    fun q => (fieldSmooth (L := L) ρ c S k m ζ h f q i : ℂ)
  have hmem (f : E2 → ℝ) : MemLp (F f) 2 μ := by
    apply Continuous.memLp_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    have hc : Continuous (fieldSmooth (t := t) (w := w) (L := L) ρ c S k m ζ h f) :=
      (fieldSmoothAmbient_smooth hζ hh hm hy f).continuous.comp
        (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))
    exact Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp hc)
  let Y₀ : integrableProfiles →ₗ[ℝ] FunL2 μ :=
    { toFun := fun f => (hmem f.val).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hmem (f + g).val).coeFn_toLp, (hmem f.val).coeFn_toLp,
          (hmem g.val).coeFn_toLp,
          Lp.coeFn_add ((hmem f.val).toLp _) ((hmem g.val).toLp _)] with q hfg hf hg hsum
        rw [hsum]
        rw [Pi.add_apply, hfg, hf, hg]
        change F (f.val + g.val) q = F f.val q + F g.val q
        simp only [F, fieldSmooth_add hζ hh hm f.property g.property, PiLp.add_apply,
          Complex.ofReal_add]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [(hmem (a • f).val).coeFn_toLp, (hmem f.val).coeFn_toLp,
          Lp.coeFn_smul a ((hmem f.val).toLp _)] with q hsf hf hs
        simp only [RingHom.id_apply]
        rw [hs, Pi.smul_apply, hsf, hf]
        change F (a • f.val) q = a • F f.val q
        simp only [F, fieldSmooth_smul hζ hh hm, PiLp.smul_apply, Complex.ofReal_mul,
          smul_eq_mul, Complex.real_smul] }
  obtain ⟨Y, hY⟩ := LinearMap.exists_extend Y₀
  refine ⟨Y, fun f hf => ?_⟩
  have h := LinearMap.congr_fun hY ⟨f, hf⟩
  change Y f = (hmem f).toLp _ at h
  rw [h]
  exact (hmem f).coeFn_toLp

/-- A bounded, real-linear test on zero-mass integrable profiles extends to
an L¹ bound on all integrable profiles when one unit-mass test is fixed. -/
theorem integrable_linear_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Y : (E2 → ℝ) →ₗ[ℝ] F) (h : E2 → ℝ) (hh : Integrable h)
    (hhn : ∀ x, 0 ≤ h x) (hmass : (∫ x, h x) = 1) (C : ℝ) (hC : 0 ≤ C)
    (hzero : ∀ f, Integrable f → (∫ x, f x) = 0 → ‖Y f‖ ≤ C * ∫ x, |f x|) :
    ∀ f, Integrable f → ‖Y f‖ ≤ (2 * C + ‖Y h‖) * ∫ x, |f x| := by
  intro f hf
  let a := ∫ x, f x
  let g := f - a • h
  have hmassg : (∫ x, g x) = 0 := by
    unfold g
    rw [integral_sub' hf (show Integrable (a • h) from hh.const_mul a)]
    change a - (∫ x, a * h x) = 0
    rw [integral_const_mul, hmass, mul_one]
    simp [a]
  have hgi : Integrable g := hf.sub (hh.const_mul _)
  have hg_bound : (∫ x, |g x|) ≤ 2 * ∫ x, |f x| := by
    calc
      _ ≤ ∫ x, |f x| + |a| * h x := by
        refine integral_mono hgi.abs (hf.abs.add (hh.const_mul _)) fun x => ?_
        change |f x - a * h x| ≤ _
        exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (hhn x)])
      _ = (∫ x, |f x|) + |a| := by
        rw [integral_add hf.abs (hh.const_mul _), integral_const_mul, hmass, mul_one]
      _ ≤ _ := by
        dsimp [a]
        linarith [abs_integral_le_integral_abs (μ := volume) (f := f)]
  have he : Y f = Y g + a • Y h := by
    simp [g]
  rw [he]
  calc
    _ ≤ ‖Y g‖ + ‖a • Y h‖ := norm_add_le _ _
    _ ≤ C * (2 * ∫ x, |f x|) + (∫ x, |f x|) * ‖Y h‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add ((hzero g hgi hmassg).trans (mul_le_mul_of_nonneg_left hg_bound hC))
        (mul_le_mul_of_nonneg_right (abs_integral_le_integral_abs (f := f)) (norm_nonneg _))
    _ = _ := by ring

end Smooth

end SigmaModel.FieldCouplingProof
