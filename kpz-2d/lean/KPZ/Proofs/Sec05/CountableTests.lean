module

import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Statements.Sec05.Comparison
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Countable families of periodic tests

The families are chosen before the measures. The compact-open topology suffices
for passing to the integrals because the tests share a uniform bound.
For measurable tests, bounded continuous approximation on the torus followed by
Fourier approximation gives smooth periodic tests in the same unit ball.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology ContDiff

namespace KPZ

private theorem integral_tendsto_of_bounded {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {g : ℕ → α → ℝ} {f : α → ℝ}
    (hg : ∀ k, Measurable (g k)) {M : ℝ} (hb : ∀ k x, ‖g k x‖ ≤ M)
    (ht : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (f x))) :
    Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun k => (hg k).aestronglyMeasurable) (integrable_const M)
    (fun k => ae_of_all _ (hb k)) (ae_of_all _ ht)

private theorem exists_pointwise_approx {α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] [SecondCountableTopology α]
    (S : Set C(α, ℝ)) (hS : S.Nonempty) :
    ∃ G : ℕ → S, ∀ f : S, ∃ k : ℕ → ℕ,
      ∀ x, Tendsto (fun j => (G (k j)).1 x) atTop (𝓝 (f.1 x)) := by
  let : Nonempty S := hS.to_subtype
  refine ⟨denseSeq S, fun f => ?_⟩
  have hf := denseRange_denseSeq S f
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hf
  choose k hk using hu
  refine ⟨k, fun x => ?_⟩
  have hc : Continuous (fun g : S => g.1 x) :=
    (continuous_eval_const x).comp continuous_subtype_val
  have h := (hc.tendsto f).comp ht
  simpa only [Function.comp_def, hk] using h

private theorem star_countable (l : ℝ≥0∞) (n : ℕ) :
    ∃ F : ℕ → (Fin n → Plane) → ℝ, (∀ k, F k ∈ starTests l n) ∧
      ∀ A : Measure (Fin n → Plane), IsFiniteMeasure A →
      ∀ φ : (Fin n → Plane) → ℝ, Measurable φ → (∃ C, ∀ X, |φ X| ≤ C) →
        ⨆ f ∈ starTests l n, ‖∫ X, f X * φ X ∂A‖ₑ = ⨆ k, ‖∫ X, F k X * φ X ∂A‖ₑ := by
  let S : Set C(Fin n → Plane, ℝ) := {g | (g : (Fin n → Plane) → ℝ) ∈ starTests l n}
  have hz : (0 : C(Fin n → Plane, ℝ)) ∈ S := by
    change (fun _ : Fin n → Plane => (0 : ℝ)) ∈ starTests l n
    exact ⟨contDiff_const, fun _ _ _ => rfl, by simp [starNorm]⟩
  obtain ⟨G, hG⟩ := exists_pointwise_approx S ⟨0, hz⟩
  refine ⟨fun k => (G k).1, fun k => (G k).2, ?_⟩
  rintro A hA φ hφ ⟨M, hM⟩
  have hb (g : S) (x : Fin n → Plane) : ‖g.1 x‖ ≤ 1 := by
    have hg : starNorm l (g.1 : (Fin n → Plane) → ℝ) ≤ 1 := g.2.2.2
    have h := (le_iSup (fun y => ‖g.1 y‖ₑ) x).trans
      ((le_self_add (α := ℝ≥0∞)).trans hg)
    rw [← enorm_one (G := ℝ), enorm_le_iff_norm_le, norm_one] at h
    exact h
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    let g : S := ⟨⟨f, hf.1.continuous⟩, hf⟩
    obtain ⟨k, hk⟩ := hG g
    have ht := integral_tendsto_of_bounded A
      (fun j => (G (k j)).1.continuous.measurable.mul hφ)
      (fun j x => by
        change ‖(G (k j)).1 x * φ x‖ ≤ M
        rw [norm_mul, Real.norm_eq_abs (φ x)]
        exact (mul_le_mul_of_nonneg_right (hb (G (k j)) x) (abs_nonneg _)).trans
          (by simpa only [one_mul] using hM x))
      (fun x => (hk x).mul tendsto_const_nhds)
    exact le_of_tendsto (continuous_enorm.continuousAt.tendsto.comp ht)
      (Eventually.of_forall fun j => le_iSup (fun i => ‖∫ x, (G i).1 x * φ x ∂A‖ₑ) (k j))
  · exact iSup_le fun k => le_iSup₂ (f := fun f _ => ‖∫ x, f x * φ x ∂A‖ₑ) (⇑(G k).1) (G k).2

private noncomputable def project (a : ℝ) {n : ℕ} (X : Fin n → Plane) :
    UnitAddTorus (Fin n × Fin 2) :=
  fun i => ((X i.1 i.2 / a : ℝ) : UnitAddCircle)

private noncomputable def representative (a : ℝ) {n : ℕ}
    (z : UnitAddTorus (Fin n × Fin 2)) : Fin n → Plane :=
  fun i => WithLp.toLp 2 fun j => a * (AddCircle.equivIoc 1 0 (z (i, j))).1

private theorem project_rep {a : ℝ} (ha : a ≠ 0) {n : ℕ}
    (z : UnitAddTorus (Fin n × Fin 2)) : project a (representative a z) = z := by
  funext i
  change ((a * (AddCircle.equivIoc 1 0 (z i)).1 / a : ℝ) : UnitAddCircle) = z i
  rw [mul_comm, mul_div_cancel_right₀ _ ha]
  exact AddCircle.coe_equivIoc

private theorem measurable_rep (a : ℝ) (n : ℕ) :
    Measurable (representative a (n := n)) := by
  refine measurable_pi_iff.mpr fun i => (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun j => measurable_const.mul ?_)
  exact (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable).comp
    (measurable_pi_apply (i, j))

private theorem continuous_project (a : ℝ) (n : ℕ) :
    Continuous (project a (n := n)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp
    (Continuous.div_const ((PiLp.continuous_apply (p := 2)
      (β := fun _ : Fin 2 => ℝ) i.2).comp (continuous_apply i.1)) a)

private theorem eq_of_project_eq {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {n : ℕ}
    {f : (Fin n → Plane) → ℝ} (hf : IsPeriodicTest l f)
    {X Y : Fin n → Plane} (h : project l.toReal X = project l.toReal Y) : f X = f Y := by
  have hd (i : Fin n) (j : Fin 2) :
      ∃ m : ℤ, (m : ℝ) * l.toReal = X i j - Y i j := by
    have hh := congrFun h (i,j)
    change ((X i j / l.toReal : ℝ) : UnitAddCircle) =
      ((Y i j / l.toReal : ℝ) : UnitAddCircle) at hh
    have hz : (((X i j / l.toReal - Y i j / l.toReal : ℝ)) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hh, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one, ← sub_div] at hm
    exact (eq_div_iff hl).mp hm
  have hp (i : Fin n) : (X - Y) i ∈ lattice l := by
    choose m hm using hd i
    refine ⟨m, ?_⟩
    ext j
    change l.toReal * (m j : ℝ) = X i j - Y i j
    rw [mul_comm, hm]
  simpa only [add_comm Y, sub_add_cancel] using hf (X - Y) hp Y

private theorem periodic_pullback {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {n : ℕ}
    (g : UnitAddTorus (Fin n × Fin 2) → ℝ) :
    IsPeriodicTest l (g ∘ project l.toReal) := by
  rintro β hβ X
  apply congrArg g
  funext i
  obtain ⟨m, hm⟩ := hβ i.1
  have hb : β i.1 i.2 = l.toReal * (m i.2 : ℝ) :=
    (congrArg (fun v : Plane => v i.2) hm).symm
  change (((X i.1 i.2 + β i.1 i.2) / l.toReal : ℝ) : UnitAddCircle) =
    ((X i.1 i.2 / l.toReal : ℝ) : UnitAddCircle)
  rw [hb, add_div, mul_comm l.toReal, mul_div_cancel_right₀ _ hl, AddCircle.coe_add]
  have hz : (((m i.2 : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m i.2, by rw [zsmul_eq_mul, mul_one]⟩
  rw [hz, add_zero]

private theorem smooth_fourier {n : ℕ} (a : ℝ)
    (g : C(UnitAddTorus (Fin n × Fin 2), ℂ))
    (hg : g ∈ Submodule.span ℂ (Set.range UnitAddTorus.mFourier)) :
    ContDiff ℝ ∞ (g ∘ project a) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, rfl⟩ := hg
    change ContDiff ℝ ∞ (fun X => ∏ i, fourier (m i) (project a X i))
    simp only [project, fourier_coe_apply]
    apply contDiff_prod
    intro i _
    have h : ContDiff ℝ ∞ (fun X : Fin n → Plane => X i.1 i.2 / a) :=
      (((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) i.2).contDiff).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Plane) i.1).contDiff).div_const a
    have hc := Complex.ofRealCLM.contDiff.comp h
    have hexp : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
    exact (hexp.restrict_scalars ℝ).comp
      ((contDiff_const.mul hc).div_const _)
  | zero => exact contDiff_const
  | add g h _ _ hg hh => exact hg.add hh
  | smul c g _ hg => exact contDiff_const.mul hg

private theorem smooth_approx {n : ℕ} (a : ℝ)
    (g : C(UnitAddTorus (Fin n × Fin 2), ℝ)) (hg : ∀ z, |g z| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C(UnitAddTorus (Fin n × Fin 2), ℝ),
      ContDiff ℝ ∞ (h ∘ project a) ∧ (∀ z, |h z| ≤ 1) ∧
        ∀ z, |h z - g z| ≤ 2 * ε := by
  let gc : C(UnitAddTorus (Fin n × Fin 2), ℂ) :=
    ⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hc : gc ∈ closure (↑(Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin n × Fin 2)))) :
      Set C(UnitAddTorus (Fin n × Fin 2), ℂ)) := by
    change gc ∈ (Submodule.span ℂ (range UnitAddTorus.mFourier)).topologicalClosure
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp hc ε hε
  have hd' (z) : |(u z).re - g z| ≤ ε := by
    have hv := (u - gc).norm_coe_le_norm z
    rw [← dist_eq_norm] at hv
    have hd₁ : dist u gc < ε := by rwa [dist_comm]
    have ht := (Complex.abs_re_le_norm (u z - gc z)).trans (hv.trans hd₁.le)
    exact ht
  let h : C(UnitAddTorus (Fin n × Fin 2), ℝ) :=
    ⟨fun z => (u z).re / (1 + ε), (Complex.continuous_re.comp u.continuous).div_const _⟩
  have he : 0 < 1 + ε := by linarith
  have hb (z) : |(u z).re| ≤ 1 + ε := by
    calc
      |(u z).re| = |((u z).re - g z) + g z| := by rw [sub_add_cancel]
      _ ≤ |(u z).re - g z| + |g z| := abs_add_le _ _
      _ ≤ 1 + ε := by linarith [hd' z, hg z]
  refine ⟨h, ?_, ?_, ?_⟩
  · have hs := smooth_fourier a u hu
    exact (Complex.reCLM.contDiff.comp hs).div_const _
  · intro z
    change |(u z).re / (1 + ε)| ≤ 1
    rw [abs_div, abs_of_pos he, div_le_iff₀ he, one_mul]
    exact hb z
  · intro z
    change |(u z).re / (1 + ε) - g z| ≤ 2 * ε
    have hm : |ε * g z| ≤ ε := by
      rw [abs_mul, abs_of_pos hε]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg z) hε.le
    rw [div_sub' he.ne', abs_div, abs_of_pos he, div_le_iff₀ he]
    calc
      |(u z).re - (1 + ε) * g z| = |((u z).re - g z) - ε * g z| := by ring_nf
      _ ≤ |(u z).re - g z| + |ε * g z| := abs_sub _ _
      _ ≤ 2 * ε * (1 + ε) := by nlinarith [hd' z, sq_nonneg ε]

private theorem clipped_error {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    |x - max (-1) (min 1 y)| ≤ |x - y| := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  rcases le_or_gt y 1 with hy | hy
  · rw [min_eq_right hy]
    rcases le_or_gt (-1 : ℝ) y with hy' | hy'
    · rw [max_eq_right hy']
    · rw [max_eq_left hy'.le, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_left hy.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

private theorem torus_l1_approx {n : ℕ} (a : ℝ)
    (μ : Measure (UnitAddTorus (Fin n × Fin 2))) [IsFiniteMeasure μ]
    {f : UnitAddTorus (Fin n × Fin 2) → ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : C(UnitAddTorus (Fin n × Fin 2), ℝ),
      ContDiff ℝ ∞ (h ∘ project a) ∧ (∀ z, |h z| ≤ 1) ∧
        (∫ z, |f z - h z| ∂μ) ≤ δ := by
  obtain ⟨u, hu, hi⟩ :=
    (Trial.integrable_bounded (μ := μ) hf hb).exists_boundedContinuous_integral_sub_le
      (show 0 < δ / 2 by positivity)
  let g : C(UnitAddTorus (Fin n × Fin 2), ℝ) :=
    ⟨fun z => max (-1) (min 1 (u z)), continuous_const.max (continuous_const.min u.continuous)⟩
  have hg (z) : |g z| ≤ 1 := abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let ε := δ / (4 * (μ.real univ + 1))
  have hmass : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨h, hs, hh, hd⟩ := smooth_approx a g hg hε
  refine ⟨h, hs, hh, ?_⟩
  have ha (z) : |f z - h z| ≤ ‖f z - u z‖ + 2 * ε := calc
    |f z - h z| = |(f z - g z) - (h z - g z)| := by ring_nf
    _ ≤ |f z - g z| + |h z - g z| := abs_sub _ _
    _ ≤ _ := by
      refine add_le_add ?_ (hd z)
      change |f z - max (-1) (min 1 (u z))| ≤ ‖f z - u z‖
      rw [Real.norm_eq_abs]
      exact clipped_error (hb z) (u z)
  have he : 2 * ε * μ.real univ ≤ δ / 2 := by
    dsimp [ε]
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc
    (∫ z, |f z - h z| ∂μ) ≤ ∫ z, ‖f z - u z‖ + 2 * ε ∂μ :=
      integral_mono
        (((Trial.integrable_bounded hf hb).sub
          (Trial.integrable_bounded h.continuous.measurable hh)).abs)
        (((Trial.integrable_bounded hf hb).sub hi).norm.add (integrable_const _)) ha
    _ = (∫ z, ‖f z - u z‖ ∂μ) + μ.real univ * (2 * ε) := by
      have hdif : Integrable (fun z => ‖f z - u z‖) μ :=
        ((Trial.integrable_bounded hf hb).sub hi).norm
      rw [integral_add hdif (integrable_const (2 * ε)),
        integral_const, smul_eq_mul]
    _ ≤ δ := by linarith [hu, he, mul_comm (μ.real univ) (2 * ε)]

private theorem test_integral_error {α : Type*} [MeasurableSpace α]
    {A B : Measure α} [IsFiniteMeasure A] [IsFiniteMeasure B] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) :
    ‖((∫ x, f x ∂A) - ∫ x, f x ∂B) - ((∫ x, g x ∂A) - ∫ x, g x ∂B)‖ ≤
      ∫ x, |f x - g x| ∂(A + B) := by
  have hi (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ :=
    Trial.integrable_bounded hf hfb
  have hj (μ : Measure α) [IsFiniteMeasure μ] : Integrable g μ :=
    Trial.integrable_bounded hg hgb
  have hn (μ : Measure α) [IsFiniteMeasure μ] : Integrable (fun x => |f x - g x|) μ :=
    ((hi μ).sub (hj μ)).abs
  rw [integral_add_measure (hn A) (hn B)]
  have he :
      ((∫ x, f x ∂A) - ∫ x, f x ∂B) - ((∫ x, g x ∂A) - ∫ x, g x ∂B) =
        (∫ x, f x - g x ∂A) - ∫ x, f x - g x ∂B := by
    rw [integral_sub (hi A) (hj A), integral_sub (hi B) (hj B)]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := A) (fun x => f x - g x)
  · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := B) (fun x => f x - g x)

public theorem countableTests : CountableTests.Stmt := by
  intro l n hl ht
  refine ⟨?_, star_countable l n⟩
  have hl₀ : l.toReal ≠ 0 := (ENNReal.toReal_pos hl.ne' ht.ne).ne'
  let S : Set C(Fin n → Plane, ℝ) :=
    {g | (g : (Fin n → Plane) → ℝ) ∈ unitTests l n ∧
      ContDiff ℝ ∞ (g : (Fin n → Plane) → ℝ)}
  have hz : (0 : C(Fin n → Plane, ℝ)) ∈ S := by
    change (fun _ : Fin n → Plane => (0 : ℝ)) ∈ unitTests l n ∧
      ContDiff ℝ ∞ (fun _ : Fin n → Plane => (0 : ℝ))
    exact ⟨⟨measurable_const, fun _ _ _ => rfl, fun _ => by simp⟩, contDiff_const⟩
  obtain ⟨G, hG⟩ := exists_pointwise_approx S ⟨0, hz⟩
  refine ⟨fun k => (G k).1, fun k => (G k).2, ?_⟩
  intro A B hA hB
  let L (f : (Fin n → Plane) → ℝ) : ℝ := (∫ x, f x ∂A) - ∫ x, f x ∂B
  change (⨆ f ∈ unitTests l n, ‖L f‖ₑ) = ⨆ k, ‖L (G k).1‖ₑ
  let R := ⨆ k, ‖L (G k).1‖ₑ
  have hR (g : S) : ‖L g.1‖ₑ ≤ R := by
    obtain ⟨k, hk⟩ := hG g
    have hc (μ : Measure (Fin n → Plane)) [IsFiniteMeasure μ] :=
      integral_tendsto_of_bounded μ (fun j => (G (k j)).2.1.1)
        (fun j x => by rw [Real.norm_eq_abs]; exact (G (k j)).2.1.2.2 x) hk
    exact le_of_tendsto (continuous_enorm.continuousAt.tendsto.comp ((hc A).sub (hc B)))
      (Eventually.of_forall fun j => le_iSup (fun i => ‖L (G i).1‖ₑ) (k j))
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup_le fun k => ?_)
  · let q := project (n := n) l.toReal
    have hq : Measurable q := (continuous_project l.toReal n).measurable
    let fr := f ∘ representative (n := n) l.toReal
    have hfr : Measurable fr := hf.1.comp (measurable_rep l.toReal n)
    have hrf (x) : fr (q x) = f x :=
      eq_of_project_eq hl₀ hf.2.1 (project_rep hl₀ (q x))
    let μ := (A + B).map q
    let : IsFiniteMeasure μ := (A + B).isFiniteMeasure_map q
    refine ENNReal.le_of_forall_pos_le_add fun ε he _ => ?_
    have he' : 0 < (ε : ℝ) := he
    obtain ⟨h, hs, hb, hi⟩ := torus_l1_approx l.toReal μ hfr
      (fun z => hf.2.2 (representative l.toReal z)) he'
    let g : C(Fin n → Plane, ℝ) := h.comp ⟨q, continuous_project l.toReal n⟩
    have hg : g ∈ S :=
      ⟨⟨g.continuous.measurable, periodic_pullback hl₀ h, fun x => hb (q x)⟩, hs⟩
    have herr : (∫ x, |f x - g x| ∂(A + B)) ≤ ε.toReal := by
      have hm : Measurable (fun z => |fr z - h z|) :=
        continuous_abs.measurable.comp (hfr.sub h.continuous.measurable)
      have hm' := integral_map (μ := A + B) hq.aemeasurable hm.aestronglyMeasurable
      calc
        (∫ x, |f x - g x| ∂(A + B)) = ∫ x, |fr (q x) - h (q x)| ∂(A + B) :=
          integral_congr_ae (ae_of_all _ fun x => by
            change |f x - g x| = |fr (q x) - h (q x)|
            rw [hrf]
            rfl)
        _ = ∫ z, |fr z - h z| ∂μ := hm'.symm
        _ ≤ ε := hi
    have hd := (test_integral_error (A := A) (B := B) hf.1
      g.continuous.measurable hf.2.2 hg.1.2.2).trans herr
    have hd' : ‖L f - L g‖ₑ ≤ ε := by
      rw [← ENNReal.ofReal_coe_nnreal (p := ε)]
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hd
    calc
      ‖L f‖ₑ = ‖(L f - L g) + L g‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖L f - L g‖ₑ + ‖L g‖ₑ := enorm_add_le _ _
      _ ≤ ε + R := add_le_add hd' (hR ⟨g, hg⟩)
      _ = R + ε := add_comm _ _
  · exact le_iSup₂ (f := fun f _ => ‖L f‖ₑ) (⇑(G k).1) (G k).2.1

end KPZ
