module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Smoothing

/-!
# The smoothed function and its jets (P2:L1736, L1760)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

`smooth w F q` is the average of `F` against the product of the normalized cap kernels at `q`.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CapSmooth

variable {n : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]

/-- The average of `F` against the product of the normalized kernels at `q`. -/
@[expose] noncomputable def smooth (w : ℝ) (F : Config X n → ℝ) (q : X → Amb n) : ℝ :=
  ∫ p : Config X n, F p * ∏ x, cap w (q x) (p x : Amb n) / capMass n w ∂productUnif X n

omit [Fintype Y]

theorem isProb_productUnif (hn : 0 < n) : IsProbabilityMeasure (productUnif X n) := by
  have := isProbabilityMeasure_sphUnif hn
  unfold productUnif
  infer_instance

theorem continuous_kernel (w : ℝ) (q : X → Amb n) :
    Continuous fun p : Config X n => ∏ x, cap w (q x) (p x : Amb n) / capMass n w :=
  continuous_finsetProd _ fun x _ =>
    ((continuous_cap_sph w (q x)).comp (continuous_apply x)).div_const _

theorem kernel_nonneg (hn : 0 < n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (q : X → Amb n)
    (p : Config X n) : 0 ≤ ∏ x, cap w (q x) (p x : Amb n) / capMass n w :=
  Finset.prod_nonneg fun _ _ => div_nonneg (cap_nonneg _ _ _) (capMass_pos hn hw hw1).le

theorem integrable_mul_kernel (hn : 0 < n) (w : ℝ) (q : X → Amb n)
    {F : Config X n → ℝ} (hF : Measurable F) (h1 : ∀ p, |F p| ≤ 1) :
    Integrable (fun p => F p * ∏ x, cap w (q x) (p x : Amb n) / capMass n w)
      (productUnif X n) := by
  have := isProb_productUnif (X := X) hn
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_kernel w q)).isBounded.exists_norm_le
  refine Integrable.of_bound (hF.aestronglyMeasurable.mul
    (continuous_kernel w q).aestronglyMeasurable) C (ae_of_all _ fun p => ?_)
  rw [norm_mul, Real.norm_eq_abs (F p)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h1 p)).trans (hC _ (mem_range_self p))

theorem integral_kernel (hn : 0 < n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {q : X → Amb n}
    (hq : ∀ x, ‖q x‖ = 1) :
    (∫ p : Config X n, ∏ x, cap w (q x) (p x : Amb n) / capMass n w ∂productUnif X n) = 1 := by
  have := isProbabilityMeasure_sphUnif hn
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := X) (E := fun _ => Sph n)
    (fun x (p : Sph n) => cap w (q x) (p : Amb n) / capMass n w) (μ := fun _ => sphUnif n)
  refine h.trans (Finset.prod_eq_one fun x _ => ?_)
  have hx : (q x) ∈ Metric.sphere (0 : Amb n) 1 := mem_sphere_zero_iff_norm.mpr (hq x)
  have := integral_cap w (⟨q x, hx⟩ : Sph n)
  change (∫ p : Sph n, cap w (q x) (p : Amb n) ∂sphUnif n) = capMass n w at this
  rw [integral_div, this, div_self (capMass_pos hn hw hw1).ne']

theorem smooth_nonneg (hn : 0 < n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (q : X → Amb n)
    {F : Config X n → ℝ} (hF : ∀ p, 0 ≤ F p) : 0 ≤ smooth w F q :=
  integral_nonneg fun p => mul_nonneg (hF p) (kernel_nonneg hn hw hw1 q p)

theorem smooth_le_one (hn : 0 < n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {q : X → Amb n}
    (hq : ∀ x, ‖q x‖ = 1) {F : Config X n → ℝ} (hF : Measurable F) (h0 : ∀ p, 0 ≤ F p)
    (h1 : ∀ p, F p ≤ 1) : smooth w F q ≤ 1 := by
  have ha : ∀ p, |F p| ≤ 1 := fun p => by rw [abs_of_nonneg (h0 p)]; exact h1 p
  have hk := integrable_mul_kernel hn w q (F := fun _ => (1 : ℝ)) measurable_const
    (fun _ => by simp)
  simp only [one_mul] at hk
  refine (integral_mono (integrable_mul_kernel hn w q hF ha) hk fun p => ?_).trans_eq
    (integral_kernel hn hw hw1 hq)
  exact mul_le_of_le_one_left (kernel_nonneg hn hw hw1 q p) (h1 p)

/-- A nonzero kernel places `p` within `w` of `q` at every site. -/
theorem near_of_kernel_ne_zero {w : ℝ} (hw : 0 < w) {q : X → Amb n} (hq : ∀ x, ‖q x‖ = 1)
    {p : Config X n} (h : (∏ x, cap w (q x) (p x : Amb n) / capMass n w) ≠ 0) (x : X) :
    ‖(p x : Amb n) - q x‖ ≤ w := by
  refine norm_le_of_cap_ne_zero hw (hq x) fun h0 => h ?_
  exact Finset.prod_eq_zero (Finset.mem_univ x) (by rw [h0, zero_div])

theorem smooth_eq_one (hn : 0 < n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {q : X → Amb n}
    (hq : ∀ x, ‖q x‖ = 1) {F : Config X n → ℝ}
    (hF : ∀ p : Config X n, (∀ x, ‖(p x : Amb n) - q x‖ ≤ w) → F p = 1) :
    smooth w F q = 1 := by
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (integral_kernel hn hw hw1 hq)
  by_cases h : (∏ x, cap w (q x) (p x : Amb n) / capMass n w) = 0
  · simp only [h, mul_zero]
  · simp only [hF p (near_of_kernel_ne_zero hw hq h), one_mul]

theorem exists_of_smooth_ne_zero {w : ℝ} (hw : 0 < w) {q : X → Amb n}
    (hq : ∀ x, ‖q x‖ = 1) {F : Config X n → ℝ} (h : smooth w F q ≠ 0) :
    ∃ p : Config X n, (∀ x, ‖(p x : Amb n) - q x‖ ≤ w) ∧ F p ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
  by_cases hk : (∏ x, cap w (q x) (p x : Amb n) / capMass n w) = 0
  · simp only [hk, mul_zero, Pi.zero_apply]
  · simp only [hc p (near_of_kernel_ne_zero hw hq hk), zero_mul, Pi.zero_apply]

/-! ### Rotations and maps of the sites -/

theorem rad_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) : rad (a v) = a (rad v) := by
  rw [rad, rad, a.norm_map, map_smul]

theorem cap_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (w : ℝ) (v p : Amb n) :
    cap w (a v) (a p) = cap w v p := by
  unfold cap
  rw [rad_rot, ← map_sub, a.norm_map]

theorem smooth_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (w : ℝ) {F : Config X n → ℝ} (hF : Measurable F)
    (hn : 0 < n) (q : X → Amb n) :
    smooth w F (fun x => a (q x)) = smooth w (fun p => F (rotConfig a p)) q := by
  have := isProbabilityMeasure_sphUnif hn
  have hm : MeasurePreserving (rotConfig (ι := X) a) (productUnif X n) (productUnif X n) :=
    measurePreserving_pi _ _ fun _ => Bg.SphereUniform.proof n a
  have hc := continuous_kernel w fun x => a (q x)
  unfold smooth
  conv_lhs => rw [← hm.map_eq]
  rw [integral_map hm.measurable.aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change F (rotConfig a p) * (∏ x, cap w (a (q x)) (a (p x : Amb n)) / capMass n w) = _
    simp only [cap_rot]
  · exact (hF.aestronglyMeasurable.mul hc.aestronglyMeasurable)

/-- A function which reads the sites in the range of `f` smooths like a function of them. -/
theorem smooth_comap (hn : 0 < n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {Y : Type*} [Fintype Y]
    {f : Y → X} (hf : Function.Injective f) {G : Config Y n → ℝ} (hG : Measurable G)
    {q : X → Amb n} (hq : ∀ x, ‖q x‖ = 1) :
    smooth w (fun p : Config X n => G (p ∘ f)) q = smooth w G (q ∘ f) := by
  classical
  have := isProbabilityMeasure_sphUnif hn
  obtain ⟨s, hs⟩ : ∃ s : X → Prop, ∀ x, s x ↔ x ∈ Set.range f := ⟨_, fun _ => Iff.rfl⟩
  let e : Y ≃ {x // s x} :=
    (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun x => (hs x).symm)
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : X => sphUnif n) s
  have h2 := (measurePreserving_piCongrLeft (α := fun _ : {x // s x} => Sph n)
    (fun _ : {x // s x} => sphUnif n) e).symm
  have h3 := (h2.prod (MeasurePreserving.id (Measure.pi fun _ : {x // ¬ s x} => sphUnif n))).comp
    h1
  set Φ := Prod.map (MeasurableEquiv.piCongrLeft (fun _ : {x // s x} => Sph n) e).symm
    (id : ({x // ¬ s x} → Sph n) → _) ∘
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => Sph n) s with hΦ
  have hΦ1 : ∀ (p : Config X n) (y : Y), (Φ p).1 y = p (f y) := by
    intro p y
    change (MeasurableEquiv.piCongrLeft (fun _ : {x // s x} => Sph n) e).symm
      (fun x : {x // s x} => p x) y = p (f y)
    rfl
  have hΦ2 : ∀ (p : Config X n) (x : {x // ¬ s x}), (Φ p).2 x = p x := fun _ _ => rfl
  set g1 : Config Y n → ℝ := fun r => G r * ∏ y, cap w (q (f y)) (r y : Amb n) / capMass n w
    with hg1
  set g2 : ({x // ¬ s x} → Sph n) → ℝ :=
    fun r => ∏ x : {x // ¬ s x}, cap w (q x.1) (r x : Amb n) / capMass n w with hg2
  have hsplit : ∀ p : Config X n,
      G (p ∘ f) * (∏ x, cap w (q x) (p x : Amb n) / capMass n w) =
        g1 (Φ p).1 * g2 (Φ p).2 := by
    intro p
    have e1 : (Φ p).1 = p ∘ f := funext (hΦ1 p)
    have e2 : (∏ x, cap w (q x) (p x : Amb n) / capMass n w) =
        (∏ y, cap w (q (f y)) (p (f y) : Amb n) / capMass n w) *
          ∏ x : {x // ¬ s x}, cap w (q x) (p x : Amb n) / capMass n w := by
      rw [← Fintype.prod_subtype_mul_prod_subtype s]
      congr 1
      exact (Equiv.prod_comp e
        fun x : {x // s x} => cap w (q x) (p x : Amb n) / capMass n w).symm
    rw [e2, e1, ← mul_assoc]
    rfl
  have h2one : (∫ r, g2 r ∂Measure.pi fun _ : {x // ¬ s x} => sphUnif n) = 1 :=
    integral_kernel (X := {x // ¬ s x}) hn hw hw1 (q := fun x => q x.1) fun x => hq x.1
  have hg1m : Measurable g1 := hG.mul (continuous_kernel w (q ∘ f)).measurable
  have hg2m : Measurable g2 :=
    (continuous_kernel w fun x : {x // ¬ s x} => q x.1).measurable
  have hmeas : Measurable fun z : Config Y n × ({x // ¬ s x} → Sph n) => g1 z.1 * g2 z.2 :=
    (hg1m.comp measurable_fst).mul (hg2m.comp measurable_snd)
  calc smooth w (fun p : Config X n => G (p ∘ f)) q
      = ∫ p, g1 (Φ p).1 * g2 (Φ p).2 ∂productUnif X n :=
        integral_congr_ae (ae_of_all _ hsplit)
    _ = ∫ z, g1 z.1 * g2 z.2 ∂(Measure.pi fun _ : Y => sphUnif n).prod
          (Measure.pi fun _ : {x // ¬ s x} => sphUnif n) := by
        have h4 : MeasurePreserving Φ (productUnif X n) ((Measure.pi fun _ : Y => sphUnif n).prod
            (Measure.pi fun _ : {x // ¬ s x} => sphUnif n)) := h3
        rw [← h4.map_eq]
        exact (integral_map h4.measurable.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = (∫ r, g1 r ∂Measure.pi fun _ : Y => sphUnif n) *
          ∫ r, g2 r ∂Measure.pi fun _ : {x // ¬ s x} => sphUnif n := integral_prod_mul g1 g2
    _ = smooth w G (q ∘ f) := by
        rw [h2one, mul_one]
        rfl

theorem measurable_cap (w : ℝ) {Z : Type*} [MeasurableSpace Z] {f g : Z → Amb n}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun z => cap w (f z) (g z) := by
  unfold cap
  exact contDiff_bump.continuous.measurable.comp
    ((((contDiff_rad.continuous.measurable.comp hf).sub hg).norm.pow_const 2).div_const _)

theorem measurable_smooth (hn : 0 < n) (w : ℝ) {Z : Type*} [MeasurableSpace Z]
    {F : Z → Config X n → ℝ} (hF : Measurable fun z : Z × Config X n => F z.1 z.2)
    {q : Z → X → Amb n} (hq : Measurable q) :
    Measurable fun z => smooth w (F z) (q z) := by
  have := isProb_productUnif (X := X) hn
  have hk : Measurable fun z : Z × Config X n =>
      ∏ x, cap w (q z.1 x) (z.2 x : Amb n) / capMass n w := by
    refine Finset.measurable_prod _ fun x _ => Measurable.div_const ?_ _
    exact measurable_cap w
      (f := fun z : Z × Config X n => q z.1 x) (g := fun z => (z.2 x : Amb n))
      ((measurable_pi_apply x).comp (hq.comp measurable_fst))
      (measurable_subtype_coe.comp ((measurable_pi_apply x).comp measurable_snd))
  obtain ⟨G, hG, hGm⟩ : ∃ G : Z × Config X n → ℝ, (∀ z, G z =
      F z.1 z.2 * ∏ x, cap w (q z.1 x) (z.2 x : Amb n) / capMass n w) ∧ Measurable G :=
    ⟨_, fun _ => rfl, Measurable.mul (M := ℝ) hF hk⟩
  have h : Measurable fun z => ∫ p, G (z, p) ∂productUnif X n :=
    (hGm.stronglyMeasurable.integral_prod_right' (ν := productUnif X n)).measurable
  have he : (fun z => smooth w (F z) (q z)) = fun z => ∫ p, G (z, p) ∂productUnif X n :=
    funext fun z => integral_congr_ae (ae_of_all _ fun p => (hG (z, p)).symm)
  rw [he]
  exact h

end SigmaModel.CapSmooth
