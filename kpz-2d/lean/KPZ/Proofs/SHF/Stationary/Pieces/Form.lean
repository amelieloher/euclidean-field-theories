module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.Common.GaussianKernels

/-!
# Lemma 4.5: the expressions `Γ` as integrals over products

Deterministic identities behind the proof of `KPZ.SHF.pieces`.

* `lintegral_heatJoin`: `∫ f d(ν •_ς ζ) = ∫ F_ς(ν, z.1) f(z.2) ζ(dz)`, where
  `F_ς(ν, w) = heatMass ς ν w`.
* `lintegral_one`, `lintegral_two`: the expression `Γ` with one or two pieces is the integral of
  `F1`, `F2` against `ν ⊗ ζ_1 (⊗ ζ_2)`.
* `lintegral_prod_withDensity`: products of measures with densities.
* `lintegral_chain` (Chapman–Kolmogorov) and `lintegral_step`, `lintegral_mean_one`,
  `lintegral_mean_two`: after the kernels are replaced by their means `p_{t-s}`, the integrands
  integrate to `∫ p_{t_Γ}(y - x) g(y) dy`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.PiecesProof

theorem heatKernel_nonneg' {t : ℝ} (ht : 0 ≤ t) (x : Plane) : 0 ≤ heatKernel t x := by
  unfold heatKernel
  exact mul_nonneg (inv_nonneg.2 (by positivity)) (Real.exp_pos _).le

theorem heatKernel_neg (t : ℝ) (x : Plane) : heatKernel t (-x) = heatKernel t x := by
  simp only [heatKernel, norm_neg]

theorem measurable_heatMass (ν : Measure Plane) [SFinite ν] (b : ℝ) :
    Measurable (heatMass b ν) := by
  have h : Measurable (fun p : Plane × Plane => ENNReal.ofReal (heatKernel b (p.1 - p.2))) :=
    (measurable_ofReal_heatKernel b).comp (measurable_fst.sub measurable_snd)
  exact h.lintegral_prod_right'

/-- `∫ f d(ν •_ς ζ) = ∫ F_ς(ν, z.1) f(z.2) ζ(dz)`. -/
theorem lintegral_heatJoin (ν : Measure Plane) [SFinite ν] (ς : ℝ) (ζ : Measure (Plane × Plane))
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(heatJoin ν ς ζ) = ∫⁻ z, heatMass ς ν z.1 * f z.2 ∂ζ := by
  have hd : Measurable (fun z : Plane × Plane =>
      ∫⁻ x, ENNReal.ofReal (heatKernel ς (z.1 - x)) ∂ν) :=
    (measurable_heatMass ν ς).comp measurable_fst
  have hf' : Measurable (fun z : Plane × Plane => f z.2) := hf.comp measurable_snd
  rw [heatJoin, lintegral_map hf measurable_snd]
  exact lintegral_withDensity_eq_lintegral_mul _ hd hf'

instance sFinite_heatJoin (ν : Measure Plane) (ς : ℝ) (ζ : Measure (Plane × Plane)) [SFinite ζ] :
    SFinite (heatJoin ν ς ζ) := by
  unfold heatJoin
  infer_instance

/-- The integrand of one piece: `p_ς(z.1 - x) g(z.2)`. -/
@[expose] def F1 (ς : ℝ) (g : Plane → ℝ≥0∞) (u : Plane × (Plane × Plane)) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel ς (u.2.1 - u.1)) * g u.2.2

/-- The integrand of two pieces: `p_{ς_1}(z_1.1 - x) p_{ς_2}(z_2.1 - z_1.2) g(z_2.2)`. -/
@[expose] def F2 (ς₁ ς₂ : ℝ) (g : Plane → ℝ≥0∞)
    (u : Plane × ((Plane × Plane) × (Plane × Plane))) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel ς₁ (u.2.1.1 - u.1)) *
    ENNReal.ofReal (heatKernel ς₂ (u.2.2.1 - u.2.1.2)) * g u.2.2.2

theorem measurable_F1 (ς : ℝ) {g : Plane → ℝ≥0∞} (hg : Measurable g) : Measurable (F1 ς g) :=
  ((measurable_ofReal_heatKernel ς).comp
    ((measurable_fst.comp measurable_snd).sub measurable_fst)).mul
    (hg.comp (measurable_snd.comp measurable_snd))

theorem measurable_F2 (ς₁ ς₂ : ℝ) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    Measurable (F2 ς₁ ς₂ g) := by
  have h1 : Measurable (fun u : Plane × ((Plane × Plane) × (Plane × Plane)) =>
      ENNReal.ofReal (heatKernel ς₁ (u.2.1.1 - u.1))) :=
    (measurable_ofReal_heatKernel ς₁).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).sub measurable_fst)
  have h2 : Measurable (fun u : Plane × ((Plane × Plane) × (Plane × Plane)) =>
      ENNReal.ofReal (heatKernel ς₂ (u.2.2.1 - u.2.1.2))) :=
    (measurable_ofReal_heatKernel ς₂).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub
        (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  exact (h1.mul h2).mul (hg.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- One piece: `∫ g d(ν •_ς ζ) = ∫ F1 d(ν ⊗ ζ)`. -/
theorem lintegral_one (ν : Measure Plane) [SFinite ν] (ς : ℝ) (ζ : Measure (Plane × Plane))
    [SFinite ζ] {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(heatJoin ν ς ζ) = ∫⁻ u, F1 ς g u ∂(ν.prod ζ) := by
  rw [lintegral_heatJoin ν ς ζ hg, lintegral_prod_symm' _ (measurable_F1 ς hg)]
  refine lintegral_congr fun z => ?_
  have hk : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel ς (z.1 - x))) :=
    (measurable_ofReal_heatKernel ς).comp (measurable_const.sub measurable_id)
  exact (lintegral_mul_const _ hk).symm

/-- Two pieces: `∫ g d((ν •_{ς_1} ζ_1) •_{ς_2} ζ_2) = ∫ F2 d(ν ⊗ ζ_1 ⊗ ζ_2)`. -/
theorem lintegral_two (ν : Measure Plane) [SFinite ν] (ς₁ ς₂ : ℝ)
    (ζ₁ ζ₂ : Measure (Plane × Plane)) [SFinite ζ₁] [SFinite ζ₂] {g : Plane → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y, g y ∂(heatJoin (heatJoin ν ς₁ ζ₁) ς₂ ζ₂) = ∫⁻ u, F2 ς₁ ς₂ g u ∂(ν.prod (ζ₁.prod ζ₂)) := by
  have hF := measurable_F2 ς₁ ς₂ hg
  rw [lintegral_heatJoin _ ς₂ ζ₂ hg, lintegral_prod_symm' _ hF,
    lintegral_prod_symm' _ (hF.lintegral_prod_left')]
  refine lintegral_congr fun z₂ => ?_
  have hp₂ : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel ς₂ (z₂.1 - y))) :=
    (measurable_ofReal_heatKernel ς₂).comp (measurable_const.sub measurable_id)
  have hm : Measurable (fun z₁ : Plane × Plane =>
      heatMass ς₁ ν z₁.1 * ENNReal.ofReal (heatKernel ς₂ (z₂.1 - z₁.2))) :=
    ((measurable_heatMass ν ς₁).comp measurable_fst).mul (hp₂.comp measurable_snd)
  rw [heatMass, lintegral_heatJoin ν ς₁ ζ₁ hp₂, ← lintegral_mul_const _ hm]
  refine lintegral_congr fun z₁ => ?_
  simp only [F2]
  have hk : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel ς₁ (z₁.1 - x))) :=
    (measurable_ofReal_heatKernel ς₁).comp (measurable_const.sub measurable_id)
  rw [heatMass, ← lintegral_mul_const _ hk]
  exact (lintegral_mul_const _ (hk.mul_const _)).symm

/-- Products of measures with densities. -/
theorem lintegral_prod_withDensity {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (μX : Measure X) (μV : Measure V) [SFinite μX] [SFinite μV] {ρ : X → ℝ≥0∞}
    {K : V → ℝ≥0∞} (hρ : Measurable ρ) (hK : Measurable K) {F : X × V → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ u, F u ∂((μX.withDensity ρ).prod (μV.withDensity K)) =
      ∫⁻ u, ρ u.1 * K u.2 * F u ∂(μX.prod μV) := by
  have hd : Measurable (fun z : X × V => ρ z.1 * K z.2) :=
    (hρ.comp measurable_fst).mul (hK.comp measurable_snd)
  rw [prod_withDensity hρ hK]
  exact lintegral_withDensity_eq_lintegral_mul _ hd hF

/-- Chapman–Kolmogorov: `∫ p_r(y - x) p_s(z - y) dy = p_{r+s}(z - x)`. -/
theorem lintegral_chain {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x z : Plane) :
    ∫⁻ y, ENNReal.ofReal (heatKernel r (y - x)) * ENNReal.ofReal (heatKernel s (z - y)) =
      ENNReal.ofReal (heatKernel (r + s) (z - x)) := by
  have hc : 0 < r * s / (r + s) := div_pos (mul_pos hr hs) (add_pos hr hs)
  have key : ∀ y : Plane, ENNReal.ofReal (heatKernel r (y - x)) *
      ENNReal.ofReal (heatKernel s (z - y)) = ENNReal.ofReal (heatKernel (r + s) (z - x)) *
        ENNReal.ofReal (heatKernel (r * s / (r + s)) (y - (x + (r / (r + s)) • (z - x)))) := by
    intro y
    have h := heatKernel_mul_sub hr hs (z - x) (y - x)
    rw [show y - x - (z - x) = -(z - y) by abel, heatKernel_neg,
      show y - x - (r / (r + s)) • (z - x) = y - (x + (r / (r + s)) • (z - x)) by abel] at h
    rw [← ENNReal.ofReal_mul (heatKernel_nonneg' hr.le _), h,
      ENNReal.ofReal_mul (heatKernel_nonneg' (add_pos hr hs).le _)]
  simp_rw [key]
  have hk : Measurable (fun y : Plane => ENNReal.ofReal
      (heatKernel (r * s / (r + s)) (y - (x + (r / (r + s)) • (z - x))))) :=
    (measurable_ofReal_heatKernel _).comp (measurable_id.sub measurable_const)
  rw [lintegral_const_mul _ hk, lintegral_heatKernel_sub_right hc, mul_one]

/-- One step: `∫ p_τ(z.2 - z.1) p_ς(z.1 - x) g(z.2) dz = ∫ p_{ς+τ}(y - x) g(y) dy`. -/
theorem lintegral_step {ς τ : ℝ} (hς : 0 < ς) (hτ : 0 < τ) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) (x : Plane) :
    ∫⁻ z : Plane × Plane, ENNReal.ofReal (heatKernel τ (z.2 - z.1)) *
        (ENNReal.ofReal (heatKernel ς (z.1 - x)) * g z.2) =
      ∫⁻ y, ENNReal.ofReal (heatKernel (ς + τ) (y - x)) * g y := by
  have hm : Measurable (fun z : Plane × Plane => ENNReal.ofReal (heatKernel τ (z.2 - z.1)) *
      (ENNReal.ofReal (heatKernel ς (z.1 - x)) * g z.2)) :=
    ((measurable_ofReal_heatKernel τ).comp (measurable_snd.sub measurable_fst)).mul
      (((measurable_ofReal_heatKernel ς).comp (measurable_fst.sub measurable_const)).mul
        (hg.comp measurable_snd))
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hm]
  refine lintegral_congr fun y => ?_
  have hk : Measurable (fun w : Plane => ENNReal.ofReal (heatKernel ς (w - x)) *
      ENNReal.ofReal (heatKernel τ (y - w))) :=
    ((measurable_ofReal_heatKernel ς).comp (measurable_id.sub measurable_const)).mul
      ((measurable_ofReal_heatKernel τ).comp (measurable_const.sub measurable_id))
  rw [← lintegral_chain hς hτ x y, ← lintegral_mul_const _ hk]
  refine lintegral_congr fun w => ?_
  simp only
  ring

/-- The mean integrand of one piece. -/
theorem lintegral_mean_one {ς τ : ℝ} (hς : 0 < ς) (hτ : 0 < τ) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) (x : Plane) :
    ∫⁻ z : Plane × Plane, ENNReal.ofReal (heatKernel τ (z.2 - z.1)) * F1 ς g (x, z) =
      ∫⁻ y, ENNReal.ofReal (heatKernel (ς + τ) (y - x)) * g y :=
  lintegral_step hς hτ hg x

/-- The mean integrand of two pieces. -/
theorem lintegral_mean_two {ς₁ τ₁ ς₂ τ₂ : ℝ} (hς₁ : 0 < ς₁) (hτ₁ : 0 < τ₁) (hς₂ : 0 < ς₂)
    (hτ₂ : 0 < τ₂) {g : Plane → ℝ≥0∞} (hg : Measurable g) (x : Plane) :
    ∫⁻ w : (Plane × Plane) × (Plane × Plane), ENNReal.ofReal (heatKernel τ₁ (w.1.2 - w.1.1)) *
        ENNReal.ofReal (heatKernel τ₂ (w.2.2 - w.2.1)) * F2 ς₁ ς₂ g (x, w) =
      ∫⁻ y, ENNReal.ofReal (heatKernel (ς₁ + τ₁ + ς₂ + τ₂) (y - x)) * g y := by
  have h12 : 0 < ς₁ + τ₁ + ς₂ := by linarith
  have hm : Measurable (fun w : (Plane × Plane) × (Plane × Plane) =>
      ENNReal.ofReal (heatKernel τ₁ (w.1.2 - w.1.1)) *
        ENNReal.ofReal (heatKernel τ₂ (w.2.2 - w.2.1)) * F2 ς₁ ς₂ g (x, w)) :=
    (((measurable_ofReal_heatKernel τ₁).comp
      ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst))).mul
      ((measurable_ofReal_heatKernel τ₂).comp
        ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)))).mul
      ((measurable_F2 ς₁ ς₂ hg).comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_step h12 hτ₂ hg x, Measure.volume_eq_prod, lintegral_prod_symm' _ hm]
  refine lintegral_congr fun z₂ => ?_
  have hp : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel ς₂ (z₂.1 - y))) :=
    (measurable_ofReal_heatKernel ς₂).comp (measurable_const.sub measurable_id)
  have h1 := lintegral_step hς₁ hτ₁ hp x
  rw [lintegral_chain (add_pos hς₁ hτ₁) hς₂ x z₂.1] at h1
  have hf1 : Measurable (fun z₁ : Plane × Plane => ENNReal.ofReal (heatKernel τ₁ (z₁.2 - z₁.1)) *
      (ENNReal.ofReal (heatKernel ς₁ (z₁.1 - x)) * ENNReal.ofReal (heatKernel ς₂ (z₂.1 - z₁.2)))) :=
    ((measurable_ofReal_heatKernel τ₁).comp (measurable_snd.sub measurable_fst)).mul
      (((measurable_ofReal_heatKernel ς₁).comp (measurable_fst.sub measurable_const)).mul
        (hp.comp measurable_snd))
  rw [← h1, ← lintegral_mul_const _ hf1, ← lintegral_const_mul _ (hf1.mul_const _)]
  refine lintegral_congr fun z₁ => ?_
  simp only [F2]
  ring

end KPZ.SHF.PiecesProof
