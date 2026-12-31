module

public import KPZ.Defs.SHF.MeasureOps
import KPZ.Proofs.SHF.Measurements.SpreadPath
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Proposition 4.1 of the SHF paper, Step 6: the comparison of heat kernels (third bound)

`paper-shf/sections/04-stationary.tex:186`: "`Γ^{(k)}_{σ,σ}` and `Γ^{(k)}_{σ,ς+σ}` differ only in the
free time. Since `|∂_r p_r| ≤ (C/r) p_{2r}`, we have `|p_σ - p_{σ+ς}| ≤ C(ς/σ) p_{4σ}`."

* `abs_heatKernel_sub_le`: `|p_σ(x) - p_{σ+ς}(x)| ≤ 12 (ς/σ) p_{4σ}(x)` for `0 < ς ≤ σ` (mean value
  theorem with `|∂_r p_r| ≤ (6/r) p_{2r}`, `MeasurementsProof.abs_heatTimeDeriv_le`, and
  `p_{2r} ≤ 2 p_{4σ}` for `r ∈ [σ, 2σ]`);
* `joinInt ν b ζ g = ∫ g d(ν •_b ζ)` in `[0, ∞]`, and the pathwise comparison
  `joinInt_le_add`: `∫ g d(ν •_σ ζ) ≤ ∫ g d(ν •_{σ+ς} ζ) + 12(ς/σ) ∫ g d(ν •_{4σ} ζ)` and the same
  with `σ` and `σ + ς` exchanged; `joinInt_le_four`: `∫ g d(ν •_r ζ) ≤ 4 ∫ g d(ν •_{4σ} ζ)` for
  `r ∈ [σ, 4σ]`;
* `abs_toReal_joinInt_sub_le`: on the event `∫ g d(ν •_{4σ} ζ) ≤ n`, the real values differ by at most
  `12 (ς/σ) n`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

open MeasurementsProof

/-- `p_r ≤ 4 p_{4σ}` for `σ ≤ r ≤ 4σ`. -/
public theorem heatKernel_le_four {σ r : ℝ} (hσ : 0 < σ) (hr : σ ≤ r) (hr' : r ≤ 4 * σ)
    (x : Plane) : heatKernel r x ≤ 4 * heatKernel (4 * σ) x := by
  have hr0 : 0 < r := hσ.trans_le hr
  refine (heatKernel_le_of_le hr0 hr' x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (heatKernel_pos' (by linarith) x).le
  rw [div_le_iff₀ hr0]
  linarith

/-- **`|p_σ - p_{σ+ς}| ≤ 12 (ς/σ) p_{4σ}`** for `0 < ς ≤ σ` (`04-stationary.tex:186`). -/
public theorem abs_heatKernel_sub_le {σ ς : ℝ} (hσ : 0 < σ) (hς : 0 < ς) (hςσ : ς ≤ σ)
    (x : Plane) :
    |heatKernel σ x - heatKernel (σ + ς) x| ≤ 12 * (ς / σ) * heatKernel (4 * σ) x := by
  have hlt : σ < σ + ς := by linarith
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun r => heatKernel r x)
    (fun r => heatTimeDeriv r x) hlt
    (fun r hr => (heat_hasDerivAt (hσ.trans_le hr.1) x).continuousAt.continuousWithinAt)
    (fun r hr => heat_hasDerivAt (hσ.trans hr.1) x)
  have hc0 : 0 < c := hσ.trans hc.1
  have hsub : heatKernel σ x - heatKernel (σ + ς) x = -(heatTimeDeriv c x * ς) := by
    rw [hcd, add_sub_cancel_left, div_mul_cancel₀ _ hς.ne']
    ring
  rw [hsub, abs_neg, abs_mul, abs_of_pos hς]
  have h1 := abs_heatTimeDeriv_le hc0 x
  have h2 : heatKernel (2 * c) x ≤ 2 * heatKernel (4 * σ) x := by
    refine (heatKernel_le_of_le (s := 2 * c) (b := 4 * σ) (by linarith)
      (by linarith [hc.2]) x).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (heatKernel_pos' (by linarith) x).le
    rw [div_le_iff₀ (by linarith)]
    linarith [hc.1]
  have h3 : 6 / c ≤ 6 / σ := div_le_div_of_nonneg_left (by norm_num) hσ hc.1.le
  have hp := (heatKernel_pos' (by linarith : (0 : ℝ) < 2 * c) x).le
  calc |heatTimeDeriv c x| * ς ≤ 6 / c * heatKernel (2 * c) x * ς :=
        mul_le_mul_of_nonneg_right h1 hς.le
    _ ≤ 6 / σ * (2 * heatKernel (4 * σ) x) * ς := by
        gcongr
    _ = 12 * (ς / σ) * heatKernel (4 * σ) x := by
        field_simp
        ring

/-- `∫ g d(ν •_b ζ)` in `[0, ∞]`. -/
@[expose] public noncomputable def joinInt (ν : Measure Plane) (b : ℝ) (ζ : Measure (Plane × Plane))
    (g : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (g y) ∂(heatJoin ν b ζ)

public theorem joinInt_def (ν : Measure Plane) (b : ℝ) (ζ : Measure (Plane × Plane))
    (g : Plane → ℝ) : joinInt ν b ζ g = ∫⁻ y, ENNReal.ofReal (g y) ∂(heatJoin ν b ζ) := rfl

/-- The density of the join: `D_b(z) = ∫ p_b(z₁ - x) ν(dx)`. -/
noncomputable def joinDensity (ν : Measure Plane) (b : ℝ) (z : Plane × Plane) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (heatKernel b (z.1 - x)) ∂ν

theorem measurable_joinDensity_measure (ν : Measure Plane) [SFinite ν] (b : ℝ) :
    Measurable (joinDensity ν b) := by
  have h : Measurable fun q : (Plane × Plane) × Plane =>
      ENNReal.ofReal (heatKernel b (q.1.1 - q.2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_heatKernel_space b).comp
      ((continuous_fst.comp continuous_fst).sub continuous_snd)).measurable
  exact h.lintegral_prod_right'

theorem joinInt_eq (ν : Measure Plane) [SFinite ν] (b : ℝ) (ζ : Measure (Plane × Plane))
    {g : Plane → ℝ} (hg : Measurable g) :
    joinInt ν b ζ g = ∫⁻ z, joinDensity ν b z * ENNReal.ofReal (g z.2) ∂ζ := by
  unfold joinInt heatJoin
  rw [lintegral_map (f := fun y => ENNReal.ofReal (g y)) (ENNReal.measurable_ofReal.comp hg)
      measurable_snd]
  show (∫⁻ a, ENNReal.ofReal (g a.2) ∂ζ.withDensity (joinDensity ν b)) = _
  exact lintegral_withDensity_eq_lintegral_mul ζ (measurable_joinDensity_measure ν b)
      (ENNReal.measurable_ofReal.comp (hg.comp measurable_snd))

/-- A pointwise comparison of densities integrates to a comparison of joins. -/
theorem joinInt_le_of_density (ν : Measure Plane) [SFinite ν] (ζ : Measure (Plane × Plane))
    {g : Plane → ℝ} (hg : Measurable g) {a b e : ℝ} {c : ℝ≥0∞}
    (h : ∀ w, ENNReal.ofReal (heatKernel a w) ≤
      ENNReal.ofReal (heatKernel b w) + c * ENNReal.ofReal (heatKernel e w)) :
    joinInt ν a ζ g ≤ joinInt ν b ζ g + c * joinInt ν e ζ g := by
  have hm : ∀ r : ℝ, ∀ z : Plane × Plane,
      Measurable fun x : Plane => ENNReal.ofReal (heatKernel r (z.1 - x)) := fun r z =>
    ENNReal.measurable_ofReal.comp ((continuous_heatKernel_space r).comp
      (continuous_const.sub continuous_id)).measurable
  have hD : ∀ z, joinDensity ν a z ≤ joinDensity ν b z + c * joinDensity ν e z := by
    intro z
    unfold joinDensity
    rw [← lintegral_const_mul c (hm e z), ← lintegral_add_left (hm b z)]
    exact lintegral_mono fun x => h _
  have hG : Measurable fun z : Plane × Plane => ENNReal.ofReal (g z.2) :=
    ENNReal.measurable_ofReal.comp (hg.comp measurable_snd)
  rw [joinInt_eq ν a ζ hg, joinInt_eq ν b ζ hg, joinInt_eq ν e ζ hg,
    ← lintegral_const_mul c (f := fun z => joinDensity ν e z * ENNReal.ofReal (g z.2))
      ((measurable_joinDensity_measure ν e).mul hG),
    ← lintegral_add_left (f := fun z => joinDensity ν b z * ENNReal.ofReal (g z.2))
      ((measurable_joinDensity_measure ν b).mul hG)]
  refine lintegral_mono fun z => ?_
  calc joinDensity ν a z * ENNReal.ofReal (g z.2)
      ≤ (joinDensity ν b z + c * joinDensity ν e z) * ENNReal.ofReal (g z.2) :=
        mul_le_mul_left (hD z) _
    _ = _ := by ring

/-- `ofReal a ≤ ofReal b + ofReal c * ofReal e` from `a ≤ b + c e`, for `b, c, e ≥ 0`. -/
theorem ofReal_le_add_mul {a b c e : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : a ≤ b + c * e) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal c * ENNReal.ofReal e := by
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add hb (mul_nonneg hc he)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The pathwise comparison** (`04-stationary.tex:186`), for `0 < ς ≤ σ`:
`∫ g d(ν •_σ ζ) ≤ ∫ g d(ν •_{σ+ς} ζ) + 12 (ς/σ) ∫ g d(ν •_{4σ} ζ)` and the same with `σ`, `σ + ς`
exchanged. -/
public theorem joinInt_le_add (ν : Measure Plane) [SFinite ν] (ζ : Measure (Plane × Plane))
    {g : Plane → ℝ} (hg : Measurable g) {σ ς : ℝ} (hσ : 0 < σ) (hς : 0 < ς) (hςσ : ς ≤ σ) :
    joinInt ν σ ζ g ≤ joinInt ν (σ + ς) ζ g +
        ENNReal.ofReal (12 * (ς / σ)) * joinInt ν (4 * σ) ζ g ∧
      joinInt ν (σ + ς) ζ g ≤ joinInt ν σ ζ g +
        ENNReal.ofReal (12 * (ς / σ)) * joinInt ν (4 * σ) ζ g := by
  have hc : 0 ≤ 12 * (ς / σ) := by positivity
  have hp4 : ∀ w, 0 ≤ heatKernel (4 * σ) w := fun w => (heatKernel_pos' (by linarith) w).le
  refine ⟨joinInt_le_of_density ν ζ hg fun w => ?_, joinInt_le_of_density ν ζ hg fun w => ?_⟩
  · have h := abs_heatKernel_sub_le hσ hς hςσ w
    exact ofReal_le_add_mul (heatKernel_pos' (by linarith) w).le hc (hp4 w)
      (by linarith [le_abs_self (heatKernel σ w - heatKernel (σ + ς) w)])
  · have h := abs_heatKernel_sub_le hσ hς hςσ w
    exact ofReal_le_add_mul (heatKernel_pos' hσ w).le hc (hp4 w)
      (by linarith [neg_abs_le (heatKernel σ w - heatKernel (σ + ς) w)])

/-- `∫ g d(ν •_r ζ) ≤ 4 ∫ g d(ν •_{4σ} ζ)` for `σ ≤ r ≤ 4σ`. -/
public theorem joinInt_le_four (ν : Measure Plane) [SFinite ν] (ζ : Measure (Plane × Plane))
    {g : Plane → ℝ} (hg : Measurable g) {σ r : ℝ} (hσ : 0 < σ) (hr : σ ≤ r) (hr' : r ≤ 4 * σ) :
    joinInt ν r ζ g ≤ 4 * joinInt ν (4 * σ) ζ g := by
  have h := joinInt_le_of_density ν ζ hg (a := r) (b := 4 * σ) (e := 4 * σ) (c := 3) fun w => by
    have hw := heatKernel_le_four hσ hr hr' w
    have hp := (heatKernel_pos' (by linarith : (0 : ℝ) < 4 * σ) w).le
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
    rw [h3]
    exact ofReal_le_add_mul hp (by norm_num) hp (by linarith)
  calc joinInt ν r ζ g ≤ joinInt ν (4 * σ) ζ g + 3 * joinInt ν (4 * σ) ζ g := h
    _ = 4 * joinInt ν (4 * σ) ζ g := by ring

/-- **The real comparison**: where `∫ g d(ν •_{4σ} ζ) ≤ n`, the real values of the joins with
`σ` and `σ + ς` differ by at most `12 (ς/σ) n`. -/
public theorem abs_toReal_joinInt_sub_le (ν : Measure Plane) [SFinite ν]
    (ζ : Measure (Plane × Plane)) {g : Plane → ℝ} (hg : Measurable g) {σ ς n : ℝ} (hσ : 0 < σ)
    (hς : 0 < ς) (hςσ : ς ≤ σ) (hn0 : 0 ≤ n) (hn : joinInt ν (4 * σ) ζ g ≤ ENNReal.ofReal n) :
    |(joinInt ν σ ζ g).toReal - (joinInt ν (σ + ς) ζ g).toReal| ≤ 12 * (ς / σ) * n := by
  have hc : 0 ≤ 12 * (ς / σ) := by positivity
  have h4 : joinInt ν (4 * σ) ζ g ≠ ⊤ := (hn.trans_lt ENNReal.ofReal_lt_top).ne
  have hA := (joinInt_le_four ν ζ hg (r := σ) hσ le_rfl (by linarith)).trans_lt
    (ENNReal.mul_lt_top (by simp) h4.lt_top)
  have hB := (joinInt_le_four ν ζ hg (r := σ + ς) hσ (by linarith) (by linarith)).trans_lt
    (ENNReal.mul_lt_top (by simp) h4.lt_top)
  obtain ⟨h1, h2⟩ := joinInt_le_add ν ζ hg hσ hς hςσ
  have hn' : (joinInt ν (4 * σ) ζ g).toReal ≤ n := ENNReal.toReal_le_of_le_ofReal hn0 hn
  have hcD : ENNReal.ofReal (12 * (ς / σ)) * joinInt ν (4 * σ) ζ g ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h4
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hB.ne, hcD⟩) h1
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA.ne, hcD⟩) h2
  rw [ENNReal.toReal_add hB.ne hcD, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at e1
  rw [ENNReal.toReal_add hA.ne hcD, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at e2
  have h3 := mul_le_mul_of_nonneg_left hn' hc
  rw [abs_le]
  constructor <;> linarith

end KPZ.SHF.StationaryProof
