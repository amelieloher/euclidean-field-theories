module

public import KPZ.Proofs.Sec11.LimitHeights.Local
import KPZ.Proofs.Sec11.LimitHeights.Grid
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Spatial and temporal oscillations on a disk, using the lattice cover of
Step 1 of the proof of Theorem 11.1. -/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw : ℝ} (B : StationaryScale η Cw)

@[expose] def spaceOsc (M s τ : ℝ) (ω : B.Ω) : ℝ≥0∞ :=
  ⨆ (x : Plane) (x' : Plane) (_ : ‖x‖ < M ∧ ‖x'‖ < M ∧ ‖x - x'‖ ≤ τ),
    ENNReal.ofReal |B.heightSlice s ω x - B.heightSlice s ω x'|

@[expose] def timeOsc (M s t : ℝ) (ω : B.Ω) : ℝ≥0∞ :=
  ⨆ (x : Plane) (_ : ‖x‖ < M), ENNReal.ofReal |B.heightSlice t ω x - B.heightSlice s ω x|

theorem spaceOsc_measurable (M s τ : ℝ) : Measurable (spaceOsc B M s τ) := by
  let D := {z : Plane × Plane | ‖z.1‖ < M ∧ ‖z.2‖ < M ∧ ‖z.1 - z.2‖ ≤ τ}
  have he (ω : B.Ω) : spaceOsc B M s τ ω = ⨆ z : D,
      ENNReal.ofReal |B.heightSlice s ω z.val.1 - B.heightSlice s ω z.val.2| := by
    rw [iSup_subtype]
    exact (iSup_prod' (fun x x' : Plane => ⨆ _ : ‖x‖ < M ∧ ‖x'‖ < M ∧ ‖x - x'‖ ≤ τ,
      ENNReal.ofReal |B.heightSlice s ω x - B.heightSlice s ω x'|))
  rw [show spaceOsc B M s τ = _ from funext he]
  refine measurable_sup_continuous (fun z => ?_) (fun ω => ?_)
  · exact (continuous_abs.measurable.comp
      ((measurable_height_eval B s z.val.1).sub (measurable_height_eval B s z.val.2))).ennreal_ofReal
  · have hc := (B.heightSlice s ω).continuous
    exact ENNReal.continuous_ofReal.comp
      ((hc.comp (continuous_fst.comp continuous_subtype_val)).sub
        (hc.comp (continuous_snd.comp continuous_subtype_val))).abs

theorem timeOsc_measurable (M s t : ℝ) : Measurable (timeOsc B M s t) := by
  unfold timeOsc
  have he (ω : B.Ω) := iSup_subtype'' {x : Plane | ‖x‖ < M}
    (fun x => ENNReal.ofReal |B.heightSlice t ω x - B.heightSlice s ω x|)
  change Measurable (fun ω => ⨆ x : Plane, ⨆ _ : ‖x‖ < M,
    ENNReal.ofReal |B.heightSlice t ω x - B.heightSlice s ω x|)
  rw [show (fun ω => ⨆ x : Plane, ⨆ _ : ‖x‖ < M,
    ENNReal.ofReal |B.heightSlice t ω x - B.heightSlice s ω x|) = _ from funext fun ω => (he ω).symm]
  refine measurable_sup_continuous (fun x => ?_) (fun ω => ?_)
  · exact (continuous_abs.measurable.comp
      ((measurable_height_eval B t x).sub (measurable_height_eval B s x))).ennreal_ofReal
  · exact ENNReal.continuous_ofReal.comp
      ((((B.heightSlice t ω).continuous.sub (B.heightSlice s ω).continuous).comp
        continuous_subtype_val).abs)

private theorem localOsc_point (s τ : ℝ) (ω : B.Ω) {x z : Plane} (hx : ‖x - z‖ ≤ 2 * τ) :
    ENNReal.ofReal |B.heightSlice s ω x - B.heightSlice s ω z| ≤ localOsc B s τ z ω :=
  le_iSup (fun x : {x : Plane // ‖x - z‖ ≤ 2 * τ} =>
    ENNReal.ofReal |B.heightSlice s ω x - B.heightSlice s ω z|) ⟨x, hx⟩

private theorem grid_exponent_bound {M τ δ q : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hq : 4 / δ ≤ q) :
    (Fintype.card (Fin 2 → Fin (2 * ⌈M / (τ / 2)⌉₊ + 1)) : ℝ) ^ q⁻¹ ≤
      10 * M * τ ^ (-(δ / 2)) := by
  have ha : 0 < τ / 2 := by positivity
  have hm : 1 ≤ M / (τ / 2) := (le_div_iff₀ ha).2 (by linarith)
  have hq₀ : 0 < q := (by positivity : 0 < 4 / δ).trans_le hq
  have he : 2 * q⁻¹ ≤ δ / 2 := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hq₀).2 (by nlinarith only [(div_le_iff₀ hδ).1 hq])
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have h10 : 1 ≤ 10 * M := by linarith
  calc
    _ ≤ ((5 * (M / (τ / 2))) ^ 2) ^ q⁻¹ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (grid_card_le hm) (inv_nonneg.mpr hq₀.le)
    _ = ((10 * M) / τ) ^ (2 * q⁻¹) := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 5 * (M / (τ / 2)))]
      norm_num
      congr 1
      ring
    _ = (10 * M) ^ (2 * q⁻¹) * τ ^ (-(2 * q⁻¹)) := by
      rw [Real.div_rpow (by positivity) hτ.le, Real.rpow_neg hτ.le, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le h10 (show 2 * q⁻¹ ≤ 1 by linarith))
      (Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ (by linarith)) (by positivity) (by positivity)

private theorem scale_grid_bound {M τ δ q L : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hq : 4 / δ ≤ q) (hL : 0 ≤ L) :
    (Fintype.card (Fin 2 → Fin (2 * ⌈M / (τ / 2)⌉₊ + 1)) : ℝ) ^ q⁻¹ * (L * τ ^ δ) ≤
      10 * L * M * τ ^ (δ / 2) := by
  refine (mul_le_mul_of_nonneg_right (grid_exponent_bound hM hτ hτ₁ hδ hδ₁ hq)
    (by positivity)).trans_eq ?_
  calc
    _ = 10 * L * M * (τ ^ (-(δ / 2)) * τ ^ δ) := by ring
    _ = _ := by rw [← Real.rpow_add hτ, show -(δ / 2) + δ = δ / 2 by ring]

private theorem lower_exponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} {p q D : ℝ} (hpq : p ≤ q)
    (hX : eLpNorm X (ENNReal.ofReal q) P ≤ ENNReal.ofReal D) :
    MemLp X (ENNReal.ofReal p) P ∧ eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal D := by
  have hh := (eLpNorm_le_eLpNorm_of_exponent_le (f := X)
    (ENNReal.ofReal_le_ofReal hpq)).trans hX
  exact ⟨hh.trans_lt ENNReal.ofReal_lt_top, hh⟩

theorem spaceOsc_bound {M s τ δ p q C : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hpq : p ≤ q) (hq : 4 / δ ≤ q) (hC : 0 ≤ C)
    (hlocal : ∀ z, MemLp (localOsc B s τ z) (ENNReal.ofReal q) B.P ∧
      eLpNorm (localOsc B s τ z) (ENNReal.ofReal q) B.P ≤ ENNReal.ofReal (C * τ ^ δ)) :
    MemLp (spaceOsc B M s τ) (ENNReal.ofReal p) B.P ∧
      eLpNorm (spaceOsc B M s τ) (ENNReal.ofReal p) B.P ≤
        ENNReal.ofReal (20 * C * M * τ ^ (δ / 2)) := by
  let a := τ / 2
  let N := ⌈M / a⌉₊
  let I := Fin 2 → Fin (2 * N + 1)
  let Y : B.Ω → ℝ≥0∞ := fun ω => ⨆ i : I, localOsc B s τ (gridPoint N a i) ω
  have hq₀ : 0 < q := (by positivity : 0 < 4 / δ).trans_le hq
  have hY := (finite_max_norm hq₀
    (fun i : I => hlocal (gridPoint N a i))).2
  have hle (ω : B.Ω) : spaceOsc B M s τ ω ≤ ENNReal.ofReal 2 * Y ω := by
    refine iSup_le fun x => iSup_le fun x' => iSup_le fun hx => ?_
    obtain ⟨i, hi⟩ := grid_near (show 0 < a by positivity) hx.1.le
    let z := gridPoint N a i
    have hz : ‖x - z‖ ≤ τ := hi.trans_eq (by dsimp only [a]; ring)
    have hz' : ‖x' - z‖ ≤ 2 * τ := calc
      _ ≤ ‖x' - x‖ + ‖x - z‖ := by simpa only [dist_eq_norm] using dist_triangle x' x z
      _ ≤ 2 * τ := by rw [norm_sub_rev x' x]; linarith only [hx.2.2, hz]
    have h₁ := (localOsc_point B s τ ω (hz.trans (by linarith))).trans
      (le_iSup (fun j : I => localOsc B s τ (gridPoint N a j) ω) i)
    have h₂ := (localOsc_point B s τ ω hz').trans
      (le_iSup (fun j : I => localOsc B s τ (gridPoint N a j) ω) i)
    have he := ENNReal.ofReal_le_ofReal (abs_sub_le (B.heightSlice s ω x)
      (B.heightSlice s ω z) (B.heightSlice s ω x'))
    rw [abs_sub_comm (B.heightSlice s ω z) (B.heightSlice s ω x'), ENNReal.ofReal_add
      (abs_nonneg _) (abs_nonneg _)] at he
    exact he.trans ((add_le_add h₁ h₂).trans_eq (by rw [ENNReal.ofReal_ofNat, two_mul]))
  have hnorm := (lp_le_of_ae_le_mul (spaceOsc_measurable B M s τ).aemeasurable
    (by norm_num : (0 : ℝ) ≤ 2) (ae_of_all _ hle) hY).2
  apply lower_exponent hpq
  refine hnorm.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left (scale_grid_bound hM hτ hτ₁ hδ hδ₁ hq hC) (by norm_num)).trans_eq
    (by ring)

theorem timeOsc_bound {M s t τ δ p q C D : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hpq : p ≤ q) (hq : 4 / δ ≤ q) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hloc : ∀ v ∈ ({s, t} : Set ℝ), ∀ z, MemLp (localOsc B v τ z) (ENNReal.ofReal q) B.P ∧
      eLpNorm (localOsc B v τ z) (ENNReal.ofReal q) B.P ≤ ENNReal.ofReal (C * τ ^ δ))
    (hinc : ∀ z, let X := fun ω => B.heightSlice t ω z - B.heightSlice s ω z
      MemLp X (ENNReal.ofReal q) B.P ∧ eLpNorm X (ENNReal.ofReal q) B.P ≤
        ENNReal.ofReal (D * τ ^ δ)) :
    MemLp (timeOsc B M s t) (ENNReal.ofReal p) B.P ∧
      eLpNorm (timeOsc B M s t) (ENNReal.ofReal p) B.P ≤
        ENNReal.ofReal (10 * (C + D + C) * M * τ ^ (δ / 2)) := by
  let a := τ / 2
  let N := ⌈M / a⌉₊
  let I := Fin 2 → Fin (2 * N + 1)
  let X (z : Plane) (ω : B.Ω) := B.heightSlice t ω z - B.heightSlice s ω z
  let U (z : Plane) (ω : B.Ω) := localOsc B t τ z ω + ‖X z ω‖ₑ + localOsc B s τ z ω
  let Y (ω : B.Ω) := ⨆ i : I, U (gridPoint N a i) ω
  have hq₀ : 0 < q := (by positivity : 0 < 4 / δ).trans_le hq
  have hq₁ : 1 ≤ q := by
    have hh := (div_le_iff₀ hδ).mp hq
    have hh' := mul_le_mul_of_nonneg_left hδ₁ hq₀.le
    linarith
  have hU (z : Plane) : MemLp (U z) (ENNReal.ofReal q) B.P ∧
      eLpNorm (U z) (ENNReal.ofReal q) B.P ≤ ENNReal.ofReal ((C + D + C) * τ ^ δ) := by
    have h₁ := hloc t (by simp) z
    have h₂ := hinc z
    have h₃ := hloc s (by simp) z
    have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq₁
    have hn := eLpNorm_add_le (f := localOsc B t τ z) (g := fun ω => ‖X z ω‖ₑ) (μ := B.P) hp
    have hn' := eLpNorm_add_le (f := localOsc B t τ z + fun ω => ‖X z ω‖ₑ)
      (g := localOsc B s τ z) (μ := B.P) hp
    have hz := (hn'.trans (add_le_add_left hn _)).trans
      (add_le_add (add_le_add h₁.2
        ((eLpNorm_enorm (X z) h₂.1.aestronglyMeasurable).trans_le h₂.2)) h₃.2)
    change eLpNorm (U z) _ _ ≤ _ at hz
    rw [← ENNReal.ofReal_add (mul_nonneg hC (Real.rpow_nonneg hτ.le _))
      (mul_nonneg hD (Real.rpow_nonneg hτ.le _)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← add_mul, ← add_mul] at hz
    exact ⟨hz.trans_lt ENNReal.ofReal_lt_top, hz⟩
  have hY := (finite_max_norm hq₀
    (fun i : I => hU (gridPoint N a i))).2
  have hle (ω : B.Ω) : timeOsc B M s t ω ≤ Y ω := by
    refine iSup_le fun x => iSup_le fun hx => ?_
    obtain ⟨i, hi⟩ := grid_near (show 0 < a by positivity) (le_of_lt hx)
    let z := gridPoint N a i
    have hz : ‖x - z‖ ≤ 2 * τ := hi.trans (by dsimp only [a]; linarith)
    have h₁ := localOsc_point B t τ ω hz
    have h₃ := localOsc_point B s τ ω hz
    have he : |B.heightSlice t ω x - B.heightSlice s ω x| ≤
        |B.heightSlice t ω x - B.heightSlice t ω z| +
        |B.heightSlice t ω z - B.heightSlice s ω z| +
        |B.heightSlice s ω x - B.heightSlice s ω z| := by
      have hh := abs_sub_le (B.heightSlice t ω x) (B.heightSlice s ω z) (B.heightSlice s ω x)
      have hh' := abs_sub_le (B.heightSlice t ω x) (B.heightSlice t ω z) (B.heightSlice s ω z)
      rw [abs_sub_comm (B.heightSlice s ω z) (B.heightSlice s ω x)] at hh
      linarith only [hh, hh']
    have hh := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at hh
    refine hh.trans ((add_le_add (add_le_add h₁ ?_) h₃).trans
      (le_iSup (fun i : I => U (gridPoint N a i) ω) i))
    rw [Real.enorm_eq_ofReal_abs]
  have hn := eLpNorm_mono_enorm_ae (p := ENNReal.ofReal q) (μ := B.P) (g := Y) (timeOsc_measurable B M s t).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [enorm_eq_self] using hle ω)
  exact lower_exponent hpq (hn.trans (hY.trans (ENNReal.ofReal_le_ofReal
    (scale_grid_bound hM hτ hτ₁ hδ hδ₁ hq (by positivity)))))

end KPZ.LimitHeights
