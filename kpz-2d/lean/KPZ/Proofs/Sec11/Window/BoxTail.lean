module

public import KPZ.Statements.Sec11.Units
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Sec11.Window.Modulus
import KPZ.Proofs.Sec11.Window.Laws
import KPZ.Proofs.Sec11.Window.Mesh

/-! # The gain tail on a planar box

The mesh argument of the proof of Lemma 11.4 with its radius kept explicit.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.WindowProof

private theorem exp_moment_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {C c : ℝ} (hc : 0 < c)
    (hm : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |X ω|)) ∂P) ≤ ENNReal.ofReal C)
    (z : ℝ) : P {ω | z < |X ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * z)) := by
  let f := fun ω => ENNReal.ofReal (Real.exp (c * |X ω|))
  have hf : Measurable f := (measurable_const.mul hX.norm).exp.ennreal_ofReal
  have hsub : {ω | z < |X ω|} ⊆ {ω | ENNReal.ofReal (Real.exp (c * z)) ≤ f ω} :=
    fun _ hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le hc.le))
  have he := Real.exp_pos (c * z)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hf.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr he) ENNReal.ofReal_ne_top).trans ?_)
  rw [show -c * z = -(c * z) by ring, Real.exp_neg, ← div_eq_mul_inv,
    ENNReal.ofReal_div_of_pos he]
  gcongr

private theorem parabola_diff (R τ : ℝ) (hR : 1 ≤ R) (hτ : 0 < τ) (hτ' : τ ≤ 1 / (16 * R))
    (x y x' y' : Plane) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hxy : ‖x - x'‖ + ‖y - y'‖ ≤ τ) :
    |‖x - y‖ ^ 2 / 2 - ‖x' - y'‖ ^ 2 / 2| ≤ 1 := by
  have htd : τ * (16 * R) ≤ 1 := (le_div_iff₀ (by positivity)).mp hτ'
  have ht1 : τ ≤ 1 := by nlinarith
  have hnorm : ‖(x - y) - (x' - y')‖ ≤ τ := by
    rw [show (x - y) - (x' - y') = (x - x') - (y - y') by abel]
    exact (norm_sub_le _ _).trans hxy
  have hsub := (abs_norm_sub_norm_le (x - y) (x' - y')).trans hnorm
  have h₁ : ‖x - y‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have h₂ : ‖x' - y'‖ ≤ 2 * R + 1 := by linarith [(abs_le.mp hsub).1]
  rw [show ‖x - y‖ ^ 2 / 2 - ‖x' - y'‖ ^ 2 / 2 =
    (‖x - y‖ - ‖x' - y'‖) * (‖x - y‖ + ‖x' - y'‖) / 2 by ring, abs_div, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hh := mul_le_mul hsub (show ‖x - y‖ + ‖x' - y'‖ ≤ 5 * R by linarith)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hτ.le
  nlinarith only [hh, htd]

private theorem mesh_union_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Plane → Plane → ℝ} {a : ℝ≥0∞} {z : ℝ}
    (h : ∀ x y, P {ω | z < |g ω x y|} ≤ a)
    {N : ℕ} (f : (Fin 2 → Fin N) → Plane) :
    P (⋃ j : (Fin 2 → Fin N) × (Fin 2 → Fin N), {ω | z < |g ω (f j.1) (f j.2)|}) ≤
      ENNReal.ofReal ((N : ℝ) ^ 4) * a := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun (j : (Fin 2 → Fin N) × (Fin 2 → Fin N)) => h (f j.1) (f j.2)).trans ?_)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [← pow_add, show (2 + 2 : ℕ) = 4 by decide, ENNReal.ofReal_pow (by positivity)]
  simp

/-- Uniform tails on (B_R 	imes B_R) with a polynomial prefactor in the radius. -/
public theorem unit_gain_box_tail
    (h1 : strong_limit_rescale_and_moments.Stmt)
    (h2 : strong_limit_exists_and_fixed_time_properties.Stmt)
    (h3 : scaled_kernel_estimates.Stmt)
    (η : Mollifier) (Cw δ cStar G : ℝ) (hw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
        ∀ R z : ℝ, 1 ≤ R → 1 ≤ z →
          P {ω | ∃ x y : Plane, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧
            3 * z < |landscapeGain (Z ω).1 0 1 zero_lt_one x y|} ≤
          ENNReal.ofReal (C * R ^ 8 * Real.exp (-c * z)) := by
  obtain ⟨C, c, _, hC, hc, hmom⟩ := h1 η Cw δ cStar G hw hg
  obtain ⟨D, hD, hmod⟩ := unit_modulus_tail h3 η Cw δ cStar G hw hg
  have hδ := hg.1
  refine ⟨320 ^ 4 * C + 4 * D, min (c / 2) (c * δ / 32), by positivity,
    lt_min (by positivity) (by positivity), ?_⟩
  intro Ω _ P _ Z hZ R z hR hz
  let g := fun ω => landscapeGain (Z ω).1 0 1 zero_lt_one
  have hm := (hmom Ω P Z hZ).2.2.2.1
  have hpoint (x y : Plane) : P {ω | z < |g ω x y|} ≤ ENNReal.ofReal (C * Real.exp (-c * z)) :=
    (unit_gain_event_eq h2 hw P hZ x y z).le.trans (exp_moment_tail
      ((measurable_gain_eval 0 1 zero_lt_one 0 0).comp hZ.choose_spec.2.1.fst) hc hm z)
  let τ := Real.exp (-(c * z / 8)) / (16 * R)
  have hτ : 0 < τ := by positivity
  have hz0 : 0 ≤ z := by linarith
  have hτR : τ ≤ 1 / (16 * R) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hτ' : τ ≤ 1 / 4 := hτR.trans (by
    apply (div_le_iff₀ (by positivity : 0 < 16 * R)).2
    linarith)
  have hτ1 : τ ≤ 1 := hτ'.trans (by norm_num)
  obtain ⟨N, f, hN, hmesh⟩ := plane_mesh R (τ / 4) hR (by positivity) (by linarith)
  let A := ⋃ j : (Fin 2 → Fin N) × (Fin 2 → Fin N), {ω | z < |g ω (f j.1) (f j.2)|}
  let B := {ω | ∃ x y x' y' : Plane,
    (‖x‖ < 2 * R ∧ ‖y‖ < 2 * R ∧ ‖x'‖ < 2 * R ∧ ‖y'‖ < 2 * R ∧
      ‖x - x'‖ + ‖y - y'‖ ≤ τ) ∧
    z < |landscapeValue (Z ω).1 0 1 zero_lt_one x y -
      landscapeValue (Z ω).1 0 1 zero_lt_one x' y'|}
  have hsub : {ω | ∃ x y : Plane, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ 3 * z < |g ω x y|} ⊆ A ∪ B := by
    rintro ω ⟨x, y, hx, hy, hv⟩
    obtain ⟨i, hi⟩ := hmesh x hx
    obtain ⟨j, hj⟩ := hmesh y hy
    by_cases h : z < |g ω (f i) (f j)|
    · exact Or.inl (mem_iUnion.mpr ⟨(i,j), h⟩)
    · apply Or.inr
      have hd : ‖x - f i‖ + ‖y - f j‖ ≤ τ := by linarith
      have hi' : ‖f i‖ < 2 * R := by linarith [(abs_le.mp (abs_norm_sub_norm_le x (f i))).1]
      have hj' : ‖f j‖ < 2 * R := by linarith [(abs_le.mp (abs_norm_sub_norm_le y (f j))).1]
      refine ⟨x, y, f i, f j, ⟨by linarith, by linarith, hi', hj', hd⟩, ?_⟩
      have hpara := parabola_diff R τ hR hτ hτR x y (f i) (f j) hx hy hd
      have heq : g ω x y =
          g ω (f i) (f j) +
          (landscapeValue (Z ω).1 0 1 zero_lt_one x y -
            landscapeValue (Z ω).1 0 1 zero_lt_one (f i) (f j)) +
          (‖x - y‖ ^ 2 / 2 - ‖f i - f j‖ ^ 2 / 2) := by
        dsimp only [g, landscapeGain]
        norm_num
        ring
      rw [heq] at hv
      linarith [abs_add_le (g ω (f i) (f j) + (landscapeValue (Z ω).1 0 1 zero_lt_one x y -
        landscapeValue (Z ω).1 0 1 zero_lt_one (f i) (f j))) (‖x - y‖ ^ 2 / 2 - ‖f i - f j‖ ^ 2 / 2),
        abs_add_le (g ω (f i) (f j)) (landscapeValue (Z ω).1 0 1 zero_lt_one x y -
          landscapeValue (Z ω).1 0 1 zero_lt_one (f i) (f j)), le_of_not_gt h]
  have hN' : (N : ℝ) ≤ 320 * R ^ 2 * Real.exp (c * z / 8) := by
    convert hN using 1
    dsimp only [τ]
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    ring
  have hA := mesh_union_bound hpoint f
  have hA' : P A ≤ ENNReal.ofReal (320 ^ 4 * C * R ^ 8 * Real.exp (-(c / 2) * z)) := by
    refine hA.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (320 * R ^ 2 * Real.exp (c * z / 8)) ^ 4 * (C * Real.exp (-c * z)) := by gcongr
      _ = _ := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
        have he : (4 : ℝ) * (c * z / 8) + -c * z = -(c / 2) * z := by ring
        rw [← he, Real.exp_add]
        ring_nf
  have hτe : τ ≤ Real.exp (-(c * z / 8)) := by
    exact div_le_self (Real.exp_pos _).le (by linarith)
  have hτpow : τ ^ (δ / 4) ≤ Real.exp (-(c * δ / 32) * z) := by
    refine (Real.rpow_le_rpow hτ.le hτe (by positivity)).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  have hB := hmod Ω P Z hZ (2 * R) τ z (by linarith) hτ hτ' (by linarith)
  have hB' : P B ≤ ENNReal.ofReal (4 * D * R ^ 8 * Real.exp (-(c * δ / 32) * z)) := by
    refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ D * (2 * R) ^ 2 * τ ^ (δ / 4) := div_le_self (by positivity) hz
      _ ≤ D * (2 * R) ^ 2 * Real.exp (-(c * δ / 32) * z) := by gcongr
      _ = 4 * D * R ^ 2 * Real.exp (-(c * δ / 32) * z) := by ring
      _ ≤ _ := by
        gcongr
        norm_num
  refine (measure_mono hsub).trans ((measure_union_le A B).trans ((add_le_add hA' hB').trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul, add_mul]
  gcongr
  · exact min_le_left _ _
  · exact min_le_right _ _

end KPZ.WindowProof
