module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Mixed counting and probability norms for the derivative telescope, L5337–L5342. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobTelescope

/-- The mixed norm with uniformly weighted finite labels. -/
@[expose] noncomputable def spatialNorm {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (f : I → Ω → E) : ℝ≥0∞ :=
  (((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ x, eLpNorm (f x) (ENNReal.ofReal p) μ ^ p) ^ p⁻¹)

private theorem eLpNorm_power {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) {p : ℝ} (hp : 0 < p) (f : Ω → E)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ q, ‖f q‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp)
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

/-- The counting average is an ordinary Lᵖ norm on the product probability space. -/
theorem spatialNorm_eq {Ω I E : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [Fintype I]
    [MeasurableSingletonClass I] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ : Measure Ω) [SFinite μ]
    {p : ℝ} (hp : 0 < p) (f : I → Ω → E) (hf : ∀ x, Measurable (f x)) :
    spatialNorm μ p f = eLpNorm (fun z : I × Ω => f z.1 z.2) (ENNReal.ofReal p)
      (((Fintype.card I : ℝ≥0∞)⁻¹ • Measure.count).prod μ) := by
  have hm : Measurable (fun z : I × Ω => f z.1 z.2) :=
    measurable_from_prod_countable_right hf
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div, lintegral_prod _
      (hm.enorm.pow_const _).aemeasurable, lintegral_smul_measure, lintegral_count, tsum_fintype]
  unfold spatialNorm
  simp only [eLpNorm_power μ hp _ (hf _).aestronglyMeasurable, smul_eq_mul]

theorem spatialNorm_mono {Ω I E F : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] [NormedAddCommGroup F] (μ : Measure Ω)
    {p : ℝ} (hp : 0 < p) {f : I → Ω → E} {g : I → Ω → F}
    (hf : ∀ x, AEStronglyMeasurable (f x) μ) (h : ∀ x q, ‖f x q‖ ≤ ‖g x q‖) :
    spatialNorm μ p f ≤ spatialNorm μ p g := by
  unfold spatialNorm
  gcongr
  exact eLpNorm_mono (hf _) (h _)

theorem spatialNorm_reindex {Ω I J E : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (e : I ≃ J) (f : J → Ω → E) :
    spatialNorm μ p (fun x => f (e x)) = spatialNorm μ p f := by
  unfold spatialNorm
  rw [Fintype.card_congr e]
  congr 2
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem spatialNorm_child_le {Ω I J E : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    [Nonempty I] [NormedAddCommGroup E] (μ : Measure Ω) {p : ℝ} (hp : 0 < p)
    (f : I → J → Ω → E) (K : ℝ≥0∞) (h : ∀ x, spatialNorm μ p (f x) ≤ K) :
    spatialNorm μ p (fun z : I × J => f z.1 z.2) ≤ K := by
  unfold spatialNorm at *
  have h' (x : I) :
      (Fintype.card J : ℝ≥0∞)⁻¹ * ∑ y, eLpNorm (f x y) (ENNReal.ofReal p) μ ^ p ≤
        K ^ p := (by
        have hx := ENNReal.rpow_le_rpow (h x) hp.le
        rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at hx)
  rw [← ENNReal.rpow_rpow_inv hp.ne' K]
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp.le)
  rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp),
    Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h' x) bot_le).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc, ENNReal.inv_mul_cancel]
  · simp
  · exact_mod_cast Fintype.card_ne_zero
  · simp

theorem spatialNorm_const_label {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [Nonempty I] [NormedAddCommGroup E] (μ : Measure Ω) {p : ℝ} (hp : 0 < p)
    (f : Ω → E) :
    spatialNorm μ p (fun _ : I => f) = eLpNorm f (ENNReal.ofReal p) μ := by
  unfold spatialNorm
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc,
    ENNReal.inv_mul_cancel]
  · rw [one_mul, ENNReal.rpow_rpow_inv hp.ne']
  · exact_mod_cast Fintype.card_ne_zero
  · simp

theorem spatialNorm_add_le {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [SFinite μ] {p : ℝ} (hp : 1 ≤ p) (f g : I → Ω → E)
    (hf : ∀ x, Measurable (f x)) (hg : ∀ x, Measurable (g x)) :
    spatialNorm μ p (fun x q => f x q + g x q) ≤ spatialNorm μ p f + spatialNorm μ p g := by
  let : MeasurableSpace I := ⊤
  let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have hp0 := zero_lt_one.trans_le hp
  rw [spatialNorm_eq μ hp0 (fun x q => f x q + g x q) (fun x => (hf x).add (hg x)),
    spatialNorm_eq μ hp0 _ hf, spatialNorm_eq μ hp0 _ hg]
  exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)

theorem spatialNorm_smul {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) {p : ℝ} (hp : 0 < p)
    (a : ℝ) (ha : 0 ≤ a) (f : I → Ω → E) :
    spatialNorm μ p (fun x q => a • f x q) = ENNReal.ofReal a * spatialNorm μ p f := by
  unfold spatialNorm
  simp only [← Pi.smul_def, eLpNorm_const_smul, Real.enorm_eq_ofReal ha,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← Finset.mul_sum]
  rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
    ENNReal.rpow_rpow_inv hp.ne']

theorem holder_two (p : ℝ) (hp : 0 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal (2 * p))
      (ENNReal.ofReal p) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * p),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ (2 * p)⁻¹) (by positivity),
    ← ENNReal.ofReal_inv_of_pos hp]
  congr 1
  field_simp
  norm_num

/-- Hölder over both the counting labels and the underlying probability space. -/
theorem spatialNorm_mul {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedRing E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [SFinite μ] {p : ℝ} (hp : 0 < p) (f g : I → Ω → E)
    (hf : ∀ x, Measurable (f x)) (hg : ∀ x, Measurable (g x)) :
    spatialNorm μ p (fun x q => f x q * g x q) ≤
      spatialNorm μ (2 * p) f * spatialNorm μ (2 * p) g := by
  let : MeasurableSpace I := ⊤
  let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  rw [spatialNorm_eq μ hp (fun x q => f x q * g x q) (fun x => (hf x).mul (hg x)),
    spatialNorm_eq μ (by positivity) _ hf, spatialNorm_eq μ (by positivity) _ hg]
  let := holder_two p hp
  have hf' : Measurable (fun z : I × Ω => f z.1 z.2) :=
    measurable_from_prod_countable_right hf
  have hg' : Measurable (fun z : I × Ω => g z.1 z.2) :=
    measurable_from_prod_countable_right hg
  exact eLpNorm_smul_le_mul_eLpNorm hf'.aestronglyMeasurable hg'.aestronglyMeasurable

theorem spatialNorm_norm {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (f : I → Ω → E)
    (hf : ∀ x, AEStronglyMeasurable (f x) μ) :
    spatialNorm μ p (fun x q => ‖f x q‖) = spatialNorm μ p f := by
  unfold spatialNorm
  simp only [eLpNorm_norm _ (hf _)]

/-- A telescope step has a deterministic multiplier on its recursive error and
a product of two higher moments on its local error. -/
theorem spatialNorm_step {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [NormedRing E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [SFinite μ] {p : ℝ} (hp : 1 ≤ p) (f g h : I → Ω → E)
    (A : Ω → E) (δ : Ω → E) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ x, Measurable (f x)) (hg : ∀ x, Measurable (g x))
    (hh : ∀ x, Measurable (h x)) (hδ : Measurable δ)
    (hA : ∀ q, ‖A q‖ ≤ K)
    (heq : ∀ x q, f x q = g x q * A q + h x q * δ q) :
    spatialNorm μ p f ≤ ENNReal.ofReal K * spatialNorm μ p g +
      spatialNorm μ (2 * p) h * eLpNorm δ (ENNReal.ofReal (2 * p)) μ := by
  have hp0 := zero_lt_one.trans_le hp
  let G := fun x q => K * ‖g x q‖
  let H := fun x q => ‖h x q‖ * ‖δ q‖
  have hG (x : I) : Measurable (G x) := measurable_const.mul (hg x).norm
  have hH (x : I) : Measurable (H x) := (hh x).norm.mul hδ.norm
  calc
    _ ≤ spatialNorm μ p (fun x q => G x q + H x q) := by
      apply spatialNorm_mono μ hp0 (fun x => (hf x).aestronglyMeasurable)
      intro x q
      rw [heq, Real.norm_of_nonneg (by dsimp [G, H]; positivity)]
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
      exact (norm_mul_le _ _).trans (by
        dsimp [G]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (hA q) (norm_nonneg (g x q)))
    _ ≤ spatialNorm μ p G + spatialNorm μ p H := spatialNorm_add_le μ hp G H hG hH
    _ ≤ _ := by
      have h₁ : spatialNorm μ p G = ENNReal.ofReal K * spatialNorm μ p g := by
        rw [show G = fun x q => K • ‖g x q‖ by rfl,
          spatialNorm_smul μ hp0 K hK, spatialNorm_norm μ p g
            (fun x => (hg x).aestronglyMeasurable)]
      have h₂ := spatialNorm_mul μ hp0 (fun x q => ‖h x q‖)
        (fun (_ : I) q => ‖δ q‖) (fun x => (hh x).norm) (fun _ => hδ.norm)
      rw [spatialNorm_norm μ (2 * p) h (fun x => (hh x).aestronglyMeasurable),
        spatialNorm_const_label μ (by positivity),
        eLpNorm_norm δ hδ.aestronglyMeasurable] at h₂
      rw [h₁]
      exact add_le_add_right h₂ _

/-- A finite uniform average preserves a common vector-valued Lᵖ bound. -/
theorem eLpNorm_average_le {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) {p : ℝ} (hp : 1 ≤ p)
    (f : I → Ω → E) (K : ℝ≥0∞) (h : ∀ x, eLpNorm (f x) (ENNReal.ofReal p) μ ≤ K) :
    eLpNorm (fun q => (Fintype.card I : ℝ)⁻¹ • ∑ x, f x q) (ENNReal.ofReal p) μ ≤ K := by
  rw [show (fun q => (Fintype.card I : ℝ)⁻¹ • ∑ x, f x q) =
      (Fintype.card I : ℝ)⁻¹ • ∑ x, f x by funext q; simp [Finset.sum_apply]]
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
  refine (mul_le_mul_of_nonneg_left (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp))
    bot_le).trans ?_
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast]
  calc
    _ ≤ (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ _x : I, K := by gcongr; exact h _
    _ = K := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc,
        ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp), one_mul]

theorem average_norm_le {I E : Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : I → E) (h : ∀ x, ‖f x‖ ≤ 1) :
    ‖(Fintype.card I : ℝ)⁻¹ • ∑ x, f x‖ ≤ 1 := by
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← div_eq_inv_mul,
    div_le_one hc]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x : I, (1 : ℝ) := Finset.sum_le_sum fun x _ => h x
    _ = _ := by simp

end SigmaModel.MobTelescope


