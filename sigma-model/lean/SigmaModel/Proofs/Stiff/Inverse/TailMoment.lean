module

public import SigmaModel.Proofs.Euclid.Pair.ResponseMoment
public import SigmaModel.Proofs.Drift.FiniteSide.Scales
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# ConditionalInverse: Hölder with a Gaussian exceptional set
P2:L2559–2562. Polynomial moments on the modified law are enough.
-/

public section

namespace SigmaModel.ConditionalInverse

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- A function supported on a measurable event gains the square root of the event
probability in its (p)-th moment. -/
theorem lp_of_supported_bound [IsProbabilityMeasure μ] {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0} (hp : 0 < p) {s : Set X} (hs : MeasurableSet s)
    {f : X → F} {g : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g ((2*p : ℝ≥0) : ℝ≥0∞) μ)
    (h : ∀ x, ‖f x‖ ≤ s.indicator (fun _ => (1 : ℝ)) x * ‖g x‖) :
    MemLp f (p : ℝ≥0∞) μ ∧
      euclidLp μ p f ≤ (μ s).toReal ^ (2*(p : ℝ))⁻¹ * euclidLp μ (2*p) g := by
  let χ := s.indicator (fun _ : X => (1 : ℝ))
  have hm : MemLp χ ((2*p : ℝ≥0) : ℝ≥0∞) μ := (memLp_const _).indicator hs
  obtain ⟨hmem, hprod⟩ := EuclidPair.norm_mul_lp hp hm hg
  have habs (x : X) : ‖χ x‖ = χ x := by by_cases hx : x ∈ s <;> simp [χ, hx]
  simp_rw [habs] at hmem hprod
  have hχ : lpNorm χ ((2*p : ℝ≥0) : ℝ≥0∞) μ = (μ s).toReal ^ (2*(p : ℝ))⁻¹ := by
    unfold lpNorm
    have hp' : ((2*p : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
    rw [eLpNorm_indicator_const hs.nullMeasurableSet hp' ENNReal.coe_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_rpow]
    simp
  refine ⟨hmem.of_le hf (.of_forall fun x => (h x).trans (le_abs_self _)), ?_⟩
  exact (lpNorm_mono_real hmem h).trans (by rwa [hχ] at hprod)

/-- A polynomial factor in the strength can be absorbed at half the exponential rate. -/
theorem power_absorb {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C > 0, ∀ b : ℝ, 1 ≤ b →
      (1+b)^k * Real.exp (-a*b) ≤ C * Real.exp (-(a/2)*b) := by
  refine ⟨2^k * (k.factorial : ℝ) * (2/a)^k, by positivity, fun b hb => ?_⟩
  have hb₀ : 0 ≤ b := by linarith
  have h₁ : (1+b)^k ≤ (2*b)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ := DriftFiniteSide.absorb_side_power (a := a) ha hb₀ k
  rw [div_eq_mul_inv (k.factorial : ℝ), ← inv_pow, inv_div] at h₂
  calc
    _ ≤ (2*b)^k * Real.exp (-a*b) := mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg _)
    _ = 2^k * (b^k * Real.exp (-a*b)) := by rw [mul_pow]; ring
    _ ≤ 2^k * ((k.factorial : ℝ) * (2/a)^k * Real.exp (-(a/2)*b)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

/-- Turning a polynomial moment and an exponentially small support into a small Lp term. -/
theorem lp_exponential_support {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0} (hp : 0 < p) {A D a : ℝ} (hA : 0 ≤ A) (hD : 0 < D) (ha : 0 < a) (k : ℕ) :
    ∃ C > 0, ∃ c > 0,
      ∀ (b : ℝ), 1 ≤ b → ∀ (μ : Measure X), IsProbabilityMeasure μ →
      ∀ s : Set X, MeasurableSet s → μ s ≤ ENNReal.ofReal (D * Real.exp (-a*b)) →
      ∀ (f : X → F) (g : X → ℝ), AEStronglyMeasurable f μ →
      MemLp g ((2*p : ℝ≥0) : ℝ≥0∞) μ →
      euclidLp μ (2*p) g ≤ A*(1+b)^k →
      (∀ x, ‖f x‖ ≤ s.indicator (fun _ => (1 : ℝ)) x * ‖g x‖) →
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ C * Real.exp (-c*b) := by
  let q := (2*(p : ℝ))⁻¹
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : 0 < q := by dsimp only [q]; positivity
  obtain ⟨K, hK, hk⟩ := power_absorb (mul_pos ha hq) k
  refine ⟨D^q * (A+1) * K, by positivity, (a*q)/2, by positivity, ?_⟩
  intro b hb μ hμ s hs hms f g hf hg hbg hpoint
  let _ := hμ
  have hDq : 0 < D^q := Real.rpow_pos_of_pos hD _
  have hms' : (μ s).toReal ≤ D*Real.exp (-a*b) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hms
  have hms'' : (μ s).toReal ^ q ≤ D^q * Real.exp (-(a*q)*b) := by
    calc
      _ ≤ (D*Real.exp (-a*b)) ^ q := Real.rpow_le_rpow ENNReal.toReal_nonneg hms' hq.le
      _ = _ := by
        rw [Real.mul_rpow hD.le (Real.exp_nonneg _), ← Real.exp_mul]
        congr 2
        ring
  obtain ⟨hm, hle⟩ := lp_of_supported_bound hp hs hf hg hpoint
  refine ⟨hm, hle.trans ?_⟩
  change (μ s).toReal ^ q * euclidLp μ (2*p) g ≤ _
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  calc
    _ ≤ (D^q * Real.exp (-(a*q)*b)) * (A*(1+b)^k) :=
      mul_le_mul hms'' hbg ENNReal.toReal_nonneg (by positivity)
    _ ≤ (D^q * Real.exp (-(a*q)*b)) * ((A+1)*(1+b)^k) := by gcongr; linarith
    _ = D^q * (A+1) * ((1+b)^k * Real.exp (-(a*q)*b)) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left (hk b hb) (show 0 ≤ D^q * (A+1) by positivity))

/-- A scalar direction size can be carried unchanged through the support estimate. -/
theorem lp_exponential_support_scale {p : ℝ≥0} (hp : 0 < p)
    {A D a : ℝ} (hA : 0 ≤ A) (hD : 0 < D) (ha : 0 < a) (k : ℕ) :
    ∃ C > 0, ∃ c > 0,
      ∀ (b : ℝ), 1 ≤ b → ∀ (μ : Measure X), IsProbabilityMeasure μ →
      ∀ s : Set X, MeasurableSet s → μ s ≤ ENNReal.ofReal (D * Real.exp (-a*b)) →
      ∀ (f g : X → ℝ) (H : ℝ), 0 ≤ H → AEStronglyMeasurable f μ →
      MemLp g ((2*p : ℝ≥0) : ℝ≥0∞) μ →
      euclidLp μ (2*p) g ≤ A*(1+b)^k →
      (∀ x, |f x| ≤ s.indicator (fun _ => (1 : ℝ)) x * ‖g x‖ * H) →
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ C * Real.exp (-c*b) * H := by
  obtain ⟨C, hC, c, hc, hf⟩ := lp_exponential_support (X := X) (F := ℝ) hp hA hD ha k
  refine ⟨C, hC, c, hc, ?_⟩
  intro b hb μ hμ s hs hms f g H hH hm hg hlg hle
  let _ := hμ
  by_cases hHz : H = 0
  · have hz : f = 0 := funext fun x => abs_eq_zero.mp
      (le_antisymm ((hle x).trans_eq (by rw [hHz, mul_zero])) (abs_nonneg _))
    rw [hz, hHz, mul_zero]
    exact ⟨memLp_const 0, by simp [euclidLp]⟩
  have hHpos : 0 < H := lt_of_le_of_ne hH (Ne.symm hHz)
  let f' : X → ℝ := H⁻¹ • f
  obtain ⟨hmem, hbd⟩ := hf b hb μ hμ s hs hms f' g (hm.const_smul _) hg hlg fun x => by
    change ‖H⁻¹ * f x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hH), ← div_eq_inv_mul]
    exact (div_le_iff₀ hHpos).mpr (hle x)
  have hEq : f = H • f' := by
    dsimp only [f']
    rw [smul_smul, mul_inv_cancel₀ hHz, one_smul]
  rw [hEq]
  refine ⟨hmem.const_smul H, ?_⟩
  change lpNorm (H • f') (p : ℝ≥0∞) μ ≤ _
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hH, NNReal.coe_mk, mul_comm H]
  exact mul_le_mul_of_nonneg_right hbd hH

/-- Raising the norm to a natural power rescales its finite moment order. -/
theorem norm_pow_moment {F : Type*} [NormedAddCommGroup F] {f : X → F} {p : ℝ≥0}
    {k : ℕ} (hk : 0 < k) (hf : MemLp f (((k : ℝ≥0)*p : ℝ≥0) : ℝ≥0∞) μ) :
    MemLp (fun z => ‖f z‖^k) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ‖f z‖^k) = (euclidLp μ ((k : ℝ≥0)*p) f)^k := by
  have hE : eLpNorm (fun z => ‖f z‖^k) (p : ℝ≥0∞) μ =
      eLpNorm f (((k : ℝ≥0)*p : ℝ≥0) : ℝ≥0∞) μ ^ k := by
    have h := eLpNorm_norm_rpow (p := (p : ℝ≥0∞)) f hf.aestronglyMeasurable
      (show (0 : ℝ) < k by exact_mod_cast hk)
    have hcast : ENNReal.ofReal (k : ℝ) = (k : ℝ≥0∞) := by simp
    simpa only [ENNReal.rpow_natCast, Real.rpow_natCast, hcast,
      ENNReal.coe_mul, ENNReal.coe_natCast, mul_comm (p : ℝ≥0∞)] using h
  have hm : MemLp (fun z => ‖f z‖^k) (p : ℝ≥0∞) μ := by
    rw [memLp_iff, hE]
    exact ENNReal.pow_lt_top (memLp_iff.mp hf)
  refine ⟨hm, ?_⟩
  unfold euclidLp
  rw [hE, ENNReal.toReal_pow]

end

end SigmaModel.ConditionalInverse
