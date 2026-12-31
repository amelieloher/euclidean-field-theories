module

public import KPZ.Proofs.Sec06.Futures.Blocks
public import KPZ.Proofs.Sec06.Futures.Moments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Replacing the two future operators before averaging, as in
the proof of Lemma 6.7. The bound is valid for joint tests. -/

open MeasureTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

private theorem scale_unitTest {l : ℝ≥0∞} {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hm : Measurable f) (hp : IsPeriodicTest l f) {M : ℝ} (hM : 0 < M) (hb : ∀ X, |f X| ≤ M) :
    (fun X => M⁻¹ * f X) ∈ unitTests l n := by
  refine ⟨measurable_const.mul hm, fun β hβ X => congrArg (M⁻¹ * ·) (hp β hβ X), fun X => ?_⟩
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le), ← div_eq_inv_mul]
  exact (div_le_one₀ hM).mpr (hb X)

/-- Under a positive bound on a test, a linear functional's unit-ball bound
rescales by that bound. -/
public theorem future_unitTest_scale {l : ℝ≥0∞} {n : ℕ}
    (F : ((Fin n → Plane) → ℝ) → ℝ) {E : ℝ} {M : ℝ} (hM : 0 < M)
    (hlin : ∀ (f : (Fin n → Plane) → ℝ), f ∈ unitTests l n →
      F (fun X => M * f X) = M * F f)
    (hF : ∀ f ∈ unitTests l n, |F f| ≤ E) {f : (Fin n → Plane) → ℝ}
    (hm : Measurable f) (hp : IsPeriodicTest l f) (hb : ∀ X, |f X| ≤ M) :
    |F f| ≤ M * E := by
  let g (X : Fin n → Plane) := M⁻¹ * f X
  have hg : g ∈ unitTests l n := scale_unitTest hm hp hM hb
  have he : f = fun X => M * g X := by
    funext X
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  calc
    _ = M * |F g| := by
      conv_lhs => rw [he, hlin g hg, abs_mul, abs_of_pos hM]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hF g hg) hM.le

/-- Two-factor replacement, for one row at a fixed initial height.
The bounds are in the dual of the bounded periodic tests. -/
public theorem future_replace_pair {l : ℝ≥0∞} {n₁ n₂ : ℕ}
    (F₁ G₁ : ((Fin n₁ → Plane) → ℝ) → ℝ)
    (F₂ G₂ : ((Fin n₂ → Plane) → ℝ) → ℝ)
    {A B e₁ e₂ : ℝ} (hB : 0 < B) (he₂ : 0 < e₂)
    (hF₁sub : ∀ f g : (Fin n₁ → Plane) → ℝ, Measurable f → Measurable g →
      (∀ X, |f X| ≤ A) → (∀ X, |g X| ≤ B) →
      F₁ (fun X => f X - g X) = F₁ f - F₁ g)
    (hF₁scale : ∀ f ∈ unitTests l n₁, F₁ (fun X => e₂ * f X) = e₂ * F₁ f)
    (hD₁scale : ∀ f ∈ unitTests l n₁,
      F₁ (fun X => B * f X) - G₁ (fun X => B * f X) = B * (F₁ f - G₁ f))
    (hF₁ : ∀ f ∈ unitTests l n₁, |F₁ f| ≤ A)
    (hG₂ : ∀ f ∈ unitTests l n₂, |G₂ f| ≤ B)
    (hD₁ : ∀ f ∈ unitTests l n₁, |F₁ f - G₁ f| ≤ e₁)
    (hD₂ : ∀ f ∈ unitTests l n₂, |F₂ f - G₂ f| ≤ e₂)
    (f : (Fin n₁ → Plane) → (Fin n₂ → Plane) → ℝ)
    (hf : ∀ X, f X ∈ unitTests l n₂)
    (hF₂ : ∀ f ∈ unitTests l n₂, |F₂ f| ≤ A)
    (hmF : Measurable (fun X => F₂ (f X))) (hmG : Measurable (fun X => G₂ (f X)))
    (hpF : IsPeriodicTest l (fun X => F₂ (f X))) (hpG : IsPeriodicTest l (fun X => G₂ (f X))) :
    |F₁ (fun X => F₂ (f X)) - G₁ (fun X => G₂ (f X))| ≤ A * e₂ + B * e₁ := by
  let F (X : Fin n₁ → Plane) := F₂ (f X)
  let G (X : Fin n₁ → Plane) := G₂ (f X)
  have he : F₁ F - G₁ G = F₁ (fun X => F X - G X) + (F₁ G - G₁ G) := by
    rw [hF₁sub F G hmF hmG (fun X => hF₂ _ (hf X)) (fun X => hG₂ _ (hf X))]
    ring
  have hD (X : Fin n₁ → Plane) : |F X - G X| ≤ e₂ := hD₂ _ (hf X)
  have hper : IsPeriodicTest l (fun X => F X - G X) := by
    intro β hβ X
    change F (X+β) - G (X+β) = _
    exact congrArg₂ (· - ·) (hpF β hβ X) (hpG β hβ X)
  have hfirst := future_unitTest_scale F₁ he₂ hF₁scale hF₁ (hmF.sub hmG) hper hD
  have hsecond := future_unitTest_scale (fun f => F₁ f - G₁ f) hB hD₁scale hD₁
    hmG hpG (fun X => hG₂ _ (hf X))
  change |F₁ F - G₁ G| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [mul_comm A e₂]
  exact add_le_add hfirst hsecond

/-- The averaged error from the independent replacements, using the
(L^2) bounds of the two conditional norms. -/
public theorem integral_future_replacement_bound {H : Type*} [MeasurableSpace H] (μ : Measure H)
    {R : H → ℝ} (hR : Integrable R μ) {A B E₁ E₂ : H → ℝ≥0∞}
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hE₁ : AEMeasurable E₁ μ) (hE₂ : AEMeasurable E₂ μ)
    {a b e₁ e₂ : ℝ≥0∞}
    (ha : (∫⁻ h, A h ^ (2 : ℕ) ∂μ) ≤ a ^ (2 : ℕ))
    (hb : (∫⁻ h, B h ^ (2 : ℕ) ∂μ) ≤ b ^ (2 : ℕ))
    (he₁ : (∫⁻ h, E₁ h ^ (2 : ℕ) ∂μ) ≤ e₁ ^ (2 : ℕ))
    (he₂ : (∫⁻ h, E₂ h ^ (2 : ℕ) ∂μ) ≤ e₂ ^ (2 : ℕ))
    (he : ∀ᵐ h ∂μ, ENNReal.ofReal |R h| ≤ A h * E₂ h + B h * E₁ h) :
    ENNReal.ofReal |∫ h, R h ∂μ| ≤ a * e₂ + b * e₁ := by
  have hcs {P Q : H → ℝ≥0∞} {c d : ℝ≥0∞} (hP : AEMeasurable P μ) (hQ : AEMeasurable Q μ)
      (hc : (∫⁻ h, P h ^ (2 : ℕ) ∂μ) ≤ c ^ (2 : ℕ))
      (hd : (∫⁻ h, Q h ^ (2 : ℕ) ∂μ) ≤ d ^ (2 : ℕ)) :
      (∫⁻ h, P h * Q h ∂μ) ≤ c*d := by
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hP hQ
    simp only [Pi.mul_apply, ENNReal.rpow_ofNat] at H
    refine H.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hc (by norm_num))
      (ENNReal.rpow_le_rpow hd (by norm_num))).trans_eq ?_)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    norm_num
  calc
    _ ≤ ∫⁻ h, ENNReal.ofReal |R h| ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hR.abs (ae_of_all _ fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
    _ ≤ ∫⁻ h, A h * E₂ h + B h * E₁ h ∂μ := lintegral_mono_ae he
    _ = (∫⁻ h, A h * E₂ h ∂μ) + ∫⁻ h, B h * E₁ h ∂μ :=
      lintegral_add_left' (hA.mul hE₂) _
    _ ≤ _ := add_le_add (hcs hA hE₂ ha he₂) (hcs hB hE₁ hb he₁)

end KPZ.Futures
