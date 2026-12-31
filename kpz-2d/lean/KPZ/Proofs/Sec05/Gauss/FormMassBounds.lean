module

public import KPZ.Proofs.Sec05.Gauss.FormTests
public import KPZ.Proofs.Sec05.Gauss.Absorption

/-!
The one-contact bound controls the weighted mass. The mixed-contact bound
then controls the absolute value of the residual in the quadratic form.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Contact bounds imply small mass and residual perturbations of the oscillator energy. -/
public theorem gauss_form_mass_bounds {M A S W g : E → ℝ} {a N K H : ℝ}
    (hK : 1 ≤ K) (hN : 0 ≤ N) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hsmall : K * a ≤ 1 / 16)
    (hM : Continuous M) (hM₀ : ∀ x, 1 ≤ M x) (hMb : ∀ x, ‖M x‖ ≤ H)
    (hA : Continuous A) (hAb : ∀ x, ‖A x‖ ≤ H)
    (hS : Continuous S) (hSb : ∀ x, ‖S x‖ ≤ H)
    (hW : Continuous W) (hWb : ∀ x, ‖W x‖ ≤ H) (_hW₀ : ∀ x, 0 ≤ W x)
    (hg : GaussFormTest g)
    (hDefect : ∀ x, M x - 1 ≤ a * M x * S x)
    (hResidual : ∀ x, |A x| ≤ N * a + a ^ 2 * W x)
    (hfree : (∫ x, g x ^ 2) ≤ gaussOscillatorEnergy (fun _ => 1) g)
    (hcontact : ∀ U ∈ ({S, W} : Set (E → ℝ)),
      (∫ x, U x * (M x ^ 2 * g x ^ 2)) ≤
        K * ((∫ x, M x ^ 2 * g x ^ 2) + (∫ x, M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2))) :
    let D := gaussOscillatorEnergy M g
    (∫ x, M x ^ 2 * g x ^ 2) ≤ 2 * D ∧
      (∫ x, M x ^ 2 * g x ^ 2) - (∫ x, g x ^ 2) ≤ (6 * K) * a * D ∧
      (∫ x, M x ^ 2 * |A x| * g x ^ 2) ≤ (2 * N + 3 * K) * a * D := by
  dsimp only
  let D := gaussOscillatorEnergy M g
  let F (x : E) := M x ^ 2 * g x ^ 2
  let I := ∫ x, F x
  let J := ∫ x, g x ^ 2
  let L := ∫ x, M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2
  have hK₀ := zero_le_one.trans hK
  obtain ⟨hI, hL, hD⟩ := gauss_weighted_energy_integrable hM hMb hg
  have hJD : J ≤ D := hfree.trans (gauss_oscillator_energy_mono hM hMb hM₀ hg)
  have hLD : L ≤ D := integral_mono hL hD fun x => by
    rw [← gauss_gradient_norm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  have hI₀ : 0 ≤ I := integral_nonneg fun x => by dsimp only [F]; positivity
  have hD₀ : 0 ≤ D := le_trans (integral_nonneg fun _ => sq_nonneg _) hJD
  have hIS : Integrable (fun x => S x * F x) := gauss_bounded_mul_integrable hS hSb hI
  have hIW : Integrable (fun x => W x * F x) := gauss_bounded_mul_integrable hW hWb hI
  have hS' := hcontact S (by simp)
  have hW' := hcontact W (by simp)
  have hD₁ : I - J ≤ (2 * a * K) * (I + L) := by
    have hbound (x : E) : F x - g x ^ 2 ≤ (2 * a) * (S x * F x) := by
      have hm₀ := zero_le_one.trans (hM₀ x)
      have h := mul_le_mul_of_nonneg_right (hDefect x) (by positivity : 0 ≤ 2 * M x * g x ^ 2)
      have hh := mul_nonneg (sq_nonneg (M x - 1)) (sq_nonneg (g x))
      dsimp only [F]
      nlinarith only [h, hh]
    have HH := integral_mono (hI.sub hg.value) (hIS.const_mul (2 * a)) hbound
    change (∫ x, F x - g x ^ 2) ≤ ∫ x, (2 * a) * (S x * F x) at HH
    rw [integral_sub hI hg.value, integral_const_mul] at HH
    change I - J ≤ (2 * a) * ∫ x, S x * F x at HH
    change (∫ x, S x * F x) ≤ K * (I + L) at hS'
    exact HH.trans ((mul_le_mul_of_nonneg_left hS' (by positivity)).trans_eq (by ring))
  have hsmall' : 2 * a * K ≤ 1 / 4 := by nlinarith only [hsmall]
  have hID : I ≤ 2 * D := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right hLD I)
      (by positivity : 0 ≤ 2 * a * K)
    have h₂ := mul_le_mul_of_nonneg_right hsmall' (add_nonneg hI₀ hD₀)
    have H := hD₁.trans (h₁.trans h₂)
    linarith only [H, hJD, hD₀]
  have hIL : I + L ≤ 3 * D := by linarith only [hID, hLD]
  refine ⟨hID, hD₁.trans ((mul_le_mul_of_nonneg_left hIL (by positivity)).trans_eq (by ring)), ?_⟩
  have hAi : Integrable (fun x => M x ^ 2 * |A x| * g x ^ 2) :=
    (gauss_bounded_mul_integrable hA.abs (fun x => by simpa using hAb x) hI).congr
      (ae_of_all _ fun x => by dsimp only [F]; ring)
  have hAi' : Integrable (fun x => (N * a) * F x + a ^ 2 * (W x * F x)) :=
    (hI.const_mul (N * a)).add (hIW.const_mul (a ^ 2))
  have HA := integral_mono hAi hAi' fun x => by
    have HH := mul_le_mul_of_nonneg_right (hResidual x)
      (by dsimp only [F]; positivity : 0 ≤ F x)
    dsimp only [F] at HH ⊢
    linarith only [HH]
  rw [integral_add (hI.const_mul (N * a)) (hIW.const_mul (a ^ 2)),
    integral_const_mul, integral_const_mul] at HA
  have hN' := mul_le_mul_of_nonneg_left hID (mul_nonneg hN ha)
  have hW'' := mul_le_mul_of_nonneg_left
    (hW'.trans (mul_le_mul_of_nonneg_left hIL hK₀)) (sq_nonneg a)
  have ha₂ : a ^ 2 ≤ a := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha₁)]
  have he := mul_le_mul_of_nonneg_right ha₂ (by positivity : 0 ≤ K * (3 * D))
  exact HA.trans (by linarith only [hN', hW'', he])

end KPZ
