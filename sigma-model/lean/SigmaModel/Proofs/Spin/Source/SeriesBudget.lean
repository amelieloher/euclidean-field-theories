module

public import SigmaModel.Proofs.Spin.Source.ScalarTaylor
public import SigmaModel.Proofs.Spin.Source.MomentSum

/-!
# Moments of the scalar harmonic expansion
L3483–L3489. The first nonzero degree and the first discarded degree
give the powers for the full and projected readouts.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

/-- Bounds for all positive-degree coefficients of one scalar Taylor series. -/
structure ScalarSeriesBudget {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Fin 5 → Ω → ℝ) (M C : ℝ) : Prop where
  integrable : ∀ m : Fin 5, 0 < m.val → Integrable (U m) μ
  moment : ∀ m : Fin 5, 0 < m.val → (∫ z, |U m z| ∂μ) ≤ C * M ^ m.val

/-- Sum the absolute moments from a specified set of degrees. -/
theorem scalar_series_moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Fin 5 → Ω → ℝ) (M C g : ℝ) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (H : ScalarSeriesBudget μ U M C)
    (s : Finset (Fin 5)) (d : ℕ) (hd : 1 ≤ d) (hs : ∀ m ∈ s, d ≤ m.val) :
    let f := fun z => ∑ m ∈ s, g ^ m.val * U m z
    Integrable f μ ∧ (∫ z, |f z| ∂μ) ≤ 5 * C * g ^ d * M ^ 4 := by
  intro f
  have hI (m : Fin 5) (hm : m ∈ s) : Integrable (fun z => g ^ m.val * U m z) μ :=
    (H.integrable m (by have := hs m hm; omega)).const_mul _
  have hf : Integrable f μ := integrable_finsetSum _ hI
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ z, ∑ m ∈ s, |g ^ m.val * U m z| ∂μ :=
      integral_mono hf.abs (integrable_finsetSum _ fun m hm => (hI m hm).abs)
        (fun z => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ m ∈ s, ∫ z, |g ^ m.val * U m z| ∂μ :=
      integral_finsetSum _ fun m hm => (hI m hm).abs
    _ ≤ ∑ _m ∈ s, C * g ^ d * M ^ 4 := by
      apply Finset.sum_le_sum
      intro m hm
      simp_rw [abs_mul, abs_of_nonneg (pow_nonneg hg _)]
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (H.moment m (by have := hs m hm; omega))
        (pow_nonneg hg _)).trans ?_
      have hgd := pow_le_pow_of_le_one hg hg' (hs m hm)
      have hMk := pow_le_pow_right₀ hM (show m.val ≤ 4 by omega)
      calc
        _ ≤ g ^ d * (C * M ^ 4) :=
          mul_le_mul hgd (mul_le_mul_of_nonneg_left hMk hC) (by positivity) (by positivity)
        _ = _ := by ring
    _ = (s.card : ℝ) * (C * g ^ d * M ^ 4) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : (s.card : ℝ) ≤ 5 := by
        exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin 5))
      calc
        _ ≤ 5 * (C * g ^ d * M ^ 4) := by gcongr
        _ = _ := by ring

/-- Uniform integrability and moment bounds for a readout and the error after
its first nonzero coefficient or its first two coefficients. -/
theorem scalar_series_errors {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Fin 5 → Ω → ℝ) (R : Ω → ℝ) (M C g : ℝ) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (H : ScalarSeriesBudget μ U M C)
    (hR : Integrable R μ) (hRm : (∫ z, |R z| ∂μ) ≤ C * g ^ 4)
    (r : Fin 5) (hr : r = 1 ∨ r = 2)
    (hodd : r = 2 → U 1 = 0 ∧ U 3 = 0) :
    let f := fun z => (∑ m ∈ Finset.univ.erase 0, g ^ m.val * U m z) + R z
    let u := fun z => g ^ r.val * U r z
    let f₂ := fun z => g * U 1 z + g ^ 2 * U 2 z
    Integrable f μ ∧ Integrable u μ ∧ Integrable f₂ μ ∧
    (∫ z, |f z| ∂μ) ≤ 6 * C * g ^ r.val * M ^ 4 ∧
    (∫ z, |f z - u z| ∂μ) ≤ 6 * C * g ^ (r.val + 1) * M ^ 4 ∧
    (∫ z, |f z - f₂ z| ∂μ) ≤ 6 * C * g ^ (r.val + 2) * M ^ 4 := by
  intro f u f₂
  have hR' (d : ℕ) (hd : d ≤ 4) :
      (∫ z, |R z| ∂μ) ≤ C * g ^ d * M ^ 4 := by
    refine hRm.trans ?_
    calc
      _ ≤ C * g ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg hg' hd) hC
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM)
  have hmoment (s : Finset (Fin 5)) (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 4)
      (hs : ∀ m ∈ s, d ≤ m.val) :
      Integrable (fun z => (∑ m ∈ s, g ^ m.val * U m z) + R z) μ ∧
      (∫ z, |(∑ m ∈ s, g ^ m.val * U m z) + R z| ∂μ) ≤ 6 * C * g ^ d * M ^ 4 := by
    have H' := scalar_series_moment μ U M C g hM hC hg hg' H s d hd hs
    refine ⟨H'.1.add hR, ?_⟩
    have H'' := integral_norm_add_bound μ
      (fun z => ∑ m ∈ s, g ^ m.val * U m z) R H'.1 hR
      (by simpa only [Real.norm_eq_abs] using H'.2)
      (by simpa only [Real.norm_eq_abs] using hR' d hd')
    simpa only [Real.norm_eq_abs, show 6 * C * g ^ d * M ^ 4 =
      5 * C * g ^ d * M ^ 4 + C * g ^ d * M ^ 4 by ring] using H''
  have hi₂ : Integrable f₂ μ :=
    ((H.integrable 1 (by decide)).const_mul g).add ((H.integrable 2 (by decide)).const_mul (g ^ 2))
  rcases hr with rfl | rfl
  · have H₁ := hmoment {1,2,3,4} 1 (by decide) (by decide) (by decide)
    have H₂ := hmoment {2,3,4} 2 (by decide) (by decide) (by decide)
    have H₃ := hmoment {3,4} 3 (by decide) (by decide) (by decide)
    have he₁ : f = fun z => (∑ m ∈ ({1,2,3,4} : Finset (Fin 5)), g ^ m.val * U m z) + R z := by
      have hs : Finset.univ.erase 0 = ({1,2,3,4} : Finset (Fin 5)) := by decide
      simp only [f, hs]
    have he₂ : (fun z => f z - u z) =
        fun z => (∑ m ∈ ({2,3,4} : Finset (Fin 5)), g ^ m.val * U m z) + R z := by
      funext z
      rw [he₁]
      simp [u, Finset.sum_insert]
      ring
    have he₃ : (fun z => f z - f₂ z) =
        fun z => (∑ m ∈ ({3,4} : Finset (Fin 5)), g ^ m.val * U m z) + R z := by
      funext z
      rw [he₁]
      simp [f₂, Finset.sum_insert]
      ring
    refine ⟨he₁ ▸ H₁.1, (H.integrable 1 (by decide)).const_mul _, hi₂, ?_, ?_, ?_⟩
    · rw [he₁]; exact H₁.2
    · change (∫ z, |(fun z => f z - u z) z| ∂μ) ≤ _
      rw [he₂]; exact H₂.2
    · change (∫ z, |(fun z => f z - f₂ z) z| ∂μ) ≤ _
      rw [he₃]; exact H₃.2
  · obtain ⟨h1, h3⟩ := hodd rfl
    have H₂ := hmoment {2,4} 2 (by decide) (by decide) (by decide)
    have H₄ := hmoment {4} 4 (by decide) (by decide) (by decide)
    have he₁ : f = fun z => (∑ m ∈ ({2,4} : Finset (Fin 5)), g ^ m.val * U m z) + R z := by
      have hs : Finset.univ.erase 0 = ({1,2,3,4} : Finset (Fin 5)) := by decide
      funext z
      simp [f, hs, h1, h3, Finset.sum_insert]
    have he₂ : (fun z => f z - u z) =
        fun z => (∑ m ∈ ({4} : Finset (Fin 5)), g ^ m.val * U m z) + R z := by
      funext z
      rw [he₁]
      simp [u, Finset.sum_insert]
      ring
    have he₃ : (fun z => f z - f₂ z) =
        fun z => (∑ m ∈ ({4} : Finset (Fin 5)), g ^ m.val * U m z) + R z := by
      funext z
      rw [he₁]
      simp [f₂, h1, Finset.sum_insert]
      ring
    refine ⟨he₁ ▸ H₂.1, (H.integrable 2 (by decide)).const_mul _, hi₂, ?_, ?_, ?_⟩
    · rw [he₁]; exact H₂.2
    · change (∫ z, |(fun z => f z - u z) z| ∂μ) ≤ _
      rw [he₂]
      refine H₄.2.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hg hg' (by decide : 3 ≤ 4)) (by positivity)) (by positivity)
    · change (∫ z, |(fun z => f z - f₂ z) z| ∂μ) ≤ _
      rw [he₃]; exact H₄.2

end SigmaModel.SpinSource
