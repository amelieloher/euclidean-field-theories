module

public import SigmaModel.Proofs.Tools.StepScale.Scales

/-! Large-strength thresholds for all the high-derivative errors in a short orbit
(L1838–L1840, L1866–L1868). -/

public section

namespace SigmaModel.Orbit

theorem high_scale_budget (m r : ℕ) (K Cclose Crel Kc Km δ a₀ Df : ℝ)
    (hK : 1 ≤ K) (hC : 1 ≤ Cclose) (hCr : 1 ≤ Crel) (hKc : 1 ≤ Kc)
    (hKm : 0 < Km) (hδ : 0 < δ) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ X : StepData, ∀ s : ℕ,
      m + 65 ≤ s → X.IsLarge s J → X.Kc = Kc →
      let ρ := K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))
      let d := 3 * X.big
      let S := (Cclose + Kc) * X.big ^ 8 * X.u
      X.u' * d ^ 8 ≤ 1 ∧
      ρ * d ^ 64 ≤ X.u ∧
      S ≤ δ ∧ Km * S ^ 2 ≤ X.u * a₀ ^ r / 4 ∧
      Crel * d ^ 64 * (X.u' ^ 2 + ρ) ≤ X.u * a₀ ^ r / 8 ∧
      X.u * (Df * X.big) ^ 8 ≤ 1 := by
  obtain ⟨J₁, hJ₁, h₁⟩ := Tools.eventually_big_pow 8 (2 * 3 ^ 8) 1
    (by norm_num) (by norm_num)
  obtain ⟨J₂, hJ₂, h₂⟩ := Tools.eventually_big_pow 8 (Cclose + Kc) δ
    (by linarith) hδ
  obtain ⟨J₃, hJ₃, h₃⟩ := Tools.eventually_big_pow 16 (Km * (Cclose + Kc) ^ 2)
    (a₀ ^ r / 4) (by positivity) (by positivity)
  obtain ⟨J₄, hJ₄, h₄⟩ := Tools.eventually_scale_error (m + 64)
    (Crel * 3 ^ 64 * (4 + K)) K⁻¹ (a₀ ^ r / 8)
    (by positivity) (by positivity) (by positivity)
  obtain ⟨J₅, hJ₅, h₅⟩ := Tools.eventually_big_pow 8 (Df ^ 8) 1
    (by positivity) (by norm_num)
  let J₀ := J₁ + J₂ + J₃ + J₄ + J₅
  refine ⟨J₀, by dsimp [J₀]; linarith, ?_⟩
  intro J hJ X s hs hlarge _ ρ d S
  have hJ' (J' : ℝ) (h : J' ≤ J₀) : J' ≤ J := h.trans hJ
  have hJ₀ : 1 ≤ J := by dsimp [J₀] at hJ; linarith
  have hlarge' (k : ℕ) (hk : k ≤ s) := Tools.isLarge_mono hlarge hk hJ₀ le_rfl
  have h1 := (h₁ J (hJ' J₁ (by dsimp [J₀]; linarith)) X (hlarge' 9 (by omega))).1
  have h2 := (h₂ J (hJ' J₂ (by dsimp [J₀]; linarith)) X (hlarge' 9 (by omega))).1
  have h3 := (h₃ J (hJ' J₃ (by dsimp [J₀]; linarith)) X (hlarge' 17 (by omega))).2.1
  have h4 := h₄ J (hJ' J₄ (by dsimp [J₀]; linarith)) X (hlarge' (m + 65) hs)
  have h5 := (h₅ J (hJ' J₅ (by dsimp [J₀]; linarith)) X (hlarge' 9 (by omega))).1
  have hu := hlarge.ratioU.1
  have hu' := hu.trans_le hlarge.ratioU.2.1
  have hbig := hlarge.normal.big
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hrel : Crel * d ^ 64 * (X.u' ^ 2 + ρ) ≤ X.u * a₀ ^ r / 8 := by
    dsimp [ρ, d]
    rw [mul_pow]
    have hh : X.u' ^ 2 ≤ 4 * X.u ^ 2 := by
      have := pow_le_pow_left₀ hu'.le hlarge.ratioU.2.2 2
      nlinarith only [this]
    calc
      _ ≤ Crel * (3 ^ 64 * X.big ^ 64) *
          ((4 + K) * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))) := by
        gcongr
        have hh' : 4 * X.u ^ 2 ≤ 4 * X.big ^ m *
            (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)) := by
          calc
            _ ≤ 4 * X.big ^ m * X.u ^ 2 := by
              gcongr
              linarith [one_le_pow₀ hbig (n := m)]
            _ ≤ _ := by
              gcongr
              exact le_add_of_nonneg_right (Real.exp_nonneg _)
        linarith only [hh, hh', show (4 + K) * X.big ^ m *
          (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)) =
          4 * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)) +
            K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)) by ring]
      _ = Crel * 3 ^ 64 * (4 + K) * X.big ^ (m + 64) *
          (X.u ^ 2 + Real.exp (-K⁻¹ * X.M)) := by
        rw [pow_add, show -(X.M : ℝ) / K = -K⁻¹ * X.M by
          rw [div_eq_mul_inv]; ring]
        ring
      _ ≤ _ := h4.trans_eq (by ring)
  refine ⟨?_, ?_, h2, ?_, hrel, ?_⟩
  · dsimp [d]
    rw [mul_pow]
    calc
      _ ≤ (2 * X.u) * (3 ^ 8 * X.big ^ 8) := by gcongr; exact hlarge.ratioU.2.2
      _ = (2 * 3 ^ 8) * X.big ^ 8 * X.u := by ring
      _ ≤ 1 := h1
  · calc
      _ = 1 * d ^ 64 * ρ := by ring
      _ ≤ Crel * d ^ 64 * ρ := by gcongr
      _ ≤ Crel * d ^ 64 * (X.u' ^ 2 + ρ) := by
        gcongr
        exact le_add_of_nonneg_left (sq_nonneg X.u')
      _ ≤ X.u * a₀ ^ r / 8 := hrel
      _ ≤ X.u := by
        have := pow_le_one₀ ha₀.le ha₁ (n := r)
        nlinarith [mul_le_mul_of_nonneg_left this hu.le]
  · dsimp [S]
    rw [mul_pow, mul_pow, ← pow_mul]
    convert h3 using 1 <;> ring
  · rw [mul_pow]
    convert h5 using 1
    ring

end SigmaModel.Orbit
