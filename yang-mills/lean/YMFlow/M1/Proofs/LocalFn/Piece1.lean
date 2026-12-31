module

public import YMFlow.M1.Proofs.LocalFn.Step1
public import YMFlow.M1.Proofs.LocalFn.Taylor
public import YMFlow.M1.Proofs.LocalFn.Bound
public import YMFlow.M1.Proofs.LocalFn.Const
public import YMFlow.M1.Proofs.LocalFn.Asym

/-!
# LocalFn, helper: Step 1 with the asymptotics (`≤ C b^{-1/3}`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal

variable {N : ℕ}

theorem piece1 (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) {G : Field ℤ (SU N) → ℝ}
    {X : Finset (Link ℤ)} {k : ℕ} (hk : k = 2 ∨ k = 4) (hk4 : k ≤ 4)
    (hD : DependsOn G (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X)
    (hinv : GaugeInv G) (hG1 : G 1 = 0) (hder : ∀ j : ℕ, 1 ≤ j → j < k → derivForm G X j = 0)
    {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) {c C₀ : ℝ} (hc0 : 0 < c) (hC₀ : 0 ≤ C₀) :
    ∃ C1 B1 : ℝ, 0 ≤ C1 ∧ 1 ≤ B1 ∧ ∀ (L : ℕ+) (b : ℝ) (R : ℕ) (μ : Measure (Field (Torus L) (SU N)))
      [IsProbabilityMeasure μ], B1 ≤ b → Real.log b ^ 6 ≤ R →
      Measurable (Bfield b c₁ X₀ R : Field (Torus L) (SU N) → Field ℤ (Lie N)) →
      (∀ (U : Field (Torus L) (SU N)) (e : Link ℤ), ‖Bfield b c₁ X₀ R U e‖ ≤ C₀ * Real.sqrt b) →
      μ {U | ENNReal.ofReal (Real.log b ^ 9) < supNormE (Bfield b c₁ X₀ R U)} ≤
        ENNReal.ofReal (Real.exp (-(c * Real.log b ^ 4))) →
      |b ^ (k / 2) * ∫ U, G (periodic L U) ∂μ -
          ∫ U, (polyK G X k hk4 hCk).eval (Bfield b c₁ X₀ R U) ∂μ| ≤ C1 * b ^ (-(1 / 3 : ℝ)) := by
  have hm : k / 2 ≤ 2 := by omega
  have hk2 : 2 * (k / 2) = k := by omega
  obtain ⟨δ, hδ, Ct, hCt, htay⟩ := taylor_G (G := G) (X := X) (k := k) (hk := hk4) (hG := hCk) hG1 hder
  obtain ⟨CG, hCG⟩ := bounded_of_isCk hN hc hCk hD
  have hGc := continuous_of_isCk hN hc hCk hD
  obtain ⟨R0, hR0⟩ := exists_box X
  obtain ⟨B6, hB6, h6⟩ := asym6 hδ
  obtain ⟨B2, hB2, h2⟩ := asym2 hc0
  obtain ⟨C1a, hC1a, h1a⟩ := asym1
  have hCG0 : 0 ≤ CG := (abs_nonneg _).trans (hCG 1)
  set P := polyK G X k hk4 hCk with hP
  set wn : ℝ := (P.wnorm 0).toReal with hwn
  have hwn0 : 0 ≤ wn := ENNReal.toReal_nonneg
  refine ⟨Ct * C1a + (CG + wn * (1 + C₀) ^ 4), max (max B6 B2) (Real.exp (max (R0 : ℝ) 1)), by positivity,
    (hB6.trans ((le_max_left _ _).trans (le_max_left _ _))), fun L b R μ _ hb hR hBm hBb hbad => ?_⟩
  have hbB6 : B6 ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbB2 : B2 ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbE : Real.exp (max (R0 : ℝ) 1) ≤ b := (le_max_right _ _).trans hb
  have hE1 : 1 < Real.exp (max (R0 : ℝ) 1) := by
    have h1 := Real.add_one_le_exp (max (R0 : ℝ) 1)
    have h2 := le_max_right (R0 : ℝ) 1
    linarith
  have hb1 : 1 < b := lt_of_lt_of_le hE1 hbE
  have hb0 : 0 < b := by linarith
  have hlog : max (R0 : ℝ) 1 ≤ Real.log b := by
    rw [← Real.exp_le_exp, Real.exp_log hb0]; exact hbE
  have hlog1 : 1 ≤ Real.log b := (le_max_right _ _).trans hlog
  obtain ⟨hL1, hL2⟩ := h6 b hbB6
  have hX : ∀ e ∈ X, InBox R e := fun e he => inBox_mono (R := R0) (by
    have : (R0 : ℝ) ≤ R := by
      calc (R0 : ℝ) ≤ Real.log b := (le_max_left _ _).trans hlog
        _ ≤ Real.log b ^ 6 := le_self_pow₀ hlog1 (by norm_num)
        _ ≤ R := hR
    exact_mod_cast this) (hR0 e he)
  have h := step1_bound hc hD hinv hGc hCG hX hm P (polyK_wnorm_ne_top 0)
    (fun ϱ B => by rw [polyK_hom, hk2]) (fun A A' h => polyK_X A A' h) hCt
    (fun A hA r hr hrδ hAr => by
      have := htay A hA r hr hrδ hAr
      rwa [← hk2] at this) hX₀ hb1 (C₀ := C₀) hC₀ hL1 hL2 μ hBm hBb hbad
  refine h.trans ?_
  have hA1 : Ct * (Real.sqrt b)⁻¹ * Real.log b ^ (9 * (2 * (k / 2) + 1)) ≤
      Ct * C1a * b ^ (-(1 / 3 : ℝ)) := by
    have hp : Real.log b ^ (9 * (2 * (k / 2) + 1)) ≤ Real.log b ^ 45 :=
      pow_le_pow_right₀ hlog1 (by omega)
    calc Ct * (Real.sqrt b)⁻¹ * Real.log b ^ (9 * (2 * (k / 2) + 1))
        ≤ Ct * (Real.sqrt b)⁻¹ * Real.log b ^ 45 := by gcongr
      _ = Ct * ((Real.sqrt b)⁻¹ * Real.log b ^ 45) := by ring
      _ ≤ Ct * (C1a * b ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left (h1a b hb1.le) hCt
      _ = _ := by ring
  have hA2 : (b ^ 2 * CG + wn * ((1 + C₀) ^ 4 * b ^ 2)) * Real.exp (-(c * Real.log b ^ 4)) ≤
      (CG + wn * (1 + C₀) ^ 4) * b ^ (-(1 / 3 : ℝ)) := by
    have := h2 b hbB2
    calc (b ^ 2 * CG + wn * ((1 + C₀) ^ 4 * b ^ 2)) * Real.exp (-(c * Real.log b ^ 4))
        = (CG + wn * (1 + C₀) ^ 4) * (b ^ 2 * Real.exp (-(c * Real.log b ^ 4))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  linarith

end YMFlow.M1.LocalFn
