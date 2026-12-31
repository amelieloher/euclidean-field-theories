module

public import SigmaModel.Proofs.Step.WindowRetained.CalmIntegral
public import SigmaModel.Proofs.Step.WindowRetained.ScaleAbsorb
public import SigmaModel.Proofs.Step.Tail.TailEstimate

/-! Integrating a polynomial exceptional majorant costs six powers of the
coupling at a sufficiently large step, LowWindowRetainedBound, L2028–L2036. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory

theorem exceptional_polynomial (q a b : ℕ) : ∃ Cm : ℝ, 0 < Cm ∧
    ∀ {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B : Finset Lattice)
      (K V J C Cd : ℝ) (s : ℕ),
      0 < n → 1 ≤ K → 0 < V → 8*(n:ℝ)*V ≤ K →
      8*(n:ℝ)*V*K ≤ J → K^2 ≤ J → 1 ≤ J →
      0 ≤ C → 1 ≤ Cd →
      C*Cm*Cd^(q+1)*(1+Real.sqrt V)^q ≤ J →
      a+4*(q+1) ≤ s → b ≤ s → 3 ≤ s → X.toStepData.IsLarge s J →
      let I := X.free B ∅ × Fin n
      let cov : Matrix I I ℝ := Matrix.kronecker (X.matC B ∅) 1
      cov.PosSemidef → (∀ i, cov i i ≤ V) →
      1+(Fintype.card I:ℝ) ≤ Cd*X.big^4 →
      (∫ z in (X.calm B K)ᶜ, C*X.big^a*X.b^b*(1+‖z‖)^q ∂X.noise n B ∅) ≤
        X.eps^6 := by
  obtain ⟨Cm,hCm,h⟩ := StepTail.polynomial_tail_integral q a b 0
  refine ⟨Cm,hCm,?_⟩
  intro n X B K V J C Cd s hn hK hV hKV hJ hJ' hJ₁ hC hCd hconst ha hb hs hX I cov
    hcov hdiag hsize
  let f := fun z : I → ℝ => C*X.big^a*X.b^b*(1+‖z‖)^q
  have hi : Integrable f (X.noise n B ∅) :=
    (Bg.Homotopy.gaussian_power_integrable (0 : I → ℝ) cov q).const_mul _
  have htail := h X B K V J C Cd 1 1 s hn hK hV hKV hJ hC hCd le_rfl zero_le_one
    hconst ha hb hX hcov hdiag (by change 1+(Fintype.card I:ℝ) ≤ Cd*X.big^4*1^2; simpa only
        [one_pow,mul_one] using hsize) f hi.integrableOn
    (fun z => by simp [f])
  simp only [one_pow, mul_one, one_mul] at htail
  refine htail.trans ?_
  have hrate : J⁻¹ ≤ 1/K^2 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hJ'
  have hh := gaussian_tail_absorb hX hJ₁ (by norm_num : 0 ≤ (1:ℝ)) hJ₁
    (a := 0) (b := 0) (c := 1/K^2) (by omega) (by omega) hrate
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh

/-- A calm-event jet comparison with polynomial exceptional majorant gives
an integrated jet comparison with the same coupling order through order six. -/
theorem integrated_calm_order {n : ℕ} (X : StepOn ℝ n Lattice Lattice)
    (B P : Finset Lattice) (Y : Lattice) (K : ℝ)
    (F : Config Lattice n → (X.free B ∅ × Fin n → ℝ) → ℝ)
    (D : ℝ) (k m : ℕ) (b : (X.free B ∅ × Fin n → ℝ) → ℝ)
    (hD : 0 ≤ D) (hk : k ≤ 6) (he : 0 ≤ X.eps ∧ X.eps ≤ 1)
    (hbig : 1 ≤ X.big) (hu : 0 < X.u') (hb : ∀ z, 0 ≤ b z)
    (hbi : Integrable b (X.noise n B ∅))
    (hS : Periods.plane.sites (Periods.plane.bondsIn P) ⊆ P)
    (hl : ∀ z, DependsOn (F · z) (P : Set Lattice))
    (hm : ∀ U, (∀ e ∈ Periods.plane.bondsIn P, ‖Periods.plane.diff U e‖ < 4*X.u') →
      AEStronglyMeasurable (F U) (X.noise n B ∅))
    (hcalm : ∀ z ∈ X.calm B K,
      Periods.plane.SmoothLe 8 X.u' Y (Periods.plane.bondsIn P)
        (F · z) (D*X.eps^k*X.big^m))
    (htail : ∀ z ∈ (X.calm B K)ᶜ,
      Periods.plane.SmoothLe 8 X.u' Y (Periods.plane.bondsIn P) (F · z) (b z))
    (hi : (∫ z in (X.calm B K)ᶜ, b z ∂X.noise n B ∅) ≤ X.eps^6) :
    Periods.plane.SmoothLe 8 X.u' Y (Periods.plane.bondsIn P)
      (fun U => ∫ z, F U z ∂X.noise n B ∅) (9*(D+1)*X.eps^k*X.big^m) := by
  let μ := X.noise n B ∅
  let : IsProbabilityMeasure μ := by unfold μ StepOn.noise Bg.gaussianCoords; infer_instance
  obtain ⟨hs,a,ha,hj⟩ := calm_integral_error P hS μ (X.calm B K)
    (StepTail.calm_measurable X B K) F _ (mul_nonneg (mul_nonneg hD (pow_nonneg he.1 _))
      (pow_nonneg (zero_le_one.trans hbig) _)) b hu hb hbi hl hm hcalm htail
  refine ⟨hs,a,ha.trans ?_,hj⟩
  have he' : X.eps^6 ≤ X.eps^k*X.big^m :=
    (pow_le_pow_of_le_one he.1 he.2 hk).trans
      (le_mul_of_one_le_right (pow_nonneg he.1 _) (one_le_pow₀ hbig))
  calc
    _ ≤ (9:ℝ)*(D*X.eps^k*X.big^m+X.eps^6) := by
      change (9:ℝ)*(D*X.eps^k*X.big^m+∫ z in (X.calm B K)ᶜ, b z ∂μ) ≤ _
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) (by norm_num)
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left he' (show (0:ℝ) ≤ 9 by norm_num)]

end SigmaModel.WindowRetained
