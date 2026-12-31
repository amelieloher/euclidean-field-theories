module

public import SigmaModel.Proofs.Point.WaveMoved.Core
public import SigmaModel.Proofs.Point.WaveMoved.Source

/-! Pairings on the finite interior labels, used in the adjoint drift change (L7429). -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace SigmaModel.WaveMoved

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n
local notation "Vec" => EuclideanSpace ℂ (Fin n)

theorem slice_quasi (x : Site t w) : Measure.QuasiMeasurePreserving
    (fun q : Ω => (q, x)) μ (μ.prod Measure.count) :=
  ⟨measurable_id.prodMk measurable_const,
    Measure.absolutelyContinuous_of_le_smul (FreeHeat.slice_map_le x)⟩

/-- The pairing with a form supported on finitely many labels is the sum of its sliced pairings. -/
theorem form_inner_finite (I : Finset (Site t w)) (d a : FormL2 μ)
    (hd : ∀ x ∉ I, ∀ᵐ q ∂μ, d (q, x) = 0) :
    ⟪d, a⟫_ℂ = ∑ x ∈ I, ⟪FreeHeat.slice x d, FreeHeat.slice x a⟫_ℂ := by
  have hint := L2.integrable_inner (𝕜 := ℂ) d a
  rw [L2.inner_def, integral_prod_symm _ hint, integral_countable hint.integral_prod_right]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [tsum_eq_sum (s := I) (fun x hx => by
    rw [← integral_zero Ω ℂ]
    apply integral_congr_ae
    filter_upwards [hd x hx] with q hq
    simp [hq])]
  apply Finset.sum_congr rfl
  intro x _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [FreeHeat.slice_ae x d, FreeHeat.slice_ae x a] with q hd' ha'
  rw [hd', ha']

theorem corePair_off (I : Finset (Site t w)) (F : LocalFun (Site t w) n)
    (x : Site t w) (hx : x ∉ I) :
    ∀ᵐ q ∂μ, (corePair (μ := μ) I F).snd (q, x) = 0 := by
  filter_upwards [(slice_quasi (μ := μ) x).ae_eq_comp (corePair_form I F)] with q hq
  simpa [Function.comp_apply, hx] using hq

theorem slice_pull_ae {β : ℝ} (L : GibbsData β μ) (y x : Site t w)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (a : FormL2 μ) :
    FreeHeat.slice x (pullForm L y g a) =ᵐ[μ]
      fun q => (FreeHeat.slice x a) (turn y g q) := by
  filter_upwards [FreeHeat.slice_ae x (pullForm L y g a),
    (slice_quasi (μ := μ) x).ae_eq_comp (pullForm_ae L y g a),
    (turn_quasi L y g).ae_eq_comp (FreeHeat.slice_ae x a)] with q h₁ h₂ h₃
  simp only [Function.comp_apply, formTurn] at h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

/-- Sliced pullback pairings with the Gibbs density ratio are integrable. -/
theorem slice_pull_inner {β : ℝ} (L : GibbsData β μ) (y x : Site t w)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (d a : FormL2 μ) :
    let r (q : Ω) := Real.exp (logRatio β y g q)
    let f (q : Ω) := r q • ⟪d (turn y g.symm q, x), a (q, x)⟫_ℂ
    Integrable f μ ∧
      ⟪FreeHeat.slice x d, FreeHeat.slice x (pullForm L y g a)⟫_ℂ = ∫ q, f q ∂μ := by
  dsimp only
  let e := turnEquiv y g
  have hr := (Real.continuous_exp.comp (continuous_logRatio β y g)).measurable
  have he := turn_map L.dim_pos L.period_t L.period_w μ L.gibbs y g
  have hc := slice_pull_ae L y x g a
  have hh : (fun q => Real.exp (logRatio β y g q) •
      ⟪(FreeHeat.slice x d) (e.symm q), (FreeHeat.slice x a) q⟫_ℂ) =ᵐ[μ]
      fun q => Real.exp (logRatio β y g q) •
        ⟪d (turn y g.symm q, x), a (q, x)⟫_ℂ := by
    filter_upwards [(turn_quasi L y g.symm).ae_eq_comp (FreeHeat.slice_ae x d),
      FreeHeat.slice_ae x a] with q hd ha
    change (FreeHeat.slice x d) (turn y g.symm q) = d (turn y g.symm q, x) at hd
    change _ • ⟪(FreeHeat.slice x d) (turn y g.symm q), (FreeHeat.slice x a) q⟫_ℂ = _
    rw [hd, ha]
  exact ⟨(pull_inner_integrable e hr (fun _ => Real.exp_nonneg _) he hc).congr hh,
    (pull_inner e hr (fun _ => Real.exp_nonneg _) he hc).trans (integral_congr_ae hh)⟩

end

end SigmaModel.WaveMoved
