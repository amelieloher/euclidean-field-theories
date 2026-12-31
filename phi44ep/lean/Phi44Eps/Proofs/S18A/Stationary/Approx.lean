module

public import Phi44Eps.Proofs.S18A.Stationary.Compare
public import Phi44Eps.Proofs.S18A.Stationary.Drift
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S18A.Stationary.Laws
import Phi44Eps.Proofs.S18A.Stationary.SquareBounds
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Size.TorusHeat

/-!
# The correlations of a block through finitely many values of the field

Paper `paper/phi44eps.tex`, lines 7799–7812 (Step 4). The fields of the recursion have in `L²` the size `C r^{-(3+α)/2}` and small increments, uniformly in the coupling, the length and the torus (`exists_sizes`). So the correlation
changes little if the field is replaced in every step by its interpolation between finitely many sites (`exists_corr_sub_le`); the correlation of the interpolated recursion is an integral over finitely many real numbers.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology Matrix

namespace Phi44Eps.Proofs.FrozenLimit

open FrozenDrift

variable {ε ℓ A C : ℝ} {i : Data}

theorem posSemidef_win (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hr : 0 < i.2.1) : (win ε ℓ i).PosSemidef :=
  ObsLaws.posSemidef_window hε.1 hε.2 hr (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hr.le hℓ))

/-- The law of the observation of the data `i`. -/
@[expose] noncomputable def obsLaw (ε ℓ : ℝ) (i : Data) : Measure (TorusField i.2.2.2) := blockObsLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * ℓ)

theorem Corr.obsLaw_eq (hℓ : 1 ≤ ℓ) (h : Corr ε ℓ C i) :
    obsLaw ε ℓ i = ((torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0).prod (centredGaussian (win ε ℓ i))).map fun q => win ε ℓ i *ᵥ q.1 + q.2 :=
  blockObsLaw_eq _ _ _ _ (mul_pos h.pos (one_pos.trans_le hℓ))

theorem Corr.isProbabilityMeasure_obsLaw (hℓ : 1 ≤ ℓ) (h : Corr ε ℓ C i) : IsProbabilityMeasure (obsLaw ε ℓ i) := by
  have h1 := hasExpMoments_torusCutLaw h.far.param.1 (n := i.2.2.2) ε i.2.2.1 (i.2.1 * ℓ)
  have hP := h1.1
  have h2 := (hasExpMoments_noise (win ε ℓ i) (id : TorusSite i.2.2.2 → TorusSite i.2.2.2) 1).1
  have hγ : IsProbabilityMeasure (centredGaussian (win ε ℓ i)) := (Measure.isProbabilityMeasure_map_iff (measurable_look _ _).aemeasurable).1 h2
  have hs : Continuous fun q : TorusField i.2.2.2 × TorusField i.2.2.2 => win ε ℓ i *ᵥ q.1 + q.2 := by fun_prop
  rw [h.obsLaw_eq hℓ]
  exact (Measure.isProbabilityMeasure_map_iff hs.measurable.aemeasurable).2 inferInstance

/-- The amplitude of the fields. -/
private noncomputable def amp (A C : ℝ) : ℝ := 1 + A ^ 2 * C + A

private theorem one_le_amp (hA : 0 ≤ A) (hC : 0 ≤ C) : 1 ≤ amp A C := by
  have : 0 ≤ A ^ 2 * C := by positivity
  unfold amp
  linarith only [this, hA]

private theorem sum_win_le (h : Corr ε ℓ C i) (hK : Ker ε ℓ A i) (x : TorusSite i.2.2.2) : ∑ y, |win ε ℓ i x y| ≤ A * (i.2.1 ^ alphaExp ε)⁻¹ :=
  (sum_le_sum fun _ _ => le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (div_nonneg (FiniteSet.torusNorm_nonneg _) h.pos.le))).trans (hK.row x)

/-- The row sums of the Lipschitz matrix of the drift. -/
theorem Corr.sum_driftKernel_le' (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hC : 0 ≤ C) (h : Corr ε ℓ C i) (hK : Ker ε ℓ A i) (x : TorusSite i.2.2.2) : ∑ z, resp ε i (win ε ℓ i x) z ≤ A * C := by
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos h.pos _
  refine (h.sum_resp_le hε _).trans ((mul_le_mul_of_nonneg_right (sum_win_le h hK x) (mul_nonneg hC ha.le)).trans_eq ?_)
  field_simp

/-- The sizes of the observation and of the noise. -/
private theorem size_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hA : 0 ≤ A) (hC : 0 ≤ C) (h : Corr ε ℓ C i) (hK : Ker ε ℓ A i) (x : TorusSite i.2.2.2) :
    eLpNorm (fun k : TorusField i.2.2.2 => k x) 2 (obsLaw ε ℓ i) ≤ .ofReal (2 * amp A C / rho ε i.2.1) ∧ eLpNorm (fun k : TorusField i.2.2.2 => k x) 2 (centredGaussian (win ε ℓ i)) ≤ .ofReal (2 * amp A C / rho ε i.2.1) := by
  have hr := h.pos
  have hρ := rho_pos ε hr
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  have hS := posSemidef_win hε hℓ hr
  have hE := one_le_amp hA hC
  have hE0 := zero_le_one.trans hE
  have ht : 0 ≤ amp A C / rho ε i.2.1 := by positivity
  have hE2 : amp A C ≤ amp A C ^ 2 := le_self_pow₀ hE two_ne_zero
  have e2 : (amp A C / rho ε i.2.1) ^ 2 = amp A C ^ 2 * (rho ε i.2.1 * rho ε i.2.1)⁻¹ := by rw [div_pow, div_eq_mul_inv, sq (rho ε i.2.1)]
  have h4 : win ε ℓ i x x ≤ (amp A C / rho ε i.2.1) ^ 2 := by
    rw [e2]
    refine (le_abs_self _).trans ((hK.sup x x).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hE2) (by positivity)))
    have : 0 ≤ A ^ 2 * C := by positivity
    unfold amp
    linarith only [this]
  have h3 : A * (i.2.1 ^ alphaExp ε)⁻¹ * (A * (rho ε i.2.1 * rho ε i.2.1)⁻¹ * (C * i.2.1 ^ alphaExp ε)) ≤ (amp A C / rho ε i.2.1) ^ 2 := by
    have e : A * (i.2.1 ^ alphaExp ε)⁻¹ * (A * (rho ε i.2.1 * rho ε i.2.1)⁻¹ * (C * i.2.1 ^ alphaExp ε)) = A ^ 2 * C * (rho ε i.2.1 * rho ε i.2.1)⁻¹ := by field_simp
    rw [e, e2]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hE2) (by positivity)
    unfold amp
    linarith only [hA]
  have e : 2 * amp A C / rho ε i.2.1 = amp A C / rho ε i.2.1 + amp A C / rho ε i.2.1 := by ring
  constructor
  · rw [h.obsLaw_eq hℓ, e]
    exact eLpNorm_block_le hS (hasExpMoments_torusCutLaw h.far.param.1 _ _ _) (torus_pair_nonneg hε h.far.param (mul_pos hr (one_pos.trans_le hℓ))) h.far.row (by positivity) (by positivity) ht x (hK.sup x) (sum_win_le h hK x) h3 h4
  · exact (eLpNorm_noise_le hS ht x h4).trans (ENNReal.ofReal_le_ofReal (by rw [e]; exact le_add_of_nonneg_left ht))

/-- The increments of the observation and of the noise. -/
private theorem increment_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hA : 0 ≤ A) (hC : 0 ≤ C) (h : Corr ε ℓ C i) {κ δ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hS : Shift ε ℓ (κ ^ 2 / (C + 2)) δ i) (x x' : TorusSite i.2.2.2)
    (hx : torusNorm (x - x') ≤ δ * i.2.1) (hx' : torusNorm (x' - x) ≤ δ * i.2.1) :
    eLpNorm (fun k : TorusField i.2.2.2 => k x - k x') 2 (obsLaw ε ℓ i) ≤ .ofReal (2 * amp A C / rho ε i.2.1 * κ) ∧
      eLpNorm (fun k : TorusField i.2.2.2 => k x - k x') 2 (centredGaussian (win ε ℓ i)) ≤ .ofReal (2 * amp A C / rho ε i.2.1 * κ) := by
  have hr := h.pos
  have hρ := rho_pos ε hr
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  have hW := posSemidef_win hε hℓ hr
  have hE := one_le_amp hA hC
  have ht : 0 ≤ κ / rho ε i.2.1 := by positivity
  have hη0 : 0 ≤ κ ^ 2 / (C + 2) := by positivity
  have hη1 : κ ^ 2 / (C + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [hκ, hκ1, hC]
  have hη2 : κ ^ 2 / (C + 2) * (C + 2) = κ ^ 2 := div_mul_cancel₀ _ (by positivity)
  have e2 : (κ / rho ε i.2.1) ^ 2 = κ ^ 2 * (rho ε i.2.1 * rho ε i.2.1)⁻¹ := by rw [div_pow, div_eq_mul_inv, sq (rho ε i.2.1)]
  generalize κ ^ 2 / (C + 2) = η at hS hη0 hη1 hη2
  have h4 : (win ε ℓ i x x - win ε ℓ i x x') + (win ε ℓ i x' x' - win ε ℓ i x' x) ≤ (κ / rho ε i.2.1) ^ 2 := by
    have h5 := (le_abs_self _).trans (hS.sup x x' hx x)
    have h6 := (le_abs_self _).trans (hS.sup x' x hx' x')
    have h7 : 0 ≤ (κ ^ 2 - 2 * η) * (rho ε i.2.1 * rho ε i.2.1)⁻¹ := mul_nonneg (by nlinarith only [hη2, hη0, hC]) (by positivity)
    rw [e2]
    linarith only [h5, h6, h7]
  have h3 : η * (i.2.1 ^ alphaExp ε)⁻¹ * (η * (rho ε i.2.1 * rho ε i.2.1)⁻¹ * (C * i.2.1 ^ alphaExp ε)) ≤ (κ / rho ε i.2.1) ^ 2 := by
    have e : η * (i.2.1 ^ alphaExp ε)⁻¹ * (η * (rho ε i.2.1 * rho ε i.2.1)⁻¹ * (C * i.2.1 ^ alphaExp ε)) = η ^ 2 * C * (rho ε i.2.1 * rho ε i.2.1)⁻¹ := by field_simp
    rw [e, e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h5 : η ^ 2 ≤ η := by nlinarith only [hη0, hη1]
    have h6 := mul_le_mul_of_nonneg_right h5 hC
    linarith only [h6, hη2, hη0]
  have h8 : κ / rho ε i.2.1 + κ / rho ε i.2.1 ≤ 2 * amp A C / rho ε i.2.1 * κ := by
    have e : 2 * amp A C / rho ε i.2.1 * κ - (κ / rho ε i.2.1 + κ / rho ε i.2.1) = 2 * (amp A C - 1) * (κ / rho ε i.2.1) := by ring
    have h9 : 0 ≤ 2 * (amp A C - 1) * (κ / rho ε i.2.1) := mul_nonneg (by linarith only [hE]) ht
    linarith only [e, h9]
  constructor
  · rw [h.obsLaw_eq hℓ]
    exact (eLpNorm_block_sub_le hW (hasExpMoments_torusCutLaw h.far.param.1 _ _ _) (torus_pair_nonneg hε h.far.param (mul_pos hr (one_pos.trans_le hℓ))) h.far.row (by positivity) (by positivity) ht x x' (hS.sup x x' hx)
      (hS.row x x' hx) h3 h4).trans (ENNReal.ofReal_le_ofReal h8)
  · exact (eLpNorm_noise_sub_le hW ht x x' h4).trans (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left ht).trans h8))

/-- **The recursion and its interpolation.** The bound depends on the constants, on `j` and on the accuracy `κ` only. -/
theorem exists_corr_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hA : 0 ≤ A) (hC : 0 ≤ C) {σ : ℝ} (hσ : 0 ≤ σ) (j : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (i : Data) (κ δ τ : ℝ) (Z : Type) [Fintype Z] (u : Z → Space) (β : Z → Space → ℝ), 0 < κ → κ ≤ 1 → 0 < τ → τ ≤ 1 → 2 * τ ≤ δ → Corr ε ℓ C i → Ker ε ℓ A i → Shift ε ℓ (κ ^ 2 / (C + 2)) δ i →
      Cells τ (2 / κ) u β → 2 / τ ≤ i.2.1 →
      |∫ h, obs ε ℓ i h * (step (drift ε ℓ i) (win ε ℓ i) σ)^[j] (obs ε ℓ i) h ∂obsLaw ε ℓ i -
        ∫ h, obs ε ℓ i (interpolate (cell β i.2.1 i.2.2.2) (spot u i.2.1 i.2.2.2) h) * interp (drift ε ℓ i) (win ε ℓ i) σ (interpolate (cell β i.2.1 i.2.2.2) (spot u i.2.1 i.2.2.2)) (obs ε ℓ i) j
          (interpolate (cell β i.2.1 i.2.2.2) (spot u i.2.1 i.2.2.2) h) ∂obsLaw ε ℓ i| ≤ Q * κ := by
  set a := A * C with ha
  have ha0 : 0 ≤ a := by positivity
  have hE := zero_le_one.trans (one_le_amp hA hC)
  set q := ((1 + a) * 3) ^ j with hq
  set b := 2 * amp A C * (3 + a) ^ j * a with hb
  have hq0 : 0 ≤ q := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine ⟨(j + 1) * (b * q) * (2 * b + (j + 1) * (b * q)), by positivity, fun i κ δ τ Z _ u β hκ hκ1 hτ hτ1 hτδ h hK hS hβ hr' => ?_⟩
  have hr := h.pos
  have hρ := rho_pos ε hr
  have hμ := h.isProbabilityMeasure_obsLaw hℓ
  obtain ⟨w, hw, hw'⟩ := h.exists_hasWeight_obs hε hC hK
  have hn (x x' : TorusSite i.2.2.2) (hx : torusNorm (x - x') ≤ δ * i.2.1 ∧ torusNorm (x' - x) ≤ δ * i.2.1) := increment_le hε hℓ hA hC h hκ hκ1 hS x x' hx.1 hx.2
  have hηC : κ ^ 2 / (C + 2) * C ≤ κ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : κ ^ 2 ≤ κ := by nlinarith only [hκ, hκ1]
    nlinarith only [mul_le_mul_of_nonneg_right h1 hC, hκ]
  have hω (x : TorusSite i.2.2.2) : 1 ≤ weightAt i.2.1 i.2.2.2 x := Cells.one_le_weightAt hr _ x
  have hrow1 := h.sum_driftKernel_le' hε hC hK
  have hs := sizes (M := drift ε ℓ i) (S := win ε ℓ i) (ν := obsLaw ε ℓ i) (R := fun x x' => torusNorm (x - x') ≤ δ * i.2.1 ∧ torusNorm (x' - x) ≤ δ * i.2.1) (h.continuous_drift hε) hσ ha0 hκ.le
    (show 0 ≤ 2 * amp A C / rho ε i.2.1 by positivity)
    (fun x => ⟨resp ε i (win ε ℓ i x), h.resp_nonneg hε _, fun k => by simpa [h.drift_zero] using h.drift_sub_le hε k 0 x, hrow1 x⟩)
    (fun x x' hx => by
      obtain ⟨Γ, h1, h2, h3⟩ := h.exists_drift_shift hε hC hS x x' hx.1
      exact ⟨Γ, h1, h2, h3.trans hηC⟩)
    (fun x => (size_le hε hℓ hA hC h hK x).1) (fun x x' hx => (hn x x' hx).1) (fun x => (size_le hε hℓ hA hC h hK x).2) (fun x x' hx => (hn x x' hx).2)
  set B := 2 * amp A C / rho ε i.2.1 * (3 + a) ^ j with hB
  have hB0 : 0 ≤ B := by positivity
  have hpow (m : ℕ) (hm : m ≤ j) : (3 + a) ^ m ≤ (3 + a) ^ j := pow_le_pow_right₀ (by linarith only [ha0]) hm
  have hs1 (m : ℕ) (hm : m ≤ j) (x : TorusSite i.2.2.2) : eLpNorm (fun k : TorusField i.2.2.2 => k x) 2 ((nextLaw (drift ε ℓ i) (win ε ℓ i) σ)^[m] (obsLaw ε ℓ i)) ≤ .ofReal B :=
    ((hs m).1 x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpow m hm) (by positivity)))
  have hθ : 0 ≤ B * κ := by positivity
  have hBW : B * (a * rho ε i.2.1) = b := by
    rw [hB, hb]
    field_simp
  have key := abs_corr_sub_le (M := drift ε ℓ i) (S := win ε ℓ i) (σ := σ) (μ := obsLaw ε ℓ i) (h.continuous_drift hε) hσ (A := fun x z => resp ε i (win ε ℓ i x) z) (ω := weightAt i.2.1 i.2.2.2) (c := 3) (B := B) (W := a * rho ε i.2.1)
    (θ := B * κ) (fun x => h.resp_nonneg hε _) hω ha0 (by norm_num) hB0 hθ (h.sum_driftKernel_le hε hC hK) (h.drift_sub_le hε) (b := cell β i.2.1 i.2.2.2) (fun x z => hβ.nonneg z _) (p := spot u i.2.1 i.2.2.2)
    (fun x => (hβ.sum_weightAt_le hτ hr hr' _ x).trans (mul_le_mul_of_nonneg_right (by linarith only [hτ1]) (zero_le_one.trans (hω x)))) hw h.obs_zero hw' j hs1
    (fun m hm x => by
      refine eLpNorm_sub_interpolate_le (b := cell β i.2.1 i.2.2.2) (B := B) (D := B * κ) (fun y z => hβ.nonneg z _) (fun y => hβ.sum_le _) hB0 hθ (hs1 m hm) ?_ x
      clear x
      intro x
      rcases hβ.sum_eq_or hr i.2.2.2 x with h1 | h1
      · refine .inl ⟨h1, fun z hz => ?_, le_mul_of_one_le_right hθ (hω x)⟩
        have h2 := (hβ.near hτ hr hr' _ x z hz).trans (mul_le_mul_of_nonneg_right hτδ hr.le)
        have h3 : torusNorm (spot u i.2.1 i.2.2.2 z - x) ≤ δ * i.2.1 := by rwa [← ObsSize.torusNorm_neg, neg_sub]
        refine ((hs m).2 x _ ⟨h2, h3⟩).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hB, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow m hm) (by positivity)) hκ.le
      · refine .inr ?_
        rw [div_le_iff₀ hκ] at h1
        calc 2 * B ≤ weightAt i.2.1 i.2.2.2 x * κ * B := mul_le_mul_of_nonneg_right h1 hB0
          _ = _ := by ring)
  refine key.trans ?_
  have e : B * κ * (((1 + a) * 3) ^ j * (a * rho ε i.2.1)) = b * q * κ := by
    rw [← hBW, hq]
    ring
  rw [e, hBW]
  have h1 : b * q * κ ≤ b * q := mul_le_of_le_one_right (by positivity) hκ1
  calc (j + 1) * (b * q * κ) * (2 * b + (j + 1) * (b * q * κ)) ≤ (j + 1) * (b * q * κ) * (2 * b + (j + 1) * (b * q)) := by gcongr
    _ = _ := by ring

end Phi44Eps.Proofs.FrozenLimit
