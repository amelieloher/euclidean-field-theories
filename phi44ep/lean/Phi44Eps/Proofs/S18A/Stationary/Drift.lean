module

public import Phi44Eps.Proofs.S18A.Stationary.KernelBounds
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Sources.Laplace

/-!
# The drift of the recursion and the observable

Paper `paper/phi44eps.tex`, lines 7808–7812 (Step 4). The mean `m_r(h)` has the Lipschitz matrix `G_r`, so the drift `D_{r,R} m_r(h)` has the matrix `D_{r,R} G_r`, with bounded row sums, also with the weight `1 + |x|/r`
(`drift_sub_le`, `sum_driftKernel_le`), and small increments (`exists_drift_shift`); the observable `r^{(3-α)/2} f` has a weight of total size `C r^{(3+α)/2}` (`hasWeight_wave`). The constants do not depend on the coupling.
-/

public section

open Filter Finset
open scoped Topology Matrix

namespace Phi44Eps.Proofs.FrozenLimit

open FrozenDrift

/-- The basic conditions and the row sums of the correlations at the two lengths. -/
structure Corr (ε ℓ C : ℝ) (i : Data) : Prop where
  far : Rows ε ℓ C i
  row : ∀ x, ∑ z, pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 0) x z * (1 + torusNorm (z - x) / i.2.1) ≤ C * i.2.1 ^ alphaExp ε

/-- The mean `m_r(h)`. -/
@[expose] noncomputable def mean (ε : ℝ) (i : Data) (h : TorusField i.2.2.2) : TorusField i.2.2.2 := fieldMean (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 h)

/-- The response of a combination `c` of the means to the source. -/
@[expose] noncomputable def resp (ε : ℝ) (i : Data) (c : TorusField i.2.2.2) (z : TorusSite i.2.2.2) : ℝ := ∑ x, |c x| * pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 0) x z

variable {ε ℓ C : ℝ} {i : Data}

theorem Corr.pos (h : Corr ε ℓ C i) : 0 < i.2.1 := one_pos.trans_le h.far.one_le

theorem Corr.pair_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (h : Corr ε ℓ C i) (x z : TorusSite i.2.2.2) : 0 ≤ pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 0) x z := torus_pair_nonneg hε h.far.param h.pos x z

theorem Corr.resp_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (h : Corr ε ℓ C i) (c : TorusField i.2.2.2) (z : TorusSite i.2.2.2) : 0 ≤ resp ε i c z := sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (h.pair_nonneg hε x z)

theorem Corr.mean_zero (h : Corr ε ℓ C i) : mean ε i 0 = 0 := funext fun x => torus_mean_zero h.far.param x

/-- A combination of the means is Lipschitz. -/
theorem Corr.pair_mean_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (h : Corr ε ℓ C i) (c k k' : TorusField i.2.2.2) : |∑ x, c x * mean ε i k x - ∑ x, c x * mean ε i k' x| ≤ ∑ z, resp ε i c z * |k z - k' z| := by
  have h1 (x : TorusSite i.2.2.2) : |mean ε i k x - mean ε i k' x| ≤ ∑ z, pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 0) x z * |k z - k' z| := by
    have h2 := Sources.abs_fieldMean_sub_le h.far.param (isFerromagnetic_torus hε (n := i.2.2.2) (lam := i.2.2.1) h.pos) k' (k - k') x
    rw [add_sub_cancel] at h2
    exact h2
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [resp, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left (h1 x) (abs_nonneg _)).trans_eq ?_
  simp only [mul_sum, mul_assoc]

theorem Corr.sum_resp_weight_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (h : Corr ε ℓ C i) (c : TorusField i.2.2.2) : ∑ z, resp ε i c z * weightAt i.2.1 i.2.2.2 z ≤ (∑ x, |c x| * weightAt i.2.1 i.2.2.2 x) * (C * i.2.1 ^ alphaExp ε) := by
  have hr := h.pos
  simp only [resp, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hx := zero_le_one.trans (Cells.one_le_weightAt hr i.2.2.2 x)
  calc ∑ z, |c x| * pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 0) x z * weightAt i.2.1 i.2.2.2 z
      ≤ ∑ z, |c x| * weightAt i.2.1 i.2.2.2 x * (pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 0) x z * (1 + torusNorm (z - x) / i.2.1)) := by
        refine sum_le_sum fun z _ => ?_
        refine (mul_le_mul_of_nonneg_left (Cells.weightAt_le hr i.2.2.2 x z) (mul_nonneg (abs_nonneg _) (h.pair_nonneg hε x z))).trans_eq ?_
        ring
    _ = |c x| * weightAt i.2.1 i.2.2.2 x * ∑ z, pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 0) x z * (1 + torusNorm (z - x) / i.2.1) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.row x) (mul_nonneg (abs_nonneg _) hx)

theorem Corr.sum_resp_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (h : Corr ε ℓ C i) (c : TorusField i.2.2.2) : ∑ z, resp ε i c z ≤ (∑ x, |c x|) * (C * i.2.1 ^ alphaExp ε) := by
  have hr := h.pos
  simp only [resp, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun z _ => ?_) (h.row x)) (abs_nonneg _)
  exact le_mul_of_one_le_right (h.pair_nonneg hε x z) (le_add_of_nonneg_right (div_nonneg (FiniteSet.torusNorm_nonneg _) hr.le))

/-- The drift `D_{r,R} m_r(h)`. -/
@[expose] noncomputable def drift (ε ℓ : ℝ) (i : Data) (h : TorusField i.2.2.2) : TorusField i.2.2.2 := win ε ℓ i *ᵥ mean ε i h

theorem drift_apply (k : TorusField i.2.2.2) (x : TorusSite i.2.2.2) : drift ε ℓ i k x = ∑ y, win ε ℓ i x y * mean ε i k y := rfl

/-- The Lipschitz matrix of the drift. -/
theorem Corr.drift_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (h : Corr ε ℓ C i) (k k' : TorusField i.2.2.2) (x : TorusSite i.2.2.2) :
    |drift ε ℓ i k x - drift ε ℓ i k' x| ≤ ∑ z, resp ε i (win ε ℓ i x) z * |k z - k' z| := h.pair_mean_sub_le hε (win ε ℓ i x) k k'

theorem Corr.drift_zero (h : Corr ε ℓ C i) : drift ε ℓ i 0 = 0 := by rw [drift, h.mean_zero, Matrix.mulVec_zero]

theorem Corr.continuous_drift (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (h : Corr ε ℓ C i) : Continuous (drift ε ℓ i) :=
  continuous_pi fun x => HasWeight.continuous (w := resp ε i (win ε ℓ i x)) ⟨h.resp_nonneg hε _, fun k k' => h.drift_sub_le hε k k' x⟩

variable {A : ℝ}

theorem Corr.sum_driftKernel_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hC : 0 ≤ C) (h : Corr ε ℓ C i) (hK : Ker ε ℓ A i) (x : TorusSite i.2.2.2) :
    ∑ z, resp ε i (win ε ℓ i x) z * weightAt i.2.1 i.2.2.2 z ≤ A * C * weightAt i.2.1 i.2.2.2 x := by
  have hr := h.pos
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  have hx := zero_le_one.trans (Cells.one_le_weightAt hr i.2.2.2 x)
  have h1 : ∑ y, |win ε ℓ i x y| * weightAt i.2.1 i.2.2.2 y ≤ weightAt i.2.1 i.2.2.2 x * (A * (i.2.1 ^ alphaExp ε)⁻¹) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK.row x) hx)
    rw [mul_sum]
    refine sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (Cells.weightAt_le hr i.2.2.2 x y) (abs_nonneg _)).trans_eq ?_
    ring
  refine (h.sum_resp_weight_le hε _).trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_)
  field_simp

/-- The increment of the drift between two near points. -/
theorem Corr.exists_drift_shift (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hC : 0 ≤ C) (h : Corr ε ℓ C i) {η δ : ℝ} (hS : Shift ε ℓ η δ i) (x x' : TorusSite i.2.2.2) (hx : torusNorm (x - x') ≤ δ * i.2.1) :
    ∃ Γ : TorusField i.2.2.2, (∀ z, 0 ≤ Γ z) ∧ (∀ k, |drift ε ℓ i k x - drift ε ℓ i k x'| ≤ ∑ z, Γ z * |k z|) ∧ ∑ z, Γ z ≤ η * C := by
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos h.pos _
  refine ⟨resp ε i fun y => win ε ℓ i x y - win ε ℓ i x' y, h.resp_nonneg hε _, fun k => ?_, ?_⟩
  · have h1 := h.pair_mean_sub_le hε (fun y => win ε ℓ i x y - win ε ℓ i x' y) k 0
    simp only [h.mean_zero, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero, sub_mul, sum_sub_distrib] at h1
    exact h1
  · refine (h.sum_resp_le hε _).trans ((mul_le_mul_of_nonneg_right (hS.row x x' hx) (by positivity)).trans_eq ?_)
    field_simp

/-- The observable in natural units, `r^{(3-α)/2} f`. -/
@[expose] noncomputable def obs (ε ℓ : ℝ) (i : Data) (h : TorusField i.2.2.2) : ℝ := i.2.1 ^ 3 / rho ε i.2.1 * farPrediction i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * ℓ) h

theorem obs_eq (k : TorusField i.2.2.2) : obs ε ℓ i k = ∑ x, i.2.1 ^ 3 / rho ε i.2.1 * farWave i.2.2.2 (i.2.1 * ℓ) x * mean ε i k x := by
  simp only [obs, farPrediction, dotProduct, mul_sum, mul_assoc, mean]

theorem Corr.obs_zero (h : Corr ε ℓ C i) : obs ε ℓ i 0 = 0 := by
  rw [obs_eq, h.mean_zero]
  simp

theorem Corr.exists_hasWeight_obs (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hC : 0 ≤ C) (h : Corr ε ℓ C i) (hK : Ker ε ℓ A i) :
    ∃ w, HasWeight w (obs ε ℓ i) ∧ ∑ x, w x * weightAt i.2.1 i.2.2.2 x ≤ A * C * rho ε i.2.1 := by
  have hr := h.pos
  have hρ := rho_pos ε hr
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  refine ⟨resp ε i fun x => i.2.1 ^ 3 / rho ε i.2.1 * farWave i.2.2.2 (i.2.1 * ℓ) x, ⟨h.resp_nonneg hε _, fun k k' => ?_⟩, ?_⟩
  · rw [obs_eq, obs_eq]
    exact h.pair_mean_sub_le hε _ k k'
  · refine (h.sum_resp_weight_le hε _).trans ?_
    have e : ∑ x, |i.2.1 ^ 3 / rho ε i.2.1 * farWave i.2.2.2 (i.2.1 * ℓ) x| * weightAt i.2.1 i.2.2.2 x = i.2.1 ^ 3 / rho ε i.2.1 * ∑ x, |farWave i.2.2.2 (i.2.1 * ℓ) x| * weightAt i.2.1 i.2.2.2 x := by
      simp only [abs_mul, abs_of_pos (show 0 < i.2.1 ^ 3 / rho ε i.2.1 by positivity), mul_assoc, mul_sum]
    rw [e]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK.heat (by positivity)) (by positivity)).trans_eq ?_
    have h1 := rho_mul_self ε hr
    calc _ = A * C * (i.2.1 ^ 3 * i.2.1 ^ alphaExp ε) / rho ε i.2.1 := by ring
      _ = _ := by rw [← h1]; field_simp

end Phi44Eps.Proofs.FrozenLimit
