module

public import Phi44Eps.Proofs.S17.Upper.Weighted
import Phi44Eps.Proofs.S16.MobilityBounds.HeatSums
import Phi44Eps.Proofs.S16.MobilityBounds.Moments
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-! # Kernel estimates for the deterministic static terms

Paper lines 7469 and 7473. Interpolating a small supremum with a weighted
mass gives a small squared kernel norm. The heat defect has small
weighted mass by the time-derivative estimate of the heat kernel.
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

variable {M : ObsModel}

/-- Weighted absolute masses are submultiplicative for convolution
operators, including signed kernels. -/
theorem mass_abs_mul {A B : M.Mat} (hA : IsConv A) (hB : IsConv B) {a : ℝ} (ha : 0 ≤ a) :
    mass a (fun x y => |(A * B) x y|) ≤ mass a (fun x y => |A x y|) * mass a (fun x y => |B x y|) := by
  let A' : M.Mat := fun x y => |A x y|
  let B' : M.Mat := fun x y => |B x y|
  have hA' : IsConv A' := fun x y => congrArg abs (hA x y)
  have hB' : IsConv B' := fun x y => congrArg abs (hB x y)
  have h : mass a (fun x y => |(A * B) x y|) ≤ mass a (A' * B') := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    change |(A * B) x 0| ≤ (A' * B') x 0
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => by rw [abs_mul])
  exact h.trans (hA'.mass_mul_le (fun x => abs_nonneg _) (fun x => abs_nonneg _) ha)

/-- A fixed signed convolution is dominated by its absolute kernel in
`𝒲_s`, so the deterministic form of (e.junc.conv) applies. -/
theorem weighted_abs_convolution {R s c D Λ : ℝ} (hs : 0 ≤ s) (h u : M.Fld) (hu : 0 ≤ u) (x₀ : TorusSite M.N)
    {A : M.Mat} (hA : IsConv A)
    (hconv : ∀ ker : M.Fld, 0 ≤ ker → ∀ v : M.Fld,
      M.weightedSq R h x₀ s (fun _ => Matrix.circulant ker *ᵥ v) ≤
        ENNReal.ofReal (D * Λ * kernelNorm c R ker ^ 2 * starNormSq (c / 8) R x₀ v)) :
    M.weightedSq R h x₀ s (fun _ => A *ᵥ u) ≤
      ENNReal.ofReal (D * Λ * kernelNorm c R (fun x => |A x 0|) ^ 2 * starNormSq (c / 8) R x₀ u) := by
  let ker : M.Fld := fun x => |A x 0|
  have hk : 0 ≤ ker := fun _ => abs_nonneg _
  refine (weighted_mono (R := R) hs h x₀ (f := fun _ => A *ᵥ u) (g := fun _ => Matrix.circulant ker *ᵥ u) ?_).trans (hconv ker hk u)
  intro q x
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hN : 0 ≤ ∑ y, Matrix.circulant ker x y * u y := sum_nonneg fun y _ => by rw [Matrix.circulant_apply]; exact mul_nonneg (hk _) (hu y)
  rw [abs_of_nonneg hN]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hu y), Matrix.circulant_apply, hA x y]

/-- A small supremum and a bounded exponential mass imply a small squared
kernel norm. This is the weighted interpolation used in line 7469. -/
theorem kernel_interpolate {c R U V : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 1 ≤ R) (hU : 0 ≤ U)
    (k : M.Fld) (hk : 0 ≤ k) (hpoint : ∀ x, k x ≤ U)
    (hmass : ∑ x, Real.exp (2 * c * torusNorm x / R) * k x ≤ V) :
    kernelNorm c R k ^ 2 ≤ V * U * (512 * (6 / c) ^ 3) * R ^ 3 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hcauchy := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (TorusSite M.N))
    (r := fun x => k x * Real.exp (c * torusNorm x / (2 * R)))
    (f := fun x => Real.exp (2 * c * torusNorm x / R) * k x)
    (g := fun x => U * decayWeight c R x)
    (fun x _ => mul_nonneg (Real.exp_pos _).le (hk x))
    (fun x _ => mul_nonneg hU (Real.exp_pos _).le)
    (fun x _ => by
      calc (k x * Real.exp (c * torusNorm x / (2 * R))) ^ 2 = k x ^ 2 * Real.exp (c * torusNorm x / R) := by
            rw [mul_pow, ← Real.exp_nat_mul]; push_cast; congr 2; field_simp
        _ ≤ (U * k x) * Real.exp (c * torusNorm x / R) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg (hk x) (sub_nonneg.mpr (hpoint x))]) (Real.exp_pos _).le
        _ = _ := by
          unfold decayWeight
          rw [show c * torusNorm x / R = 2 * c * torusNorm x / R + -(c * torusNorm x / R) by ring, Real.exp_add]
          ring_nf)
  have hsum : ∑ x : TorusSite M.N, decayWeight c R x ≤ 512 * (6 / c) ^ 3 * R ^ 3 := by
    have h := Dependence.sum_decayWeight_le (N := M.N) hc hc1 hR 0
    calc _ = ∑ x : TorusSite M.N, decayWeight c R (-x) := (Equiv.sum_comp (Equiv.neg _) _).symm
      _ ≤ _ := by simpa only [zero_sub] using h
  unfold kernelNorm
  calc _ ≤ (∑ x, Real.exp (2 * c * torusNorm x / R) * k x) * ∑ x, U * decayWeight c R x := hcauchy
    _ ≤ V * (U * (512 * (6 / c) ^ 3 * R ^ 3)) := by
      refine mul_le_mul hmass ?_ (sum_nonneg fun x _ => mul_nonneg hU (Real.exp_pos _).le) ((sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hk x)).trans hmass)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum hU
    _ = _ := by ring

/-- The weighted mass of the heat defect at line 7473, with a universal
constant, for all `2 ≤ R`, `0 ≤ r ≤ R`, `0 ≤ c ≤ 1`. -/
theorem exists_heat_defect_mass : ∃ C : ℝ, 0 < C ∧ ∀ (M : ObsModel) (R r c : ℝ),
    2 ≤ R → 0 ≤ r → r ≤ R → 0 ≤ c → c ≤ 1 →
    mass (c / (2 * R)) (fun x y => |((1 - M.smooth r * M.smooth r) * M.smooth R) x y|) ≤ C * (r / R) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_heat_diff_le
  refine ⟨2 * C, by positivity, fun M R r c hR hr hrR hc hc1 => ?_⟩
  have hR0 : 0 < R := by linarith
  let t := R ^ 2 / 2
  let ρ := √t
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hρsq : ρ ^ 2 = t := Real.sq_sqrt ht
  have hρ : 1 ≤ ρ := Real.one_le_sqrt.mpr (by dsimp [t]; nlinarith only [hR, sq_nonneg (R - 2)])
  have hρ0 := zero_lt_one.trans_le hρ
  have hρR : ρ ≤ R := by apply (Real.sqrt_le_iff).2; exact ⟨hR0.le, by dsimp [t]; nlinarith only [sq_nonneg R]⟩
  have hru : r ^ 2 ≤ 4 * ρ ^ 2 := by rw [hρsq]; dsimp [t]; nlinarith only [mul_nonneg (sub_nonneg.mpr hrR) (add_nonneg hr hR0.le), sq_nonneg R]
  have h1 := h M.N ρ t (r ^ 2) hρ hρsq.le (by rw [hρsq]; linarith only [ht]) (sq_nonneg r) hru
  have hmat : (1 - M.smooth r * M.smooth r) * M.smooth R = heat M.N t - heat M.N (t + r ^ 2) := by
    rw [sub_mul, one_mul]
    simp only [← heat_half, heat_mul, add_halves, t, add_comm (r ^ 2)]
  have hle (x : TorusSite M.N) : c / (2 * R) * torusNorm x ≤ torusNorm x / ρ := by
    have h1 : c / (2 * R) ≤ 1 / ρ := (div_le_div_of_nonneg_right hc1 (by positivity)).trans (div_le_div_of_nonneg_left zero_le_one hρ0 (by linarith))
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using mul_le_mul_of_nonneg_right h1 (FiniteSet.torusNorm_nonneg x)
  rw [hmat]
  unfold mass
  calc _ ≤ ∑ x : TorusSite M.N, Real.exp (torusNorm x / ρ) * |torusHeatKernel M.N t x - torusHeatKernel M.N (t + r ^ 2) x| := by
        refine sum_le_sum fun x _ => ?_
        change Real.exp (c / (2 * R) * torusNorm x) * |(heat M.N t - heat M.N (t + r ^ 2)) x 0| ≤ _
        rw [Matrix.sub_apply, heat_apply_zero, heat_apply_zero]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hle x)) (abs_nonneg _)
    _ ≤ C * (r ^ 2 / ρ ^ 2) := h1
    _ = _ := by rw [hρsq]; dsimp [t]; field_simp

/-- The window has weighted mass at most `C s^{-α}` at the larger scale.
Apply the mobility mass estimate with starting length `s`. -/
theorem exists_window_mass : ∃ C : ℝ, 0 < C ∧ ∀ (M : ObsModel), M.IsAdmissible → ∀ (s R a : ℝ),
    1 ≤ s → s ≤ R → 0 ≤ a → a * R ≤ 1 →
      mass a (M.window s (.ofReal R)) ≤ C * s ^ (-M.α) := by
  obtain ⟨m, hm, _, _, h⟩ := SmoothGrad.exists_d_inv_bounds
  refine ⟨momentConst / m, div_pos momentConst_pos hm, fun M ha s R a hs hsR ha0 haR => ?_⟩
  let M' : ObsModel := { M with s₀ := s }
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ha' : M'.IsAdmissible := ⟨ha.ε_nonneg, ha.ε_le, ha.param, hs0⟩
  have hθ : 0 < M.d s := ObsLaws.θ_pos ha'
  have h1 := mass_mobility_le (M := M') ha' hs hsR ha0 haR
  have e : mass a (M.window s (.ofReal R)) = M.d s * mass a (M'.mobility (.ofReal R)) := by
    unfold mass
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ObsModel.mobility, Matrix.smul_apply, smul_eq_mul]
    change Real.exp (a * torusNorm x) * M.window s (.ofReal R) x 0 = M.d s * (Real.exp (a * torusNorm x) * ((M.d s)⁻¹ * M.window s (.ofReal R) x 0))
    field_simp [hθ.ne']
  have hd : M.d s ≤ m⁻¹ * s ^ (-M.α) := by
    rw [Real.rpow_neg hs0.le, ← mul_inv]
    exact le_inv_of_le_inv₀ (mul_pos hm (Real.rpow_pos_of_pos hs0 _)) ((h M ha s hs0).1)
  rw [e]
  calc _ ≤ M.d s * momentConst := mul_le_mul_of_nonneg_left h1 hθ.le
    _ ≤ (m⁻¹ * s ^ (-M.α)) * momentConst := mul_le_mul_of_nonneg_right hd momentConst_pos.le
    _ = _ := by ring

end Phi44Eps.Proofs.Upper
