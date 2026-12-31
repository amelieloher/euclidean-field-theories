module

public import YMFlow.M456.Proofs.SeparatedTest.Transfer
public import YMFlow.M456.Proofs.SeparatedTest.Split
public import YMFlow.M456.Proofs.SeparatedTest.Consts
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Torus.Torus01

/-!
# l.separatedtest, helper: one level

At one level `m` with `α = β_m ≥ 1` and the torus of side `L`: the cube, the test function `F̃` and its bounds,
from the transfer (`transfer_bounds`), the SU estimate `ρ(V) - ½|pr V|² = O(|V|³)` and (e.sixth) (13:432-434).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- `K₁ = 1/ε_* + R_* + 2`. -/
def K1 (εs Rs : ℝ) : ℝ := 1 / εs + Rs + 2

/-- The bound of the variance of `F̃`. -/
def Vb (N : ℕ) (CK : ℝ) : ℝ := Lib.Taylor.nC N * (Lib.Taylor.nC N + 2) * CK ^ 2 / 4 + Lib.Taylor.nC N ^ 2 / 4

/-- The cone of l.maxwell at one level. -/
def ConeAt (εs Rs : ℝ) (Γ : Kern) : Prop :=
  ∀ R : ℝ, Rs ≤ R → ∀ y x : Pt ℤ, (∀ i : Dir, i ≠ 3 → |(x i : ℝ)| ≤ εs * R) → |(x 3 : ℝ) - R| ≤ εs * R →
    1 / (4 * Real.pi ^ 2 * R ^ 4) ≤ curlCov Γ (y, plane12) (y + x, plane12)

theorem cone_Y {Γ : Kern} {εs Rs : ℝ} (hcone : ConeAt εs Rs Γ) {Rb a : ℕ} (hRs : Rs ≤ Rb)
    (hae : (a : ℝ) ≤ εs * Rb) :
    ∀ y ∈ Lib.Torus.cubeN a, 1 / (4 * Real.pi ^ 2 * (Rb : ℝ) ^ 4) ≤ curlCov Γ (q0 Rb) (y, plane12) := by
  intro y hy
  have hb : ∀ i, |((y i : ℤ) : ℝ)| ≤ εs * Rb := fun i => by
    have h1 : |y i| ≤ (a : ℤ) := mem_Ycube.1 hy i
    have : |((y i : ℤ) : ℝ)| ≤ (a : ℝ) := by exact_mod_cast h1
    linarith
  have h := hcone Rb hRs (-eR Rb) (y + eR Rb) (fun i hi => by simpa [eR, hi] using hb i)
    (by simpa [eR] using hb 3)
  have e : -eR Rb + (y + eR Rb) = y := by abel
  rwa [e] at h

theorem continuous_lin_fZ (α : ℝ) (w : Pt (Torus L)) (r : ℕ) (t : Finset (Pt ℤ × LieIdx N)) :
    Continuous (lin (fZ α w r) t 1) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_fZ α w r i)

theorem continuous_tF (α : ℝ) (w : Pt (Torus L)) (r : ℕ) (t : LieIdx N → Finset (Pt ℤ × LieIdx N)) (n : ℕ) :
    Continuous (tF (fZ α w r) t n) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (continuous_lin_fZ α w r _).mul (continuous_lin_fZ α w r _))

theorem continuous_tP (α : ℝ) (w : Pt (Torus L)) (r : ℕ) (i0 : LieIdx N → Pt ℤ × LieIdx N) :
    Continuous (tP (fZ α w r) i0) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (continuous_lin_fZ α w r _).mul (continuous_lin_fZ α w r _))

theorem continuous_plaqRho : Continuous (plaqRho (N := N) (L := L)) :=
  (continuous_rho N).comp (Lib.Misc.continuous_hol _)

/-- `αρ = ½|Z_{q₀}|² + D` with `‖D‖₂ ≤ Cα^{-1/2}` (13:433-434): the covariance with `Y` drops by at most
`(C_ρ²C₆⁶ + var Y)α^{-1/2}/2`. -/
theorem su_split {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ] {α Cρ C6 : ℝ} (hα : 0 < α)
    (hC6 : 0 ≤ C6) (hρ : ∀ V : SU N, |rho V - ‖skewPart (Lib.SUChart.mat V)‖ ^ 2 / 2| ≤ Cρ * absSU V ^ 3)
    (h6 : M456.LpLe μ 6 (fun U => absSU (hol U (plaq0 L))) (C6 * α ^ (-(1 / 2 : ℝ))))
    {P Y : Field (Torus L) (SU N) → ℝ} (hP : Continuous P) (hY : Continuous Y)
    (hPe : ∀ U, P U = α / 2 * ‖skewPart (Lib.SUChart.mat (hol U (plaq0 L)))‖ ^ 2) :
    ∫ x, (P x - ∫ y, P y ∂μ) * (Y x - ∫ y, Y y ∂μ) ∂μ -
        (Cρ ^ 2 * C6 ^ 6 + ∫ x, (Y x - ∫ y, Y y ∂μ) ^ 2 ∂μ) / 2 * α ^ (-(1 / 2 : ℝ)) ≤
      ∫ x, (α * plaqRho x - ∫ y, α * plaqRho y ∂μ) * (Y x - ∫ y, Y y ∂μ) ∂μ := by
  set u := α ^ (-(1 / 2 : ℝ)) with hu_def
  have hu0 : 0 < u := Real.rpow_pos_of_pos hα _
  have hu : Real.sqrt α * u = 1 := by
    rw [Real.sqrt_eq_rpow, hu_def, ← Real.rpow_add hα]
    norm_num
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hαu : α * u ^ 2 = 1 := by rw [← hsq, ← mul_pow, hu, one_pow]
  have hD : Continuous fun U => α * plaqRho U - P U := (continuous_const.mul continuous_plaqRho).sub hP
  have key := cov_add_lower (μ := μ) hP hD hY (Real.sqrt_pos.2 hα)
  have e : ∀ x, P x + (α * plaqRho x - P x) = α * plaqRho x := fun x => by ring
  simp only [e] at key
  have hpt : ∀ U, (α * plaqRho U - P U) ^ 2 ≤ α ^ 2 * Cρ ^ 2 * absSU (hol U (plaq0 L)) ^ 6 := by
    intro U
    have h1 : α * plaqRho U - P U =
        α * (rho (hol U (plaq0 L)) - ‖skewPart (Lib.SUChart.mat (hol U (plaq0 L)))‖ ^ 2 / 2) := by
      rw [hPe]; unfold plaqRho; ring
    have h2 : |α * plaqRho U - P U| ≤ α * (Cρ * absSU (hol U (plaq0 L)) ^ 3) := by
      rw [h1, abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left (hρ _) hα.le
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3
    calc _ ≤ _ := h3
      _ = _ := by ring
  have hcont6 : Continuous fun U : Field (Torus L) (SU N) => absSU (hol U (plaq0 L)) :=
    Lib.Misc.continuous_absSU.comp (Lib.Misc.continuous_hol _)
  have hI := integral_mono (f := fun U => (α * plaqRho U - P U) ^ 2)
    (g := fun U => α ^ 2 * Cρ ^ 2 * absSU (hol U (plaq0 L)) ^ 6) (integrable_of_cont (μ := μ) (hD.pow 2))
    (integrable_of_cont (continuous_const.mul (hcont6.pow 6))) hpt
  rw [integral_const_mul] at hI
  have h6' := integral_pow6_le h6 (by positivity) (M := 2) fun U => by
    rw [abs_of_nonneg (Lib.Misc.absSU_nonneg' _)]; exact Lib.Misc.absSU_le_two _
  have hI2 : ∫ x, (α * plaqRho x - P x) ^ 2 ∂μ ≤ α ^ 2 * Cρ ^ 2 * (C6 * u) ^ 6 :=
    hI.trans (mul_le_mul_of_nonneg_left h6' (by positivity))
  have hvar0 : 0 ≤ ∫ x, (Y x - ∫ y, Y y ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have ht1 : Real.sqrt α * ∫ x, (α * plaqRho x - P x) ^ 2 ∂μ ≤ Cρ ^ 2 * C6 ^ 6 * u := by
    calc _ ≤ Real.sqrt α * (α ^ 2 * Cρ ^ 2 * (C6 * u) ^ 6) :=
          mul_le_mul_of_nonneg_left hI2 (Real.sqrt_nonneg _)
      _ = Cρ ^ 2 * C6 ^ 6 * ((Real.sqrt α * u) * (α * u ^ 2) ^ 2 * u) := by ring
      _ = _ := by rw [hu, hαu]; ring
  have ht2 : (∫ x, (Y x - ∫ y, Y y ∂μ) ^ 2 ∂μ) / Real.sqrt α = (∫ x, (Y x - ∫ y, Y y ∂μ) ^ 2 ∂μ) * u := by
    rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hu]
  rw [ht2] at key
  nlinarith

/-- The numbers: `X = n²ε₀ ≤ C'R⁸α^{-θ₀} ≤ 1` and `d n γ₀²/2 ≥ c R⁻⁴`, `γ₀ = 1/(4π²R̄⁴)`. -/
theorem numbers {d CMM K α R n Rb : ℝ} (hd : 0 ≤ d) (hCMM : 0 ≤ CMM) (hK : 0 < K) (hR : 1 ≤ R) (hRb0 : 0 < Rb)
    (hRb : Rb ≤ K * R) (hn1 : R ^ 4 ≤ n) (hn2 : n ≤ (3 * K * R) ^ 4) (hα : 0 < α)
    (hR8 : (3 * K) ^ 8 * CMM * R ^ 8 ≤ α ^ theta0) :
    n ^ 2 * (CMM * α ^ (-theta0)) ≤ (3 * K) ^ 8 * CMM * R ^ 8 * α ^ (-theta0) ∧
    n ^ 2 * (CMM * α ^ (-theta0)) ≤ 1 ∧
    d / (32 * Real.pi ^ 4 * K ^ 8) * R ^ (-4 : ℤ) ≤ d * n * (1 / (4 * Real.pi ^ 2 * Rb ^ 4)) ^ 2 / 2 := by
  have hn0 : 0 ≤ n := le_trans (by positivity) hn1
  have hθ : 0 < α ^ theta0 := Real.rpow_pos_of_pos hα _
  have hneg : α ^ (-theta0) = (α ^ theta0)⁻¹ := Real.rpow_neg hα.le _
  have h1 : n ^ 2 * (CMM * α ^ (-theta0)) ≤ (3 * K) ^ 8 * CMM * R ^ 8 * α ^ (-theta0) := by
    have : n ^ 2 ≤ (3 * K) ^ 8 * R ^ 8 := by
      calc n ^ 2 ≤ ((3 * K * R) ^ 4) ^ 2 := pow_le_pow_left₀ hn0 hn2 2
        _ = _ := by ring
    have hc : 0 ≤ CMM * α ^ (-theta0) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hc]
  refine ⟨h1, h1.trans ?_, ?_⟩
  · rw [hneg, ← div_eq_mul_inv, div_le_one hθ]
    exact hR8
  · have hRb8 : Rb ^ 8 ≤ (K * R) ^ 8 := pow_le_pow_left₀ hRb0.le hRb 8
    have e1 : d / (32 * Real.pi ^ 4 * K ^ 8) * R ^ (-4 : ℤ) =
        d * R ^ 4 / (32 * Real.pi ^ 4 * (K * R) ^ 8) := by
      rw [zpow_neg, zpow_ofNat]
      field_simp
    have e2 : d * n * (1 / (4 * Real.pi ^ 2 * Rb ^ 4)) ^ 2 / 2 = d * n / (32 * Real.pi ^ 4 * Rb ^ 8) := by
      field_simp
      ring
    rw [e1, e2]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn1 hd) (by positivity)
      (mul_le_mul_of_nonneg_left hRb8 (by positivity))

end YMFlow.M456.Proofs.SeparatedTest
