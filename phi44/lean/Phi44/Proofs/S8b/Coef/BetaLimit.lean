module

public import Phi44.Proofs.S8b.Coef.BetaLatticeIncrement
public import Phi44.Proofs.S8b.Coef.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The quartic coefficient limit

The geometric bound on consecutive massless moments and the logarithmic
annulus average identify the limit. The scheduled mass comparison then
gives the claimed rate for the quartic flow coefficient (paper lines
2170–2178).
-/

open Filter Real
open scoped Topology

namespace Phi44.Proofs

/-- Conversion from a block-scale power to the geometric sequence in the
annulus argument. -/
public theorem coef_stepMoment_limit_rate
    (hk : StepKernels.onZ4.Stmt) (hg : LatticeGreenFunction.Stmt)
    (hasym : LatticeGreen.asymptotics.Stmt) (hann : CoefficientAnnulus.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (p : ℕ) (hp : p ≤ 1) (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ m : ℕ, 1 ≤ m → |coef_stepMoment b m ν p - coef_stepMoment b (m - 1) ν p| ≤
      C * ((b : ℝ) ^ m) ^ (-c)) (m : ℕ) :
    let A := (4 * Real.pi ^ 2 * ν)⁻¹ ^ (p + 2) * (2 * Real.pi ^ 2 / (4 : ℝ) ^ p) * Real.log b
    |coef_stepMoment b m ν p - A| ≤ (C / (1 - (b : ℝ) ^ (-c))) * ((b : ℝ) ^ m) ^ (-c) := by
  intro A
  let r := (b : ℝ) ^ (-c)
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hr : 0 ≤ r := rpow_nonneg hb₀.le _
  have hr' : r < 1 := rpow_lt_one_of_one_lt_of_neg hb₁ (neg_lt_zero.mpr hc)
  have he (j : ℕ) : ((b : ℝ) ^ j) ^ (-c) = r ^ j := by
    rw [← rpow_natCast_mul hb₀.le, ← rpow_mul_natCast hb₀.le, mul_comm]
  have hdiff (j : ℕ) : |coef_stepMoment b (j + 1) ν p - coef_stepMoment b j ν p| ≤ C * r ^ j := by
    have H := h (j + 1) (by omega)
    rw [Nat.add_sub_cancel, he, pow_succ] at H
    exact H.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hr _) hr'.le) hC)
  rw [he]
  exact (coef_stepMoment_identify hk hg hasym hann b hb ho p hp ν hν C r hr hr' hdiff).2 m

/-- Proposition 8.12's bound for the quartic coefficient, including both
the lattice convergence rate and the scheduled mass error. -/
public theorem coef_beta_limit
    (hpart : ReferenceTotals.partRef.Stmt) (hgt : GaussianReference.Stmt)
    (hlevels : ConsecutiveLevels.Stmt) (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt)
    (hw : GaussianStepTerms.Stmt) (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hd : ReferenceKernels.massDerivative.Stmt)
    (hl : ReferenceChain.onZ4.Stmt) (hk : StepKernels.Stmt) (hkl : StepKernels.onZ4.Stmt)
    (hgreen : LatticeGreenFunction.Stmt) (hasym : LatticeGreen.asymptotics.Stmt) (hann : CoefficientAnnulus.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 64 ≤ b → Odd b →
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] {θ : ℝ}, IsDepthRatio b θ Q → θ ≤ 1 →
        ∀ (s : Stop b θ M) (m : ℕ), m < s.n → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      |betaCoef b m (levelSide Q b M (m + 1)) ν (s.sched m) - 9 * log b / (8 * Real.pi ^ 2)| ≤
        C * (((b : ℝ) ^ m) ^ (-c) + ((b : ℝ) ^ m / (b : ℝ) ^ s.n) ^ c) := by
  filter_upwards [coef_scheduled_beta_mass hw hs hv hg hgt hd hr hl hc hk hkl,
    coef_beta_moment_increment hpart hgt hlevels hr hc hw hs hv hg hd hl hk hkl] with ρ hmass hinc
  intro b _ hb ho
  have hb' : 3 ≤ b := by omega
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨B, hB, hmass⟩ := hmass b hb' ho
  obtain ⟨c, hc₀, A, hA, hinc⟩ := hinc b hb ho
  let c' := min c 1
  let K := 36 * (A / (1 - (b : ℝ) ^ (-c)))
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos (by norm_num) (div_pos hA (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg hb₁ (neg_lt_zero.mpr hc₀))))
  refine ⟨c', lt_min hc₀ one_pos, B + K, add_pos hB hK, ?_⟩
  intro Q M _ θ hQ hθ s m hm ν hν
  let L := (b : ℝ) ^ m
  let r := L / (b : ℝ) ^ s.n
  have hL : 1 ≤ L := one_le_pow₀ hb₁.le
  have hr₀ : 0 < r := by dsimp [r, L]; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hb₁.le hm.le)
  have hν₀ : 0 < ν := by linarith [hν.1]
  have hν₂ : ν ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ hν₀.le hν.2 2).trans_eq (by norm_num)
  let A₀ := (4 * Real.pi ^ 2 * ν)⁻¹ ^ 2 * (2 * Real.pi ^ 2) * log b
  have hl := coef_stepMoment_limit_rate hkl hgreen hasym hann b hb' ho 0 (by omega) ν hν hc₀ hA.le
    (fun m hm => hinc m hm ν hν) m
  norm_num only [Nat.zero_add, pow_zero, div_one] at hl
  change |coef_stepMoment b m ν 0 - A₀| ≤ _ at hl
  have he : 9 * ν ^ 2 * A₀ = 9 * log b / (8 * Real.pi ^ 2) := by
    dsimp only [A₀]
    field_simp [Real.pi_ne_zero, hν₀.ne']
    ring
  have hl' : |9 * ν ^ 2 * coef_stepMoment b m ν 0 - 9 * log b / (8 * Real.pi ^ 2)| ≤ K * L ^ (-c) := by
    rw [← he, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul (show 9 * ν ^ 2 ≤ 36 by linarith only [hν₂]) hl (abs_nonneg _) (by norm_num)).trans_eq ?_
    dsimp only [K, L]
    ring
  have hα : L ^ (-c) ≤ L ^ (-c') := rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
  have hr' : r ≤ r ^ c' := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hr₀ hr₁ (min_le_right c 1)
  have hm' := hmass Q M hQ hθ s m hm ν hν
  refine (abs_sub_le _ (9 * ν ^ 2 * coef_stepMoment b m ν 0) _).trans
    ((add_le_add (hm'.trans (mul_le_mul_of_nonneg_left hr' hB.le))
      (hl'.trans (mul_le_mul_of_nonneg_left hα hK.le))).trans ?_)
  change B * r ^ c' + K * L ^ (-c') ≤ (B + K) * (L ^ (-c') + r ^ c')
  nlinarith only [show 0 ≤ B * L ^ (-c') by positivity, show 0 ≤ K * r ^ c' by positivity]

end Phi44.Proofs
