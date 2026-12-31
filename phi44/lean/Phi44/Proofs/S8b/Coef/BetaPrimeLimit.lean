module

public import Phi44.Proofs.S8b.Coef.BetaPrimeMassComparison
public import Phi44.Proofs.S8b.Coef.CubicLatticeIncrement
public import Phi44.Proofs.S8b.Coef.Limit
import Phi44.Proofs.S8b.Coef.BetaLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized stiffness coefficient limit

The annulus slope of the weighted cubic moment yields the stiffness
coefficient in paper line 2178. The torus comparison transfers the rate
to every step before the stop.
-/

open Filter Real
open scoped Topology

namespace Phi44.Proofs

/-- Proposition 8.12's bound for the stiffness coefficient divided by
the stiffness. -/
public theorem coef_betaPrime_limit
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hgt : GaussianReference.Stmt) (hpart : ReferenceTotals.partRef.Stmt)
    (htotal : ReferenceTotals.onZ4.Stmt) (hfourier : ReferenceKernels.fourierSeries.Stmt)
    (hd : ReferenceKernels.massDerivative.Stmt) (hlevels : ConsecutiveLevels.Stmt)
    (hr : ReferenceChain.Stmt) (hl : ReferenceChain.onZ4.Stmt) (hc : ReferenceChain.compose.Stmt)
    (hk : StepKernels.Stmt) (hkl : StepKernels.onZ4.Stmt)
    (hgreen : LatticeGreenFunction.Stmt) (hasym : LatticeGreen.asymptotics.Stmt) (hann : CoefficientAnnulus.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 64 ≤ b → Odd b →
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q],
        IsDepthRatio b θ Q → ∀ (s : Stop b θ M) (m : ℕ), m < s.n →
        ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      |betaPrimeCoef b m (levelSide Q b M (m + 1)) ν (s.sched m) / ν -
        3 * log b / (128 * Real.pi ^ 4)| ≤ C * (((b : ℝ) ^ m) ^ (-c) + ((b : ℝ) ^ m / (b : ℝ) ^ s.n) ^ c) := by
  filter_upwards [coef_scheduled_betaPrime_mass hs hv hg hgt hpart htotal hfourier hd hr hl hc hk hkl,
    coef_cubic_moment_increment hs hv hg hgt hpart htotal hfourier hd hlevels hr hl hc hk hkl]
    with ρ hmass hinc
  intro b _ hb ho
  have hb' : 3 ≤ b := by omega
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨c, hc₀, A, hA, hinc⟩ := hinc b hb ho
  filter_upwards [hmass b hb' ho] with θ hmass
  obtain ⟨B, hB, hmass⟩ := hmass
  let c' := min c 1
  let K := 24 * (A / (1 - (b : ℝ) ^ (-c)))
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos (by norm_num) (div_pos hA (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg hb₁ (neg_lt_zero.mpr hc₀))))
  refine ⟨c', lt_min hc₀ one_pos, B + K, add_pos hB hK, ?_⟩
  intro Q M _ hQ s m hm ν hν
  let L := (b : ℝ) ^ m
  let r := L / (b : ℝ) ^ s.n
  have hL : 1 ≤ L := one_le_pow₀ hb₁.le
  have hr₀ : 0 < r := by dsimp [r, L]; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hb₁.le hm.le)
  have hν₀ : 0 < ν := by linarith [hν.1]
  have hν₃ : ν ^ 3 ≤ 8 :=
    (pow_le_pow_left₀ hν₀.le hν.2 3).trans_eq (by norm_num)
  let A₀ := (4 * Real.pi ^ 2 * ν)⁻¹ ^ 3 * (2 * Real.pi ^ 2 / 4) * log b
  have hl := coef_stepMoment_limit_rate hkl hgreen hasym hann b hb' ho 1 le_rfl ν hν hc₀ hA.le
    (fun m hm => hinc m hm ν hν) m
  norm_num only [Nat.reduceAdd, pow_one] at hl
  change |coef_stepMoment b m ν 1 - A₀| ≤ _ at hl
  have he : 3 * ν ^ 3 * A₀ = 3 * log b / (128 * Real.pi ^ 4) := by
    dsimp only [A₀]
    field_simp [Real.pi_ne_zero, hν₀.ne']
    ring
  have hl' : |3 * ν ^ 3 * coef_stepMoment b m ν 1 - 3 * log b / (128 * Real.pi ^ 4)| ≤ K * L ^ (-c) := by
    rw [← he, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul (show 3 * ν ^ 3 ≤ 24 by linarith only [hν₃]) hl (abs_nonneg _) (by norm_num)).trans_eq ?_
    dsimp only [K, L]
    ring
  have hα : L ^ (-c) ≤ L ^ (-c') := rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
  have hr' : r ≤ r ^ c' := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hr₀ hr₁ (min_le_right c 1)
  have hm' := hmass Q M hQ s m hm ν hν
  refine (abs_sub_le _ (3 * ν ^ 3 * coef_stepMoment b m ν 1) _).trans
    ((add_le_add (hm'.trans (mul_le_mul_of_nonneg_left hr' hB.le))
      (hl'.trans (mul_le_mul_of_nonneg_left hα hK.le))).trans ?_)
  change B * r ^ c' + K * L ^ (-c') ≤ (B + K) * (L ^ (-c') + r ^ c')
  nlinarith only [show 0 ≤ B * L ^ (-c') by positivity, show 0 ≤ K * r ^ c' by positivity]

end Phi44.Proofs
