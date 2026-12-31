module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Statements.Foundations.S7.ReferenceChainZ4
public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.S7.RefZ4Limit.LevelsKernels
import Phi44.Proofs.S7.RefZ4Limit.ProfileLimits
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 7 on `ℤ⁴`: Proposition 7.2 as the limit of the torus (paper lines 730–744, 790)

`consecutiveLevelsOnZ4_of`: Proposition 7.2 on `ℤ⁴` (`ConsecutiveLevels.onZ4.Stmt`) from Proposition 7.2 on the tori, the
periodisations and limits `t → 0+` of `ReferenceZ4.limit.Stmt`, and Proposition 7.1 on `ℤ⁴` (`e.profile`, for the
summability of the profiles and of the norm `e.norm4`).

Proof (paper line 790, "Propositions 7.1 and 7.2 … hold there with the same constants … for `t > 0` the Fourier sums converge
to integrals, and as `t → 0` these converge by dominated convergence …; the quartic profiles converge by (e.profile)"):
at `t ∈ (0, 1]` every kernel on `ℤ⁴` is the limit of the torus entries at the residues of the sites on the tori of sides
`2(n + 1) → ∞` (`LevelsKernels`), the profiles are limits of the torus profiles (`ProfileLimits`), and the bounds of the torus
pass to the limit with the same constants; at `t = 0` the bounds pass by the limits `t → 0+` of `ReferenceZ4.limit.Stmt`, the
profiles by dominated convergence with `e.profile` on `ℤ⁴`. The rate `ϱ'₀` is the minimum of that of the torus and `c/3` for the
rate `c` of `e.profile` on `ℤ⁴`, so that the weights of `e.norm4` are dominated by the decay of the profiles (paper line 787).
-/

open Filter Topology

namespace Phi44.Proofs

/-- **Proposition 7.2 on `ℤ⁴`** (`ConsecutiveLevels.onZ4.Stmt`, paper lines 730–744 and 790), from Proposition 7.2 on the
tori, `ReferenceZ4.limit.Stmt` and Proposition 7.1 on `ℤ⁴`. -/
public theorem consecutiveLevelsOnZ4_of (h1 : Phi44.ReferenceZ4.limit.Stmt) (h2 : Phi44.ConsecutiveLevels.Stmt)
    (h3 : Phi44.GaussianReference.onZ4.Stmt) : Phi44.ConsecutiveLevels.onZ4.Stmt := by
  obtain ⟨c, hc, ϱ₀, hϱ₀, H2⟩ := h2
  obtain ⟨c3, hc3, C3, hC3, H3⟩ := h3
  refine ⟨c, hc, min ϱ₀ (c3 / 3), lt_min hϱ₀ (by positivity), fun ϱ' hϱ' b _ hb hodd => ?_⟩
  obtain ⟨Cb, hCb, Hlev, Hlong⟩ := H2 ϱ' ⟨hϱ'.1, hϱ'.2.trans (min_le_left _ _)⟩ b hb hodd
  have hϱ'3 : ϱ' ≤ c3 / 3 := hϱ'.2.trans (min_le_right _ _)
  refine ⟨Cb, hCb, fun m hm ν hν t ht => ?_⟩
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have L := h1 b hb hodd m ν hν
  have L' := h1 b hb hodd (m - 1) ν hν
  -- `e.profile` on `ℤ⁴` at `i = 0`, at every level
  have hJ : ∀ l : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Site, |condMeanZ4 b 0 l ν t x y| ≤
      C3 * ((b : ℝ) ^ l)⁻¹ * Real.exp (-(c3 / (b : ℝ) ^ l) * siteNorm (x - ((b ^ l : ℕ) : ℤ) • y)) := by
    intro l t ht x y
    have h := (H3 b hb hodd l ν hν t ht).2.2.2.2.2.1 0 (Nat.zero_le l) x y
    simp only [Nat.sub_zero] at h
    refine le_trans ?_ (h.trans (le_of_eq ?_))
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    · congr 2; ring
  have hA : ∀ l : ℕ, 0 ≤ C3 * ((b : ℝ) ^ l)⁻¹ := fun l => by positivity
  have ha : ∀ l : ℕ, 0 < c3 / (b : ℝ) ^ l := fun l => by positivity
  have hJs : ∀ l : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Site, Summable fun w => condMeanZ4 b 0 l ν t w y :=
    fun l t ht y => ((refZ4_exp_summable (ha l) (((b ^ l : ℕ) : ℤ) • y)).mul_left _).of_norm_bounded fun w => by
      rw [Real.norm_eq_abs]; exact hJ l t ht w y
  have hIoc : ∀ t' ∈ Set.Ioc (0 : ℝ) 1, t' ∈ Set.Icc (0 : ℝ) 1 := fun t' h => ⟨h.1.le, h.2⟩
  -- the profiles decay in the spread of their arguments
  have hP : ∀ l : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ys, |quarticProfileZ4 b l ν t ys| ≤
      (C3 * ((b : ℝ) ^ l)⁻¹) ^ 4 * (∑' x : Site, Real.exp (-(c3 / (b : ℝ) ^ l / 2) * siteNorm (x - 0))) *
        Real.exp (-(c3 / 6) * refZ4Spread ys) := by
    intro l t ht ys
    have h := refZ4_profile_abs_le (hA l) (ha l) (hJ l t ht) ys
    have he : c3 / (b : ℝ) ^ l * ((b ^ l : ℕ) : ℝ) / 6 = c3 / 6 := by
      rw [Nat.cast_pow]; field_simp
    rwa [he] at h
  refine ⟨fun x y y' => ?_, fun x => ?_, fun ys => ⟨refZ4_profile_summable (hA m) (ha m) (hJ m t ht) ys,
    refZ4_profile_summable (hA (m - 1)) (ha (m - 1)) (hJ (m - 1) t ht) ys⟩, fun x₁ => ⟨?_, ?_⟩⟩
  · -- e.levels
    have hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        |refInvZ4 b m ν t (x - y) - refInvZ4 b (m - 1) ν t (x - y)| +
            |refGammaZ4 b m ν t x y - refGammaZ4 b (m - 1) ν t x y| +
            |refJZ4 b m ν t x y' - refJZ4 b (m - 1) ν t x y'| ≤
          Cb * ((b : ℝ) ^ m) ^ (-c) *
            (Real.exp (-c * siteNorm (x - y) / b) + Real.exp (-c * siteNorm (x - (b : ℤ) • y') / b)) :=
      fun t ht => refZ4_levels_pos h1 hb hodd hν ht
        (fun N' _ hN' x y y' => Hlev N' hN' m hm ν hν t ht x y y') x y y'
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      refine refZ4_le_at_zero (f := fun t => |refInvZ4 b m ν t (x - y) - refInvZ4 b (m - 1) ν t (x - y)| +
          |refGammaZ4 b m ν t x y - refGammaZ4 b (m - 1) ν t x y| +
          |refJZ4 b m ν t x y' - refJZ4 b (m - 1) ν t x y'|) ?_ hpos
      exact ((((L.2.2 (x - y) 0).2.1.sub (L'.2.2 (x - y) 0).2.1).abs.add
        ((L.2.2 x y).2.2.1.sub (L'.2.2 x y).2.2.1).abs).add ((L.2.2 x y').2.2.2.1.sub (L'.2.2 x y').2.2.2.1).abs)
    · exact hpos t ⟨h0, ht.2⟩
  · -- the long line
    have hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        |refCovKernelZ4 b m ν t x - refCovKernelZ4 b (m - 1) ν t x| ≤ Cb * ((b : ℝ) ^ m) ^ (-c) :=
      fun t ht => refZ4_long_pos h1 hb hodd hν ht (fun N _ hN x y => (Hlong N hN m hm ν hν t ht).1 x y) x
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      exact refZ4_le_at_zero (f := fun t => |refCovKernelZ4 b m ν t x - refCovKernelZ4 b (m - 1) ν t x|)
        (((L.2.2 x 0).1.sub (L'.2.2 x 0).1).abs) hpos
    · exact hpos t ⟨h0, ht.2⟩
  · -- the norm `e.norm4` is summable
    let K : ℝ := (C3 * ((b : ℝ) ^ m)⁻¹) ^ 4 * (∑' x : Site, Real.exp (-(c3 / (b : ℝ) ^ m / 2) * siteNorm (x - 0))) +
      (C3 * ((b : ℝ) ^ (m - 1))⁻¹) ^ 4 *
        (∑' x : Site, Real.exp (-(c3 / (b : ℝ) ^ (m - 1) / 2) * siteNorm (x - 0)))
    refine ((refZ4_spread_summable (κ := c3 / 12) (by positivity) x₁).mul_left K).of_norm_bounded fun zs => ?_
    set D := siteNorm (x₁ - zs.1) + siteNorm (x₁ - zs.2.1) + siteNorm (x₁ - zs.2.2) with hD
    have hsp : refZ4Spread ![x₁, zs.1, zs.2.1, zs.2.2] = D := rfl
    have hD0 : 0 ≤ D := by
      rw [hD]
      have := refZ4_siteNorm_nonneg (x₁ - zs.1)
      have := refZ4_siteNorm_nonneg (x₁ - zs.2.1)
      have := refZ4_siteNorm_nonneg (x₁ - zs.2.2)
      linarith
    have h1' := hP m t ht ![x₁, zs.1, zs.2.1, zs.2.2]
    have h2' := hP (m - 1) t ht ![x₁, zs.1, zs.2.1, zs.2.2]
    rw [hsp] at h1' h2'
    have hdiff := abs_sub (quarticProfileZ4 b m ν t ![x₁, zs.1, zs.2.1, zs.2.2])
      (quarticProfileZ4 b (m - 1) ν t ![x₁, zs.1, zs.2.1, zs.2.2])
    have hw : Real.exp (ϱ' * D / 4) * Real.exp (-(c3 / 6) * D) ≤ Real.exp (-(c3 / 12) * D) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
    calc Real.exp (ϱ' * D / 4) * |quarticProfileZ4 b m ν t ![x₁, zs.1, zs.2.1, zs.2.2] -
          quarticProfileZ4 b (m - 1) ν t ![x₁, zs.1, zs.2.1, zs.2.2]|
        ≤ Real.exp (ϱ' * D / 4) * (K * Real.exp (-(c3 / 6) * D)) := by
          gcongr
          simp only [K, add_mul]
          linarith
      _ = K * (Real.exp (ϱ' * D / 4) * Real.exp (-(c3 / 6) * D)) := by ring
      _ ≤ K * Real.exp (-(c3 / 12) * D) := by
          gcongr
  · -- the bound of `e.norm4`
    refine Real.tsum_le_of_sum_le (fun zs => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) fun U => ?_
    have hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∑ zs ∈ U, refZ4Weight ϱ' x₁ zs *
        |quarticProfileZ4 b m ν t ![x₁, zs.1, zs.2.1, zs.2.2] -
          quarticProfileZ4 b (m - 1) ν t ![x₁, zs.1, zs.2.1, zs.2.2]| ≤ Cb * ((b : ℝ) ^ m) ^ (-c) := by
      intro t ht
      refine refZ4_norm4_transfer ϱ' _
        (fun n ys => quarticProfile b m (2 * (n + 1)) ν t ys - quarticProfile b (m - 1) (2 * (n + 1)) ν t ys)
        (fun ys => quarticProfileZ4 b m ν t ys - quarticProfileZ4 b (m - 1) ν t ys) (fun ys => ?_)
        (fun n => (Hlong _ (refZ4_side_even n) m hm ν hν t ht).2) x₁ U
      exact (refZ4_profile_tendsto h1 hb hodd hν ht (hJs m t (hIoc t ht)) ys).sub
        (refZ4_profile_tendsto h1 hb hodd hν ht (hJs (m - 1) t (hIoc t ht)) ys)
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      refine refZ4_le_at_zero (f := fun t => ∑ zs ∈ U, refZ4Weight ϱ' x₁ zs *
        |quarticProfileZ4 b m ν t ![x₁, zs.1, zs.2.1, zs.2.2] -
          quarticProfileZ4 b (m - 1) ν t ![x₁, zs.1, zs.2.1, zs.2.2]|) ?_ hpos
      refine tendsto_finsetSum _ fun zs _ => tendsto_const_nhds.mul (Tendsto.abs (Tendsto.sub ?_ ?_))
      · exact refZ4_profile_tendsto_zero (hA m) (ha m) (fun x y => (L.2.2 x y).2.2.2.2 0 (Nat.zero_le m))
          (hJ m) _
      · exact refZ4_profile_tendsto_zero (hA (m - 1)) (ha (m - 1))
          (fun x y => (L'.2.2 x y).2.2.2.2 0 (Nat.zero_le _)) (hJ (m - 1)) _
    · exact hpos t ⟨h0, ht.2⟩

end Phi44.Proofs
