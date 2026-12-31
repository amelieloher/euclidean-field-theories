module

public import Phi44.Proofs.S8b.Coef.CubicCoarseMoments
public import Phi44.Proofs.S8b.Coef.ScheduledCubicProjection
import Phi44.Proofs.S8b.Coef.BetaLatticeIncrement
import Phi44.Proofs.S8b.Coef.MassProjectionComparison
import Phi44.Proofs.S8b.Coef.MasslessAliases
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive massless cubic moments

The coarse contractions are compared on the same torus, with stops whose
depth tends to infinity. The reference correction has an explicit
massless limit. Its consecutive-level change preserves a power of the
block scale (paper lines 2140–2144).
-/

open Filter Real
open scoped Topology

namespace Phi44.Proofs

private theorem coef_massless_refMoment_bounds
    (htotal : ReferenceTotals.onZ4.Stmt) (hf : ReferenceKernels.fourierSeries.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) :
    let M k := secondMomentZ4 (refInvDerivTZ4 b k ν 0)
    (∀ k, |M k| ≤ 17) ∧ ∀ m : ℕ,
      |M (m + 1) - M m| ≤ 9 * ((b : ℝ) ^ m)⁻¹ ^ 2 := by
  intro M
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hν₀ : 0 ≤ ν := by linarith [hν.1]
  have hℓ (m : ℕ) : 0 ≤ ((b : ℝ) ^ m)⁻¹ ^ 2 := sq_nonneg _
  have he (m : ℕ) : M m = 4 * ν * tau b m - (1 - ((b : ℝ) ^ m)⁻¹ ^ 2) / 6 :=
    coef_massless_massProjection_explicit htotal hf b hb ho m ν hν
  refine ⟨?_, ?_⟩
  · intro m
    obtain ⟨hτ₀, hτ₁⟩ := tau_mem_Icc hb m
    have hh : ((b : ℝ) ^ m)⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))
    rw [he, abs_le]
    constructor <;> nlinarith only [hℓ m, hh, mul_nonneg hν₀ hτ₀,
      mul_le_mul hν.2 hτ₁ hτ₀ (by norm_num : (0 : ℝ) ≤ 2)]
  · intro m
    let l := (b : ℝ) ^ m
    let L := (b : ℝ) ^ (m + 1)
    have hτ : tau b (m + 1) - tau b m = l⁻¹ ^ 2 := by
      unfold tau
      rw [Finset.sum_range_succ, add_sub_cancel_left, inv_pow, inv_pow,
        ← pow_mul, ← pow_mul, mul_comm 2]
    have hL : L⁻¹ ^ 2 ≤ l⁻¹ ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) ?_) _
      change l ≤ l * b
      exact le_mul_of_one_le_right (by positivity) hb₁
    have hL₀ : 0 ≤ L⁻¹ ^ 2 := sq_nonneg _
    have hl₀ : 0 ≤ l⁻¹ ^ 2 := sq_nonneg _
    rw [he, he]
    change |4 * ν * tau b (m + 1) - (1 - L⁻¹ ^ 2) / 6 -
      (4 * ν * tau b m - (1 - l⁻¹ ^ 2) / 6)| ≤ 9 * l⁻¹ ^ 2
    rw [show 4 * ν * tau b (m + 1) - (1 - L⁻¹ ^ 2) / 6 -
      (4 * ν * tau b m - (1 - l⁻¹ ^ 2) / 6) =
      4 * ν * (tau b (m + 1) - tau b m) + (L⁻¹ ^ 2 - l⁻¹ ^ 2) / 6 by ring, hτ, abs_le]
    constructor <;> nlinarith only [mul_nonneg hν₀ hl₀, hL, hL₀,
      mul_le_mul_of_nonneg_right hν.2 hl₀]

private theorem coef_cubic_projection_side {b N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (h : N = N') (m : ℕ) (ν t : ℝ) :
    shapeDefect b (m + 1) N ν ((b : ℝ) ^ 2 * t) (stepS b m N ν t) =
      shapeDefect b (m + 1) N' ν ((b : ℝ) ^ 2 * t) (stepS b m N' ν t) := by
  subst N'
  rfl

private theorem coef_ratio_side {b N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (h : N = N') (m : ℕ) (ν t : ℝ) :
    secondMoment (refInvDerivT b m N ν t) / matrixTotal (refInvDerivT b m N ν t) =
      secondMoment (refInvDerivT b m N' ν t) / matrixTotal (refInvDerivT b m N' ν t) := by
  subst N'
  rfl

private theorem coef_shape_diff_scalar (s s' m m' a a' E K : ℝ)
    (hs : |s - s'| ≤ E) (hm : |m - m'| ≤ E) (hm' : |m'| ≤ K) :
    |(s - m * a) - (s' - m' * a')| ≤ E * (1 + |a|) + K * |a - a'| := by
  rw [show (s - m * a) - (s' - m' * a') =
    (s - s') - (m - m') * a - m' * (a - a') by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  exact (add_le_add (add_le_add hs (mul_le_mul_of_nonneg_right hm (abs_nonneg _)))
    (mul_le_mul_of_nonneg_right hm' (abs_nonneg _))).trans_eq (by ring)

private theorem coef_closed_cubic_increment (f g a d : ℕ → ℝ) {F G A D E K : ℝ}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (ha : Tendsto a atTop (𝓝 A)) (hd : Tendsto d atTop (𝓝 D))
    (h : ∀ j, |f j - g j| ≤ E * (1 + |a j|) + K * |a j - d j|) :
    |F - G| ≤ E * (1 + |A|) + K * |A - D| := by
  refine le_of_tendsto_of_tendsto (hf.sub hg).abs ?_ (Filter.Eventually.of_forall h)
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact ((hOne.add ha.abs).const_mul E).add ((ha.sub hd).abs.const_mul K)

/-- The weighted massless cubic moment has a consecutive-level bound.
The stiffness correction is the limit of the torus mass-projection
correction at the two fixed levels. -/
public theorem coef_cubic_moment_increment
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hgt : GaussianReference.Stmt) (hpart : ReferenceTotals.partRef.Stmt)
    (htotal : ReferenceTotals.onZ4.Stmt) (hfourier : ReferenceKernels.fourierSeries.Stmt)
    (hd : ReferenceKernels.massDerivative.Stmt) (hlevels : ConsecutiveLevels.Stmt)
    (hr : ReferenceChain.Stmt) (hl : ReferenceChain.onZ4.Stmt) (hc : ReferenceChain.compose.Stmt)
    (hk : StepKernels.Stmt) (hkl : StepKernels.onZ4.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 64 ≤ b → Odd b →
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (m : ℕ), 1 ≤ m → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
        |coef_stepMoment b m ν 1 - coef_stepMoment b (m - 1) ν 1| ≤ C * ((b : ℝ) ^ m) ^ (-c) := by
  filter_upwards [coef_scheduled_cubic_projection hs hv hg hgt hpart htotal hfourier hd hr hl hc hk hkl,
    coef_stepS_consecutive_moments hgt hlevels hr hc hk] with ρ hproj hcoarse
  intro b _ hb ho
  have hb' : 3 ≤ b := by omega
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  obtain ⟨c, hc₀, K, hK, hcoarse⟩ := hcoarse b hb ho
  obtain ⟨A, hA, hproj⟩ := hproj b hb' ho
  obtain ⟨B, hB, hmass⟩ := coef_torus_massProjection_approx hs hv hg hgt htotal hfourier hd b hb' ho
  obtain ⟨_, _, _, _, htot⟩ := hpart
  refine ⟨min c 2, lt_min hc₀ (by norm_num), 27 * K, by positivity, ?_⟩
  intro m hm ν hν
  let Q := 2 * b
  let M (k j : ℕ) := k + 1 + j
  let s (k j : ℕ) := Stop.last b 1 (M k j) (by dsimp [M]; omega) hb' ho one_pos
  let N (k j : ℕ) := levelSide Q b (M k j) (k + 1)
  let t (k j : ℕ) := (s k j).sched k
  let t' (k j : ℕ) := (b : ℝ) ^ 2 * t k j
  let P (k j : ℕ) := shapeDefect b (k + 1) (N k j) ν (t' k j)
    (stepS b k (N k j) ν (t k j))
  let G (k : ℕ) := coef_stepMoment b k ν 1
  let Z (k j : ℕ) := secondMoment (refInvDerivT b (k + 1) (N k j) ν (t' k j)) /
    matrixTotal (refInvDerivT b (k + 1) (N k j) ν (t' k j))
  let Z₀ (k : ℕ) := secondMomentZ4 (refInvDerivTZ4 b (k + 1) ν 0)
  have hQ : IsDepthRatio b 1 Q := by
    refine ⟨one_pos, by dsimp [Q]; positivity, ⟨b, by dsimp [Q]; omega⟩, ?_⟩
    simp only [Q, div_one, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [sq_nonneg (b : ℝ)]
  have heN (k j : ℕ) : N k j = Q * b ^ j := by simp [N, M, levelSide]
  have heT (k j : ℕ) : t k j = (b : ℝ) ^ (-(2 * (↑(j + 1) : ℤ))) := by
    have h : (k : ℤ) - (s k j).n = -(↑(j + 1) : ℤ) := by
      change (k : ℤ) - (k + 1 + j : ℕ) = _
      push_cast
      ring
    simp only [t, Stop.sched, h, mul_neg]
    change 1 * _ = _
    rw [one_mul]
  have htNext (k j : ℕ) : t' k j = (s k j).sched (k + 1) := (Stop.sched_succ _ (NeZero.ne b) k).symm
  have hN (k j : ℕ) : Even (N k j) := by rw [heN]; exact hQ.2.2.1.mul_right _
  have ht' (k j : ℕ) : t' k j ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [htNext]
    refine ⟨(s k j).sched_pos _, ?_⟩
    change 1 * (b : ℝ) ^ (2 * ((k + 1 : ℕ) - ((k + 1 + j : ℕ) : ℤ))) ≤ 1
    rw [one_mul]
    exact zpow_le_one_of_nonpos₀ hb₁ (by omega)
  have hsize (k j : ℕ) : 1 ≤ t' k j * (N k j : ℝ) ^ 2 := by
    rw [htNext]
    exact (s k j).one_le_sched_mul_sq hQ (by dsimp [M]; omega)
  have hP (k : ℕ) : Tendsto (P k) atTop (𝓝 (G k)) := by
    have hh := (coef_tendsto_last_sched b hb' ho k).2.const_mul A
    rw [mul_zero] at hh
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.of_forall fun j => ?_) hh
    have H := hproj Q (M k j) hQ le_rfl (s k j) k (by change k < k + 1 + j; omega) ν hν
    dsimp only at H
    rw [← htNext] at H
    simpa only [Real.dist_eq, P, G] using H
  have hZ (k : ℕ) : Tendsto (Z k) atTop (𝓝 (Z₀ k)) := by
    have ht₀ := (coef_tendsto_last_sched b hb' ho k).1.const_mul ((b : ℝ) ^ 2)
    rw [mul_zero] at ht₀
    change Tendsto (t' k) atTop (𝓝 0) at ht₀
    have hSqrt : Tendsto (fun j => √(t' k j)) atTop (𝓝 0) := by
      simpa only [sqrt_zero, Function.comp_def] using (continuous_sqrt.tendsto 0).comp ht₀
    have hInv (j : ℕ) : (N k j : ℝ)⁻¹ ≤ √(t' k j) := by
      apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
      rw [sq_sqrt (ht' k j).1.le, inv_pow, ← one_div]
      exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos (N k j))) 2)).mpr (hsize k j)
    have hMom : Tendsto (fun j => secondMoment (refInvDerivT b (k + 1) (N k j) ν (t' k j)))
        atTop (𝓝 (Z₀ k)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hh := hSqrt.const_mul (2 * B)
      rw [mul_zero] at hh
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
        (Filter.Eventually.of_forall fun j => ?_) hh
      rw [Real.dist_eq]
      refine (hmass (k + 1) (N k j) (hN k j) ν hν (t' k j) (ht' k j)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left (hInv j) hB.le]
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hD₀ := hOne.add (ht₀.mul_const (tau b (k + 1)))
    simp only [zero_mul, add_zero] at hD₀
    have hD : Tendsto (fun j => matrixTotal (refInvDerivT b (k + 1) (N k j) ν (t' k j))) atTop (𝓝 1) := by
      have hh := (hD₀.inv₀ one_ne_zero).pow 2
      simp only [inv_one, one_pow] at hh
      refine hh.congr' (Filter.Eventually.of_forall fun j => ?_)
      exact (htot b hb' ho (N k j) (hN k j) (k + 1) ν hν _ (ht' k j) (hsize k j)).2.2.2.2.1.symm
    simpa only [Z, div_one, Pi.div_def] using hMom.div hD one_ne_zero
  have hclose (j : ℕ) : |P m j - P (m - 1) j| ≤
      (K * ((b : ℝ) ^ m) ^ (-c)) * (1 + |Z m j|) + K * |Z m j - Z (m - 1) j| := by
    have hEq : N (m - 1) j = N m j := (heN _ _).trans (heN _ _).symm
    have hEqT : t (m - 1) j = t m j := (heT _ _).trans (heT _ _).symm
    have hEqT' : t' (m - 1) j = t' m j := congrArg ((b : ℝ) ^ 2 * ·) hEqT
    have hP' : P (m - 1) j = shapeDefect b m (N m j) ν (t' m j)
        (stepS b (m - 1) (N m j) ν (t m j)) := by
      dsimp only [P, t']
      rw [coef_cubic_projection_side hEq, hEqT, Nat.sub_add_cancel hm]
    have hZ' : Z (m - 1) j = secondMoment (refInvDerivT b m (N m j) ν (t' m j)) /
        matrixTotal (refInvDerivT b m (N m j) ν (t' m j)) := by
      dsimp only [Z]
      rw [coef_ratio_side hEq, hEqT', Nat.sub_add_cancel hm]
    have ht₀ : t m j ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ := by
      refine ⟨(s m j).sched_pos _, ?_⟩
      have H := (ht' m j).2
      change (b : ℝ) ^ 2 * t m j ≤ 1 at H
      rw [mul_comm] at H
      simpa only [one_div] using (le_div_iff₀ (show 0 < (b : ℝ) ^ 2 by positivity)).mpr H
    have hsize₀ : 1 ≤ t m j * ((b * N m j : ℕ) : ℝ) ^ 2 := by
      have H := hsize m j
      dsimp only [t'] at H
      push_cast
      nlinarith only [H]
    obtain ⟨h₀, _, h₁, h₂⟩ := hcoarse (N m j) (hN m j) m hm (t m j) ht₀ hsize₀ ν hν
    rw [hP', hZ']
    unfold P Z shapeDefect
    simp only [mul_div_assoc]
    exact coef_shape_diff_scalar _ _ _ _ _ _ _ _ h₂ h₁ h₀
  have h := coef_closed_cubic_increment (P m) (P (m - 1)) (Z m) (Z (m - 1))
    (hP m) (hP (m - 1)) (hZ m) (hZ (m - 1)) hclose
  have ⟨hB₀, hB₁⟩ := coef_massless_refMoment_bounds htotal hfourier b hb' ho ν hν
  have hZ₀ : |Z₀ m| ≤ 17 := hB₀ (m + 1)
  have hZ₁ : |Z₀ m - Z₀ (m - 1)| ≤ 9 * ((b : ℝ) ^ m)⁻¹ ^ 2 := by
    dsimp only [Z₀]
    rw [Nat.sub_add_cancel hm]
    exact hB₁ m
  let L := (b : ℝ) ^ m
  have hL₁ : 1 ≤ L := one_le_pow₀ hb₁
  have hc' : L ^ (-c) ≤ L ^ (-(min c 2)) :=
    rpow_le_rpow_of_exponent_le hL₁ (neg_le_neg (min_le_left _ _))
  have h2' : L⁻¹ ^ 2 ≤ L ^ (-(min c 2)) := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg (zero_le_one.trans hL₁)]
    exact rpow_le_rpow_of_exponent_le hL₁ (neg_le_neg (min_le_right _ _))
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) hZ₀) (by positivity)) (mul_le_mul_of_nonneg_left hZ₁ hK.le)).trans ?_)
  change (K * L ^ (-c)) * (1 + 17) + K * (9 * L⁻¹ ^ 2) ≤ 27 * K * L ^ (-(min c 2))
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' hK.le) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2' (by norm_num)) hK.le)).trans_eq (by ring)

end Phi44.Proofs
