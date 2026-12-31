module

public import Phi44.Proofs.S8b.Coef.BetaMassComparison
public import Phi44.Statements.S7.ConsecutiveLevels
import Phi44.Proofs.S8b.Coef.StepNConsecutive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive massless quartic moments

At two fixed consecutive levels, compare the torus tensor totals on the
same coarse torus and let the stop depth tend to infinity. The torus
coefficient comparison identifies both limits as the massless moments
in paper line 2144.
-/

open Filter Finset Real
open scoped Topology

namespace Phi44.Proofs

private theorem coef_tensorTotal_abs_le_norm4 {N : ℕ} [NeZero N] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (F : (Fin 4 → TorusSite N) → ℝ) : |tensorTotal F| ≤ norm4 ρ F := by
  let e : (Fin 3 → TorusSite N) ≃ TorusSite N × TorusSite N × TorusSite N :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun x => ![x.1, x.2.1, x.2.2]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun x => by rcases x with ⟨x₁, x₂, x₃⟩; rfl }
  have h : tensorTotal F = ∑ x, ∑ y, ∑ z, F ![0, x, y, z] := by
    unfold tensorTotal
    calc
      _ = ∑ p : TorusSite N × TorusSite N × TorusSite N, F ![0, p.1, p.2.1, p.2.2] :=
        Fintype.sum_equiv e _ _ fun x => congrArg F (by funext i; fin_cases i <;> rfl)
      _ = _ := by simp only [Fintype.sum_prod_type]
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold norm4
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_))
  have hh : 0 ≤ torusDist 0 x + torusDist 0 y + torusDist 0 z :=
    add_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sqrt_nonneg _)
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr (div_nonneg (mul_nonneg hρ hh) (by norm_num)))

private theorem coef_torus_total_of_beta
    (h : ReferenceTotals.partRef.Stmt) {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b)
    (hN : Even N) (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : (b : ℝ) ^ 2 * t ∈ Set.Ioc (0 : ℝ) 1) (hsize : 1 ≤ ((b : ℝ) ^ 2 * t) * (N : ℝ) ^ 2) :
    tensorTotal (stepN b m N ν t) =
      -(6 / ν ^ 2) * betaCoef b m N ν t * ((1 + ((b : ℝ) ^ 2 * t) * tau b (m + 1))⁻¹) ^ 4 := by
  obtain ⟨_, _, _, _, h⟩ := h
  have HP := (h b hb ho N hN (m + 1) ν hν _ ht hsize).2.2.2.2.2.2.1
  have hν₀ : 0 < ν := by linarith [hν.1]
  have hτ : 0 ≤ tau b (m + 1) := by unfold tau; positivity
  have hd : 0 < 1 + ((b : ℝ) ^ 2 * t) * tau b (m + 1) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.1.le hτ)
  rw [betaCoef, HP]
  field_simp [hd.ne', hν₀.ne']

/-- The scheduled mass and scale ratio tend to zero when the stop depth increases at a fixed level. -/
public theorem coef_tendsto_last_sched (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) :
    let M := fun j : ℕ => m + 1 + j
    let s (j : ℕ) := Stop.last b 1 (M j) (by dsimp [M]; omega) hb ho one_pos
    Tendsto (fun j => (s j).sched m) atTop (𝓝 0) ∧
    Tendsto (fun j => (b : ℝ) ^ m / (b : ℝ) ^ (s j).n) atTop (𝓝 0) := by
  intro M s
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hR : Tendsto (fun j : ℕ => ((b : ℝ)⁻¹) ^ (j + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb₀.le) (inv_lt_one_of_one_lt₀ hb₁)).comp
      (tendsto_add_atTop_nat 1)
  have he (j : ℕ) : (b : ℝ) ^ m / (b : ℝ) ^ (s j).n = ((b : ℝ)⁻¹) ^ (j + 1) := by
    change (b : ℝ) ^ m / (b : ℝ) ^ (m + 1 + j) = _
    rw [show m + 1 + j = m + (j + 1) by omega, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ hb₀.ne'),
      one_div, inv_pow]
  have ht (j : ℕ) : (s j).sched m = (((b : ℝ)⁻¹) ^ (j + 1)) ^ 2 := by
    have H : ((m : ℤ) - (s j).n) = -(↑(j + 1) : ℤ) := by
      change ((m : ℤ) - (m + 1 + j : ℕ)) = _
      push_cast
      ring
    rw [Stop.sched, H, mul_neg, zpow_neg, _root_.zpow_mul, zpow_natCast,
      show (s j).θ' = 1 from rfl, one_mul]
    rw [show (b : ℝ) ^ (2 : ℤ) = (b : ℝ) ^ (2 : ℕ) by exact zpow_natCast _ _,
      ← inv_pow ((b : ℝ) ^ 2) (j + 1), ← inv_pow (b : ℝ) 2, ← pow_mul, ← pow_mul, mul_comm 2]
  simp_rw [ht, he]
  exact ⟨by simpa only [zero_pow (by decide : 2 ≠ 0)] using hR.pow 2, hR⟩

private theorem coef_stepN_total_side {b N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (h : N = N') (m : ℕ) (ν t : ℝ) :
    tensorTotal (stepN b m N ν t) = tensorTotal (stepN b m N' ν t) := by
  subst N'
  rfl

/-- The massless bubble has a geometric consecutive-level bound. The
common coarse side is obtained by lowering the depth of the primed torus
and its stop by one. -/
public theorem coef_beta_moment_increment
    (hpart : ReferenceTotals.partRef.Stmt) (hgt : GaussianReference.Stmt)
    (hlevels : ConsecutiveLevels.Stmt) (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt)
    (hw : GaussianStepTerms.Stmt) (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hd : ReferenceKernels.massDerivative.Stmt)
    (hl : ReferenceChain.onZ4.Stmt) (hk : StepKernels.Stmt) (hkl : StepKernels.onZ4.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 64 ≤ b → Odd b →
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (m : ℕ), 1 ≤ m → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
        |coef_stepMoment b m ν 0 - coef_stepMoment b (m - 1) ν 0| ≤ C * ((b : ℝ) ^ m) ^ (-c) := by
  obtain ⟨ρ₀, hρ₀, hsteps⟩ := coef_stepN_consecutive hgt hlevels hr hc
  filter_upwards [coef_scheduled_beta_mass hw hs hv hg hgt hd hr hl hc hk hkl,
    Ioc_mem_nhdsGT hρ₀] with ρ hmass hρ
  intro b _ hb ho
  have hb' : 3 ≤ b := by omega
  obtain ⟨c, hc₀, C, hC, hsteps⟩ := hsteps ρ hρ b hb ho
  obtain ⟨B, hB, hmass⟩ := hmass b hb' ho
  refine ⟨c, hc₀, C / 54, by positivity, ?_⟩
  intro m hm ν hν
  let Q := 2 * b
  let M (m j : ℕ) := m + 1 + j
  let s (m j : ℕ) := Stop.last b 1 (M m j) (by dsimp [M]; omega) hb' ho one_pos
  let N (m j : ℕ) := levelSide Q b (M m j) (m + 1)
  let t (m j : ℕ) := (s m j).sched m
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
  have hβ (k : ℕ) : Tendsto (fun j => betaCoef b k (N k j) ν (t k j)) atTop
      (𝓝 (9 * ν ^ 2 * coef_stepMoment b k ν 0)) := by
    have h := (coef_tendsto_last_sched b hb' ho k).2.const_mul B
    rw [mul_zero] at h
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.of_forall fun j => ?_) h
    rw [Real.dist_eq]
    exact hmass Q (M k j) hQ le_rfl (s k j) k (by change k < k + 1 + j; omega) ν hν
  have hT (k : ℕ) : Tendsto (fun j => tensorTotal (stepN b k (N k j) ν (t k j))) atTop
      (𝓝 (-(54 : ℝ) * coef_stepMoment b k ν 0)) := by
    have hν₀ : 0 < ν := by linarith [hν.1]
    have ht := (coef_tendsto_last_sched b hb' ho k).1
    have hτ : Tendsto (fun j => ((1 + ((b : ℝ) ^ 2 * t k j) * tau b (k + 1))⁻¹) ^ 4)
        atTop (𝓝 1) := by
      have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hh := hOne.add ((ht.const_mul ((b : ℝ) ^ 2)).mul_const (tau b (k + 1)))
      simp only [mul_zero, zero_mul, add_zero] at hh
      simpa only [inv_one, one_pow] using (hh.inv₀ one_ne_zero).pow 4
    have hh := ((hβ k).const_mul (-(6 / ν ^ 2))).mul hτ
    have he : -(6 / ν ^ 2) * (9 * ν ^ 2 * coef_stepMoment b k ν 0) * 1 =
        -(54 : ℝ) * coef_stepMoment b k ν 0 := by field_simp [hν₀.ne']; ring
    rw [he] at hh
    refine hh.congr' (Filter.Eventually.of_forall fun j => ?_)
    have hk : k + 1 ≤ (s k j).n := by change k + 1 ≤ k + 1 + j; omega
    have ht' : (b : ℝ) ^ 2 * t k j = (s k j).sched (k + 1) := (Stop.sched_succ _ (NeZero.ne b) k).symm
    have hNj : Even (N k j) := by rw [heN]; exact hQ.2.2.1.mul_right _
    symm
    apply coef_torus_total_of_beta hpart hb' ho hNj k hν
    · rw [ht']
      refine ⟨(s k j).sched_pos _, ?_⟩
      change 1 * (b : ℝ) ^ (2 * ((k + 1 : ℕ) - ((k + 1 + j : ℕ) : ℤ))) ≤ 1
      rw [one_mul]
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by omega)
    · rw [ht']
      exact (s k j).one_le_sched_mul_sq hQ hk
  let f (j : ℕ) := tensorTotal (stepN b m (N m j) ν (t m j)) -
    tensorTotal (stepN b (m - 1) (N (m - 1) j) ν (t (m - 1) j))
  have hf : Tendsto f atTop (𝓝 (-(54 : ℝ) * (coef_stepMoment b m ν 0 - coef_stepMoment b (m - 1) ν 0))) := by
    simpa only [f, mul_sub] using (hT m).sub (hT (m - 1))
  have hbound (j : ℕ) : |f j| ≤ C * ((b : ℝ) ^ m) ^ (-c) := by
    change |tensorTotal (stepN b m (N m j) ν (t m j)) -
      tensorTotal (stepN b (m - 1) (N (m - 1) j) ν (t (m - 1) j))| ≤ _
    have hEq : N (m - 1) j = N m j := (heN _ _).trans (heN _ _).symm
    have hEqt : t (m - 1) j = t m j := (heT _ _).trans (heT _ _).symm
    rw [coef_stepN_total_side hEq, hEqt]
    let F := fun xs => stepN b m (N m j) ν (t m j) xs - stepN b (m - 1) (N m j) ν (t m j) xs
    simp only [tensorTotal, ← sum_sub_distrib]
    change |tensorTotal F| ≤ _
    refine (coef_tensorTotal_abs_le_norm4 hρ.1.le F).trans ?_
    have hside : b * N m j = levelSide Q b (M m j) m := coef_levelSide_succ (by dsimp [M]; omega)
    have hN : Even (N m j) := by rw [heN]; exact hQ.2.2.1.mul_right _
    have ht₀ : (t m j) ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ := by
      refine ⟨(s m j).sched_pos m, ?_⟩
      have h := (s m j).sched_succ (NeZero.ne b) m
      have hh : (s m j).sched (m + 1) ≤ 1 := by
        change 1 * (b : ℝ) ^ (2 * ((m + 1 : ℕ) - ((m + 1 + j : ℕ) : ℤ))) ≤ 1
        rw [one_mul]
        exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by omega)
      rw [h, mul_comm] at hh
      simpa only [one_div] using (le_div_iff₀ (show 0 < (b : ℝ) ^ 2 by positivity)).mpr hh
    have hsize : 1 ≤ t m j * ((b * N m j : ℕ) : ℝ) ^ 2 := by
      rw [hside]
      exact (s m j).one_le_sched_mul_sq hQ (by dsimp [M]; omega)
    exact hsteps (N m j) hN m hm (t m j) ht₀ hsize ν hν
  have H := le_of_tendsto hf.abs (Filter.Eventually.of_forall hbound)
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 54)] at H
  have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 54)).mpr (mul_comm (54 : ℝ) _ ▸ H)
  exact hh.trans_eq (by ring)

end Phi44.Proofs
