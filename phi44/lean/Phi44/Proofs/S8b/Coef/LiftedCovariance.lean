module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Proofs.S8b.Coef.ShortestLift
import Phi44.Proofs.S8b.Coef.LiftedLongLine
import Phi44.Proofs.S8b.Coef.PeriodizedSandwich
import Phi44.Proofs.S8b.Coef.RowMassMoments
import Phi44.Proofs.S8b.Coef.KernelMass
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the level-zero covariances

Lift both conditional-mean rows, use the scheduled comparison for the long
line, and sum the exponentially localized factors at the coarser scale.
The remaining displacement allowance is linear, as in paper line 2166.
-/

open Matrix Real

namespace Phi44.Proofs

/-- The square root of the scheduled mass is bounded by the current scale ratio. -/
public theorem coef_stop_sqrt_sched {b M : ℕ} [NeZero b] {θ : ℝ} (s : Stop b θ M)
    (hθ : θ ≤ 1) (m : ℕ) :
    √(s.sched m) ≤ (b : ℝ) ^ m / (b : ℝ) ^ s.n := by
  let r := (b : ℝ) ^ m / (b : ℝ) ^ s.n
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have he : s.sched m = s.θ' * r ^ 2 := by
    unfold Stop.sched r
    congr 1
    rw [← zpow_natCast (b : ℝ) m, ← zpow_natCast (b : ℝ) s.n,
      ← zpow_sub₀ hb.ne', ← zpow_natCast _ 2, ← _root_.zpow_mul]
    congr 1
    ring
  change _ ≤ r
  apply (sq_le_sq₀ (sqrt_nonneg _) (by dsimp [r]; positivity)).mp
  rw [sq_sqrt (s.sched_pos m).le, he]
  exact mul_le_of_le_one_left (sq_nonneg r) (s.upper.trans hθ)

/-- A linear displacement can be absorbed in half of an exponential rate. -/
public theorem coef_one_add_mul_exp {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    (1 + u) * exp (-a * u) ≤ (1 + 2 / a) * exp (-(a / 2) * u) := by
  have h : 0 ≤ a / 2 * u := by positivity
  have h₁ : 1 ≤ exp (a / 2 * u) := one_le_exp_iff.mpr h
  have h₂ : u ≤ (2 / a) * exp (a / 2 * u) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by linarith only [add_one_le_exp (a / 2 * u)])
  calc
    _ ≤ (exp (a / 2 * u) + (2 / a) * exp (a / 2 * u)) * exp (-a * u) :=
      mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (exp_nonneg _)
    _ = _ := by
      rw [← one_add_mul, mul_assoc, ← exp_add]
      congr 2
      ring

/-- At the scheduled mass, comparison of the lifted level-zero covariance
to its massless analogue costs one power of the scale ratio after
normalizing both means. -/
public theorem coef_scheduled_levelZeroCov_lifted
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hgt : GaussianReference.Stmt) (hd : ReferenceKernels.massDerivative.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] {θ : ℝ}, IsDepthRatio b θ Q → θ ≤ 1 →
      ∀ (s : Stop b θ M) (m : ℕ), m ≤ s.n → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      let N := levelSide Q b M m
      ∀ x y : Site,
        |levelZeroCov b m N ν (s.sched m) (coef_reduce (b ^ m * N) x) (coef_reduce (b ^ m * N) y) -
          levelZeroCovZ4 b m ν 0 x y| ≤
          C * (((b : ℝ) ^ m)⁻¹ ^ 2) * (1 + siteNorm (x - y) / (b : ℝ) ^ m) *
            ((b : ℝ) ^ m / (b : ℝ) ^ s.n) := by
  obtain ⟨K, hK, hline⟩ := coef_scheduled_longline_lifted hs hv hg b
  obtain ⟨a₁, ha₁, J, hJ, hshort⟩ := coef_short_kernel_mass hd hg b hb ho
  obtain ⟨a₀, ha₀, B, hB, hbase⟩ := hg
  obtain ⟨_, _, Bₜ, hBₜ, htbase⟩ := hgt
  let a := min a₀ a₁
  have ha : 0 < a := lt_min ha₀ ha₁
  obtain ⟨U, hU, hrow⟩ := coef_mesh_exp_sum (a := a / 2) (by positivity)
  let A := (Bₜ * B * J + B * J * B + B * B * K) * (1 + 2 / a)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A * U ^ 2, by positivity, ?_⟩
  intro Q M _ θ hQ hθ s m hm ν hν N x y
  let L := b ^ m
  let ℓ := (b : ℝ) ^ m
  let r := ℓ / (b : ℝ) ^ s.n
  let t := s.sched m
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hN : Even N := hQ.2.2.1.mul_right _
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos b)
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨s.sched_pos m, (mul_le_of_le_one_right s.θ'_pos.le
    (zpow_le_one_of_nonpos₀ hb₁ (by omega))).trans (s.upper.trans hθ)⟩
  have htc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hzc : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let d (x u : Site) := siteNorm (x - (L : ℤ) • u) / ℓ
  let E (x u : Site) := exp (-(a / 2) * d x u)
  let Jₜ := condMeanZ4 b 0 m ν t
  let J₀ := condMeanZ4 b 0 m ν 0
  let Cₜ (u v : Site) := refCov b m N ν t (coef_reduce N u) (coef_reduce N v)
  let C₀ (u v : Site) := refCovKernelZ4 b m ν 0 (v - u)
  have hE (x : Site) : Summable (E x) ∧ ∑' u, E x u ≤ U := by
    simpa only [E, d, L, ℓ, Nat.cast_pow] using hrow L x
  have hdecay (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x u : Site) :
      |condMeanZ4 b 0 m ν τ x u| ≤ B * ℓ⁻¹ * exp (-a * d x u) := by
    have hh := (hbase b hb ho m ν hν τ hτ).2.2.2.2.2.1 0 (Nat.zero_le _) x u
    have h := (le_add_of_nonneg_right (abs_nonneg _)).trans ((le_add_of_nonneg_right (by positivity)).trans hh)
    simp only [Nat.sub_zero] at h
    change |condMeanZ4 b 0 m ν τ x u| ≤ B * ℓ⁻¹ * exp (-a₀ * siteNorm (x - (L : ℤ) • u) / ℓ) at h
    rw [mul_div_assoc] at h
    refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    have h₁ : a ≤ a₀ := min_le_left _ _
    exact mul_le_mul_of_nonneg_right (neg_le_neg h₁) (div_nonneg (sqrt_nonneg _) hℓ.le)
  have hJ₁ (x u : Site) : |Jₜ x u - J₀ x u| ≤ J * ℓ⁻¹ * r * exp (-a * d x u) := by
    have hh := (hshort m ν hν t htc x u).1
    change _ ≤ J * ℓ⁻¹ * √t * exp (-a₁ * siteNorm (x - (L : ℤ) • u) / ℓ) at hh
    rw [mul_div_assoc] at hh
    refine hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (coef_stop_sqrt_sched s hθ m) (by positivity))
      (exp_le_exp.mpr ?_) (exp_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right a₀ a₁))
      (div_nonneg (sqrt_nonneg _) hℓ.le)
  have hJsum (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : Site) :
      Summable (condMeanZ4 b 0 m ν τ x) := by
    refine ((hE x).1.mul_left (B * ℓ⁻¹)).of_norm_bounded fun u => ?_
    rw [Real.norm_eq_abs]
    refine (hdecay τ hτ x u).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    have hn : 0 ≤ d x u := div_nonneg (sqrt_nonneg _) hℓ.le
    nlinarith only [mul_nonneg ha.le hn]
  have hC₀ (u v : Site) : |C₀ u v| ≤ B := by
    have hh := (hbase b hb ho m ν hν 0 hzc).2.2.2.2.2.2.2.1 (v - u)
    exact hh.trans (div_le_self hB.le (one_le_pow₀ (le_add_of_nonneg_right (sqrt_nonneg _))))
  have hCₜ (u v : Site) : |Cₜ u v| ≤ Bₜ := by
    have hh := ((htbase b hb ho).1 N hN m ν hν t ht).2.2.2.2.2.2.2.1
      (s.one_le_sched_mul_sq hQ (hm.trans s.n_le)) (coef_reduce N u) (coef_reduce N v)
    exact hh.trans (div_le_self hBₜ.le (one_le_pow₀ (le_add_of_nonneg_right (sqrt_nonneg _))))
  have hC₁ (u v : Site) : |Cₜ u v - C₀ u v| ≤
      K * (1 + siteNorm (v - u)) * r := hline Q M hQ hθ s m hm ν hν u v
  have htrow (z : Site) (u : TorusSite N) :
      HasSum (fun v : Site => Jₜ z (torusLift u + (N : ℤ) • v))
        (condMean b 0 m N ν t (coef_reduce (L * N) z) u) := by
    simpa only [Nat.sub_zero, L] using
      coef_condMean_row_periodize_lift hv hb ho hN 0 m (Nat.zero_le _) hν ht z u
  let F (uv : Site × Site) := Jₜ x uv.1 * Cₜ uv.1 uv.2 * Jₜ y uv.2
  let G (uv : Site × Site) := J₀ x uv.1 * C₀ uv.1 uv.2 * J₀ y uv.2
  have hF := coef_periodized_sandwich (Jₜ x) (Jₜ y) _ _ (refCov b m N ν t)
    (hJsum t htc x) (hJsum t htc y) (htrow x) (htrow y)
  have hsumF : HasSum F (levelZeroCov b m N ν t (coef_reduce (L * N) x) (coef_reduce (L * N) y)) := by
    rw [levelZeroCov, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact hF
  have hsG : Summable G := by
    have h := (hJsum 0 hzc x).abs.mul_of_nonneg (hJsum 0 hzc y).abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    refine (h.mul_left B).of_norm_bounded fun uv => ?_
    rw [Real.norm_eq_abs]
    dsimp only [G]
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC₀ _ _) (abs_nonneg _))
      (abs_nonneg _)).trans_eq (by ring)
  let dxy := siteNorm (x - y) / ℓ
  have hdxy : 0 ≤ dxy := div_nonneg (sqrt_nonneg _) hℓ.le
  have hmid (u v : Site) : siteNorm (v - u) ≤ d x u + d y v + dxy := by
    have hh := refZ4_siteNorm_sub_le ((L : ℤ) • v) y ((L : ℤ) • u)
    have ht' := refZ4_siteNorm_sub_le y x ((L : ℤ) • u)
    rw [← smul_sub, refZ4_siteNorm_smul, refZ4_siteNorm_sub_comm _ y] at hh
    rw [refZ4_siteNorm_sub_comm y x] at ht'
    dsimp only [d, dxy]
    rw [← add_div, ← add_div]
    apply (le_div_iff₀ hℓ).mpr
    have hL : (L : ℝ) = ℓ := by simp [L, ℓ]
    rw [hL] at hh
    linarith only [hh, ht']
  have hterm (uv : Site × Site) : |F uv - G uv| ≤
      A * ℓ⁻¹ ^ 2 * (1 + dxy) * r * (E x uv.1 * E y uv.2) := by
    obtain ⟨u, v⟩ := uv
    dsimp only [F, G]
    have hde : Jₜ x u * Cₜ u v * Jₜ y v - J₀ x u * C₀ u v * J₀ y v =
        (Jₜ x u - J₀ x u) * Cₜ u v * Jₜ y v +
        J₀ x u * (Cₜ u v - C₀ u v) * Jₜ y v +
        J₀ x u * C₀ u v * (Jₜ y v - J₀ y v) := by ring
    rw [hde]
    refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
    simp only [abs_mul]
    have hCd : 0 ≤ K * (1 + siteNorm (v - u)) * r := (abs_nonneg _).trans (hC₁ u v)
    refine (add_le_add (add_le_add
      (mul_le_mul (mul_le_mul (hJ₁ x u) (hCₜ u v) (abs_nonneg _) (by positivity))
        (hdecay t htc y v) (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul (hdecay 0 hzc x u) (hC₁ u v) (abs_nonneg _) (by positivity))
        (hdecay t htc y v) (abs_nonneg _) (by positivity)))
      (mul_le_mul (mul_le_mul (hdecay 0 hzc x u) (hC₀ u v) (abs_nonneg _) (by positivity))
        (hJ₁ y v) (abs_nonneg _) (by positivity))).trans ?_
    have hw : 1 + siteNorm (v - u) ≤ (1 + dxy) * (1 + (d x u + d y v)) := by
      have hx : 0 ≤ d x u := div_nonneg (sqrt_nonneg _) hℓ.le
      have hy : 0 ≤ d y v := div_nonneg (sqrt_nonneg _) hℓ.le
      nlinarith only [hmid u v, mul_nonneg hdxy (add_nonneg hx hy)]
    have he := coef_one_add_mul_exp ha (show 0 ≤ d x u + d y v from
      add_nonneg (div_nonneg (sqrt_nonneg _) hℓ.le) (div_nonneg (sqrt_nonneg _) hℓ.le))
    let L₀ := (1 + dxy) * (1 + (d x u + d y v))
    have hL₀ : 1 ≤ L₀ := by
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hdxy])
        (le_add_of_nonneg_right (add_nonneg (div_nonneg (sqrt_nonneg _) hℓ.le)
          (div_nonneg (sqrt_nonneg _) hℓ.le)))
    have hK₁ : Bₜ * B * J + B * J * B + (B * B * K) * (1 + siteNorm (v - u)) ≤
        (Bₜ * B * J + B * J * B + B * B * K) * L₀ := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (by positivity) hL₀)
        (mul_le_mul_of_nonneg_left hw (by positivity))
    calc
      _ = (Bₜ * B * J + B * J * B + (B * B * K) * (1 + siteNorm (v - u))) *
          (ℓ⁻¹ ^ 2 * r * exp (-a * (d x u + d y v))) := by
        rw [show -a * (d x u + d y v) = -a * d x u + -a * d y v by ring, exp_add]
        ring
      _ ≤ ((Bₜ * B * J + B * J * B + B * B * K) * L₀) *
          (ℓ⁻¹ ^ 2 * r * exp (-a * (d x u + d y v))) :=
        mul_le_mul_of_nonneg_right hK₁ (by positivity)
      _ = (Bₜ * B * J + B * J * B + B * B * K) * ℓ⁻¹ ^ 2 * (1 + dxy) * r *
          ((1 + (d x u + d y v)) * exp (-a * (d x u + d y v))) := by dsimp [L₀]; ring
      _ ≤ (Bₜ * B * J + B * J * B + B * B * K) * ℓ⁻¹ ^ 2 * (1 + dxy) * r *
          ((1 + 2 / a) * exp (-(a / 2) * (d x u + d y v))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by
        dsimp only [A, E]
        rw [show -(a / 2) * (d x u + d y v) = -(a / 2) * d x u + -(a / 2) * d y v by ring, exp_add]
        ring
  change |levelZeroCov b m N ν t (coef_reduce (L * N) x) (coef_reduce (L * N) y) - ∑' uv, G uv| ≤ _
  rw [← hsumF.tsum_eq, ← hsumF.summable.tsum_sub hsG]
  let P := A * ℓ⁻¹ ^ 2 * (1 + dxy) * r
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hEprod := (hE x).1.mul_of_nonneg (hE y).1 (fun _ => exp_nonneg _) (fun _ => exp_nonneg _)
  have hbound := (hsumF.summable.sub hsG).abs.tsum_le_tsum hterm (hEprod.mul_left P)
  have hnorm := norm_tsum_le_tsum_norm (f := fun uv => F uv - G uv) (hsumF.summable.sub hsG).norm
  rw [Real.norm_eq_abs] at hnorm
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  have hEq : ∑' uv : Site × Site, E x uv.1 * E y uv.2 = (∑' u, E x u) * ∑' v, E y v :=
    (((hE x).1.hasSum.mul (hE y).1.hasSum hEprod).tsum_eq)
  refine hbound.trans ?_
  rw [tsum_mul_left, hEq]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (hE x).2 (hE y).2 (tsum_nonneg fun _ => exp_nonneg _) hU.le) hP).trans_eq (by
      dsimp only [P, dxy, r]
      ring)

end Phi44.Proofs
