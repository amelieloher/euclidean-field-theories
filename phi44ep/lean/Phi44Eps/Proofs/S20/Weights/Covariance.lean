module

public import Phi44Eps.Proofs.S20.Weights.Setting
public import Phi44Eps.Proofs.S20.Weights.Transfer
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Periodic

/-!
# The weight and the covariance given the observation; Lemma 20.6(ii)

Paper `paper/phi44eps.tex`, e.lower.move (line 8792), e.lower.Thetasum (line 8805), and e.lower.transfer (line 8876). The entries of `Θ_t` lie between `0` and `d_t G_t` by Lemma 5.5(ii), the weighted row sums of `d_t G_t` are bounded by e.vol.row, and those of `Θ_t` by
e.vol.source1 and `g_{r_t} ≤ C ε`. With the inequality `transfer_le` this gives Lemma 20.6(ii).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

/-- **The weight varies slowly** (e.lower.move, line 8792). -/
theorem weightMove : Phi44Eps.WeightMove.Stmt := fun N _ ε r hr k x y =>
  (torusAmplitudeShift N ε r k x y hr).trans_eq (mul_comm _ _)

namespace MovingWeights

open LowerKernel

variable {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ}

theorem one_le_rho (hr : 0 < B.r₀) (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : 1 ≤ B.ρ t k x :=
  le_add_of_nonneg_right (amplitudeFrom_nonneg (B.len_pos hr t) fun _ => norm_nonneg _)

/-- `ρ_t` varies slowly at every length `r ≤ r_t`. -/
theorem slowlyVarying_rho (hr : 0 < B.r₀) {r t : ℝ} (hr0 : 0 < r) (h : r ≤ B.len t) (k : B.Fld) : SlowlyVarying r (B.ρ t k) :=
  ⟨fun x => one_pos.trans_le (one_le_rho hr t k x), fun x y => (weightMove B.N B.ε (B.len t) (B.len_pos hr t) k x y).trans
    (mul_le_mul_of_nonneg_left (wt_anti hr0 h (x - y)) (zero_le_one.trans (one_le_rho hr t k y)))⟩

theorem theta_symm (t : ℝ) (k : B.Fld) (x y : TorusSite B.N) : B.theta t k x y = B.theta t k y x := by
  simp only [LowerBlock.theta, fieldCov]
  rw [covariance_comm, covariance_comm (fun φ : B.Fld => φ x)]

theorem fieldCov_zero (hB : Facts S G c C B R) (t : ℝ) (x y : TorusSite B.N) :
    fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y = twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) (y - x) := by
  rw [SourceTangent.fieldCov_zero_eq_pairMoment hB.param, ← ObsLaws.cutLawTop_ofReal (B.len_pos hB.r_pos t), FiniteSet.torus_pairMoment_eq]

theorem twoPoint_nonneg (hB : Facts S G c C B R) (t : ℝ) (x : TorusSite B.N) : 0 ≤ twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x :=
  SourceTangent.twoPoint_nonneg hB.ε_pos.le hB.ε_le hB.param (B.len_pos hB.r_pos t) x

theorem theta_mem (hB : Facts S G c C B R) (t : ℝ) (k : B.Fld) (x y : TorusSite B.N) :
    0 ≤ B.theta t k x y ∧ B.theta t k x y ≤ B.d t * fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y := by
  obtain ⟨h1, h2⟩ := SourceTangent.fieldCov_bounds hB.ε_pos.le hB.ε_le hB.param (B.len_pos hB.r_pos t) k x y
  have hd := (hB.d_pos t).le
  exact ⟨mul_nonneg hd (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left (sub_le_self _ h1) hd⟩

/-- The weighted row sums of `d_t G_t`. -/
theorem row_le (hc : 0 < c) (hB : Facts S G c C B R) {t : ℝ} (ht : t ∈ Set.Icc (-1) B.last) (x : TorusSite B.N) :
    ∑ y, wt (B.len t) (x - y) ^ 60 * (B.d t * fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y) ≤ (Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c)) * (C * C) := by
  have hl := B.len_pos hB.r_pos t
  have hd := hB.d_pos t
  have hK : 0 < (Nat.factorial 60 : ℝ) * (c⁻¹ ^ 60 * Real.exp c) := by positivity
  have hC : 0 ≤ C := (mul_nonneg hd.le (Real.rpow_nonneg hl.le _)).trans (hB.mass_le t)
  set K : ℝ := Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c)
  set T := twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) with hT
  have h1 : ∑ y, wt (B.len t) (x - y) ^ 60 * (B.d t * fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y) = ∑ z, wt (B.len t) z ^ 60 * (B.d t * T z) := by
    refine Eq.trans (sum_congr rfl fun y _ => ?_) ((Equiv.subRight x).sum_comp fun z => wt (B.len t) z ^ 60 * (B.d t * T z))
    rw [fieldCov_zero hB, wt_sub_comm]
    rfl
  rw [h1]
  calc _ ≤ ∑ z, K * B.d t * (Real.exp (c * torusNorm z / B.len t) * T z) := sum_le_sum fun z _ => by
        have h2 := one_add_pow_le_exp 60 hc (div_nonneg (torusNorm_nonneg z) hl.le)
        rw [← mul_div_assoc] at h2
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hd.le (twoPoint_nonneg hB t z))
        exact h3.trans_eq (by ring)
    _ = K * B.d t * ∑ z, Real.exp (c * torusNorm z / B.len t) * T z := (mul_sum _ _ _).symm
    _ ≤ K * B.d t * (C * B.len t ^ alphaExp B.ε) := mul_le_mul_of_nonneg_left (hB.row t ht) (by positivity)
    _ = K * (C * (B.d t * B.len t ^ alphaExp B.ε)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB.mass_le t) hC) hK.le

/-- The weighted row sums of `Θ_t`. -/
theorem theta_row_le (hB : Facts S G c C B R) {t : ℝ} (ht : t ∈ Set.Icc (-1) B.last) (k : B.Fld) (x : TorusSite B.N) :
    ∑ y, wt (B.len t) (x - y) ^ 60 * B.theta t k x y ≤ G.Ck 60 * C * C * B.ε * B.ρ t k x ^ 8 := by
  have hl := B.len_pos hB.r_pos t
  have hd := hB.d_pos t
  have hC : 0 ≤ C := (mul_nonneg hd.le (Real.rpow_nonneg hl.le _)).trans (hB.mass_le t)
  have h1 := hB.good.source_first _ (hB.mem ht) k x 60
  have hρ := (zero_lt_one.trans_le (one_le_rho hB.r_pos t k x)).le
  calc _ ≤ B.d t * ∑ y, (1 + torusNorm (x - y) / B.len t) ^ 60 *
        |fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y - fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) k) x y| := by
        rw [mul_sum]
        refine sum_le_sum fun y _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hd.le) (pow_pos (wt_pos hl _) 60).le
    _ ≤ B.d t * (G.Ck 60 * runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t) * B.len t ^ alphaExp B.ε * B.ρ t k x ^ 8) := mul_le_mul_of_nonneg_left h1 hd.le
    _ = G.Ck 60 * (runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t) * (B.d t * B.len t ^ alphaExp B.ε)) * B.ρ t k x ^ 8 := by ring
    _ ≤ G.Ck 60 * (C * B.ε * C) * B.ρ t k x ^ 8 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (G.Ck_pos 60).le) (pow_nonneg hρ 8)
        exact mul_le_mul (hB.coupling_le t ht) (hB.mass_le t) (mul_nonneg hd.le (Real.rpow_nonneg hl.le _)) (mul_nonneg hC hB.ε_pos.le)
    _ = _ := by ring

/-- The inequality (e.lower.transfer) for a kernel with weighted sum at most one. -/
theorem transfer_theta_le (hC : 0 < C) (hB : Facts S G c C B R) {s' s : ℝ} (hs' : s' ≤ s) (hs : s ∈ Set.Icc (-1) B.last) {m : ℕ} (hm : m ≤ 40) {q : B.Fld} (hq : ∀ z, 0 ≤ q z)
    (hq1 : ∑ z, q z * wt (B.len s) z ^ 60 ≤ 1) (a k k' : B.Fld) :
    ∑ y, (∑ x, a x * (Matrix.circulant q * B.theta s k) x y) ^ 2 * B.ρ s' k' y ^ m ≤
      (G.Ck 60 * C * C * B.ε) ^ 2 * ∑ x, a x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ m := by
  have hl := B.len_pos hB.r_pos s
  refine transfer_le hl (slowlyVarying_rho hB.r_pos hl le_rfl k) (slowlyVarying_rho hB.r_pos hl (len_anti hB.r_pos hs') k') hq hq1 (fun x y => (theta_mem hB s k x y).1)
    (mul_nonneg (mul_nonneg (mul_nonneg (G.Ck_pos 60).le hC.le) hC.le) hB.ε_pos.le) (theta_row_le hB hs k) (fun y => ?_) hm
  refine (sum_congr rfl fun x _ => ?_).trans_le (theta_row_le hB hs k y)
  rw [theta_symm, wt_sub_comm]

end MovingWeights

open MovingWeights

/-- **The covariance given the observation** (e.lower.Thetasum, line 8805). -/
theorem thetaBounds : Phi44Eps.ThetaBounds.Stmt := by
  refine (forLowerBlocks_of_facts (ι := Unit) (P := fun _ C B => ∀ t ∈ Set.Icc (-1) B.last, ∀ (k : B.Fld) (x : TorusSite B.N),
    (∀ y, 0 ≤ B.theta t k x y ∧ B.theta t k x y ≤ B.d t * fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y) ∧
    ∑ y, (1 + torusNorm (x - y) / B.len t) ^ 60 * (B.d t * fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y) ≤ C ∧
    ∑ y, (1 + torusNorm (x - y) / B.len t) ^ 60 * B.theta t k x y ≤ C * B.ε * B.ρ t k x ^ 8) ?_).mono fun _ h G => (h G).mono fun _ _ h => h ()
  intro S G c C _ hc hC _
  have hG := G.Ck_pos 60
  refine ⟨max ((Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c)) * (C * C)) (G.Ck 60 * C * C), lt_max_of_lt_right (by positivity), fun B R hB _ t ht k x => ⟨theta_mem hB t k x, ?_, ?_⟩⟩
  · exact (row_le hc hB ht x).trans (le_max_left _ _)
  · refine (theta_row_le hB ht k x).trans ?_
    have h1 := (zero_lt_one.trans_le (one_le_rho hB.r_pos t k x)).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.ε_pos.le) (pow_nonneg h1 8)

/-- **Lemma 20.6(ii)** (e.lower.transfer, line 8876). -/
theorem lowerWeightsTransfer : Phi44Eps.LowerWeights.partTransfer.Stmt := by
  refine (forLowerBlocks_of_facts (ι := Unit) (P := fun _ C B => ∀ s' s : ℝ, -1 ≤ s' → s' ≤ s → s ≤ B.last → ∀ m : ℕ, m ≤ 40 →
    ∀ q : B.Fld, (∀ z, 0 ≤ q z) → ∑ z, q z * (1 + torusNorm z / B.len s) ^ 60 ≤ 1 → ∀ (a k k' : B.Fld), (∀ x, 0 ≤ a x) →
      ∑ y, (∑ x, a x * (Matrix.circulant q * B.theta s k) x y) ^ 2 * B.ρ s' k' y ^ m ≤
        C * B.ε ^ 2 * ∑ x, a x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ m) ?_).mono fun _ h G => (h G).mono fun _ _ h => h ()
  intro S G c C _ _ hC _
  have hG := G.Ck_pos 60
  refine ⟨(G.Ck 60 * C * C) ^ 2, by positivity, fun B R hB _ s' s hs' hss hs m hm q hq hq1 a k k' _ => ?_⟩
  exact (transfer_theta_le hC hB hss ⟨hs'.trans hss, hs⟩ hm hq hq1 a k k').trans_eq (by rw [mul_pow _ B.ε])

end Phi44Eps.Proofs
