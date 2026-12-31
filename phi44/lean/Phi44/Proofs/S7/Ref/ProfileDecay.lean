module

public import Phi44.Proofs.S7.Ref.ProfileBase
public import Phi44.Proofs.S7.Ref.ProfileAverage
public import Phi44.Proofs.S7.Ref.ProfileNoise
import Phi44.Proofs.S7.Ref.Stiffness

/-!
# Exponential decay of multilevel conditional means

Equation `e.profile` follows by combining the block average and noise
bounds in the decomposition of paper line 675.
-/

open Matrix

namespace Phi44.Proofs

/-- Uniform profile estimates in graph distance, including each fine
difference and the stiffness derivative. -/
public theorem condMean_decay_graph (hp : GaussianReference.planeWave.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    (hpoisson : TorusPoissonSummation.Stmt) (hcontour : ContourShift.periodic.Stmt) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N],
      3 ≤ b → Odd b → Even N → ∀ m : ℕ,
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ i ≤ m, ∀ (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N),
        let s : ℝ := (b : ℝ) ^ (m - i)
        let R := Real.exp (-c * (torusDist1 x (scaleSite (b ^ (m - i)) y) : ℝ) / s)
        |condMean b i m N ν t x y| ≤ K * s⁻¹ * R ∧
        |deriv (fun a => condMean b i m N a t x y) ν| ≤ K * s⁻¹ * R ∧
        ∀ k, |condMean b i m N ν t (x + unitSite k) y - condMean b i m N ν t x y| ≤
          K * (s ^ 2)⁻¹ * R := by
  obtain ⟨r₁, hr₁, A, hA, hbase⟩ := condMean_zero_decay hp ha hf hpoisson hcontour
  obtain ⟨r₂, hr₂, B, hB, hprec⟩ := refPrecision_decay hp ha hf hpoisson hcontour
  let r := min (r₁ / 2) (r₂ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
  let A' := A * Real.exp (3 * r)
  let B' := B * Real.exp (2 * r) * (Real.exp r + 1)
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hB' : 0 < B' := by dsimp only [B']; positivity
  refine ⟨r, hr, A' + 2 * B', by positivity, ?_⟩
  intro b N _ _ hb hodd hN m ν hν t ht i hi x y
  let s := b ^ (m - i)
  let S : ℝ := (b : ℝ) ^ (m - i)
  let R (w : TorusSite (s * N)) := Real.exp (-r * (torusDist1 w (scaleSite s y) : ℝ) / S)
  let U := blockAvg (b ^ i) (s * N)
  let T := blockAvg s N
  let J (a : ℝ) (w : TorusSite (b ^ m * N)) := condMean b 0 m N a t w y
  let P (a : ℝ) (z : TorusSite N) := (refCov b m N a t)⁻¹ z y
  let e := profileFineSiteEquiv (b := b) (N := N) hi
  let F (a : ℝ) (w : TorusSite (s * N)) := ∑ z, U w z * J a (e z)
  let G (a : ℝ) (w : TorusSite (s * N)) := ∑ z, T z w * P a z
  let τ := tau b i
  have hτ : τ ∈ Set.Icc (0 : ℝ) 2 := tau_mem_Icc hb i
  have hN' : 1 < N := by
    obtain ⟨n, hn⟩ := hN
    have := NeZero.pos N
    omega
  have hS : 0 < S := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hS1 : 1 ≤ S := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hFJ (a : ℝ) (w : TorusSite (s * N)) : condMean b i m N a t w y = F a w + τ * G a w := by
    have hh := congrArg (fun M : Matrix (TorusSite (s * N)) (TorusSite N) ℝ => M w y)
      (condMean_split b i m N hodd hi a t)
    simpa only [F, G, J, P, τ, U, T, e, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, id_eq] using hh
  have hbase' (w : TorusSite (b ^ m * N)) :
      let E := Real.exp (-r * (torusDist1 w (scaleSite (b ^ m) y) : ℝ) / (b : ℝ) ^ m)
      |J ν w| ≤ A * ((b : ℝ) ^ m)⁻¹ * E ∧
      |deriv (fun a => J a w) ν| ≤ A * ((b : ℝ) ^ m)⁻¹ * E ∧
      ∀ k, |J ν (w + unitSite k) - J ν w| ≤ A * (((b : ℝ) ^ m) ^ 2)⁻¹ * E := by
    have h := hbase b N hb hodd hN m ν hν t ht w y
    have hcmp : r * (torusDist1 w (scaleSite (b ^ m) y) : ℝ) ≤
        r₁ * torusDist w (scaleSite (b ^ m) y) := by
      have hh := mul_le_mul_of_nonneg_left (torusDist1_le_two_dist w (scaleSite (b ^ m) y)) hr.le
      have hrr : 2 * r ≤ r₁ := by linarith only [min_le_left (r₁ / 2) (r₂ / 2)]
      calc
        _ ≤ _ := hh
        _ = (2 * r) * torusDist w (scaleSite (b ^ m) y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hrr (Real.sqrt_nonneg _)
    have hE := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith only [hcmp] :
      -r₁ * torusDist w (scaleSite (b ^ m) y) ≤ -r * (torusDist1 w (scaleSite (b ^ m) y) : ℝ))
      (show 0 ≤ (b : ℝ) ^ m by positivity))
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hE (by positivity)),
      h.2.1.trans (mul_le_mul_of_nonneg_left hE (by positivity)),
      fun k => (h.2.2 k).trans (mul_le_mul_of_nonneg_left hE (by positivity))⟩
  have hprec' (z : TorusSite N) :
      |P ν z| ≤ B * Real.exp (-r * (torusDist1 z y : ℝ)) ∧
      |deriv (fun a => P a z) ν| ≤ B * Real.exp (-r * (torusDist1 z y : ℝ)) := by
    have h := hprec b N hb hodd hN m ν hν t ht z y
    have hcmp : r * (torusDist1 z y : ℝ) ≤ r₂ * torusDist z y := by
      have hh := mul_le_mul_of_nonneg_left (torusDist1_le_two_dist z y) hr.le
      have hrr : 2 * r ≤ r₂ := by linarith only [min_le_right (r₁ / 2) (r₂ / 2)]
      calc
        _ ≤ _ := hh
        _ = (2 * r) * torusDist z y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hrr (Real.sqrt_nonneg _)
    have hE : B * Real.exp (-r₂ * torusDist z y) ≤ B * Real.exp (-r * (torusDist1 z y : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hcmp])) hB.le
    change |P ν z| + |deriv (fun a => P a z) ν| +
      |deriv (fun d => (refCov b m N ν d)⁻¹ z y) t| ≤ _ at h
    exact ⟨(by linarith only [h, abs_nonneg (deriv (fun a => P a z) ν),
      abs_nonneg (deriv (fun d => (refCov b m N ν d)⁻¹ z y) t), hE]),
      (by linarith only [h, abs_nonneg (P ν z),
        abs_nonneg (deriv (fun d => (refCov b m N ν d)⁻¹ z y) t), hE])⟩
  have hF (w : TorusSite (s * N)) : |F ν w| ≤ A' * S⁻¹ * R w :=
    profileAverage_abs_le hp hodd hi r A hr.le hA.le (J ν) y (fun z => (hbase' z).1) w
  have hFΔ (k : Fin 4) : |F ν (x + unitSite k) - F ν x| ≤ A' * (S ^ 2)⁻¹ * R x :=
    profileAverage_difference_le hp hodd hN' hi r A hr.le hA.le (J ν) y (fun z k => (hbase' z).2.2 k) x k
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hFd : HasDerivAt (fun a => F a x) (∑ z, U x z * deriv (fun a => J a (e z)) ν) ν :=
    profile_hasDerivAt_sum (U x) (fun z a => J a (e z)) (fun z =>
      condMean_differentiableAt_stiffness b 0 m N (Nat.zero_le m) ν t hνpos ht.1 (e z) y)
  have hFd' : |∑ z, U x z * deriv (fun a => J a (e z)) ν| ≤ A' * S⁻¹ * R x :=
    profileAverage_abs_le hp hodd hi r A hr.le hA.le (fun z => deriv (fun a => J a z) ν) y
      (fun z => (hbase' z).2.1) x
  have hGd : HasDerivAt (fun a => G a x) (∑ z, T z x * deriv (fun a => P a z) ν) ν :=
    profile_hasDerivAt_sum (fun z => T z x) (fun z a => P a z) (fun z =>
      refPrecision_differentiableAt_stiffness b m N ν t hνpos ht.1 z y)
  have hs31 : (S ^ 3)⁻¹ ≤ S⁻¹ := by
    apply (inv_le_inv₀ (pow_pos hS _) hS).mpr
    have hh : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
    calc
      S = S * 1 := (mul_one S).symm
      _ ≤ S * S ^ 2 := mul_le_mul_of_nonneg_left hh hS.le
      _ = S ^ 3 := by ring
  have hs32 : (S ^ 3)⁻¹ ≤ (S ^ 2)⁻¹ := by
    apply (inv_le_inv₀ (pow_pos hS _) (pow_pos hS _)).mpr
    calc
      S ^ 2 = S ^ 2 * 1 := (mul_one _).symm
      _ ≤ S ^ 2 * S := mul_le_mul_of_nonneg_left hS1 (sq_nonneg _)
      _ = S ^ 3 := by ring
  have hK : B * Real.exp (2 * r) ≤ B' := by
    dsimp only [B']
    exact le_mul_of_one_le_right (by positivity) (by linarith only [Real.exp_pos r])
  have hweaken {v : ℝ} (hv : (S ^ 3)⁻¹ ≤ v) (w : TorusSite (s * N)) :
      B * Real.exp (2 * r) * (S ^ 3)⁻¹ * R w ≤ B' * v * R w :=
    mul_le_mul_of_nonneg_right (mul_le_mul hK hv (inv_nonneg.mpr (by positivity)) hB'.le) (Real.exp_pos _).le
  have hG : |G ν x| ≤ B' * S⁻¹ * R x :=
    (profileNoise_abs_le hp hodd.pow r B hr.le hB.le (P ν) y (fun z => (hprec' z).1) x).trans
      (by simpa only [Nat.cast_pow] using hweaken hs31 x)
  have hGd' : |∑ z, T z x * deriv (fun a => P a z) ν| ≤ B' * S⁻¹ * R x :=
    (profileNoise_abs_le hp hodd.pow r B hr.le hB.le (fun z => deriv (fun a => P a z) ν) y
      (fun z => (hprec' z).2) x).trans (by simpa only [Nat.cast_pow] using hweaken hs31 x)
  have hGΔ (k : Fin 4) : |G ν (x + unitSite k) - G ν x| ≤ B' * (S ^ 2)⁻¹ * R x := by
    have hh := profileNoise_difference_le hp hodd.pow r B hr.le hB.le (P ν) y (fun z => (hprec' z).1) x k
    simp only [Nat.cast_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs32 hB'.le) (Real.exp_pos _).le)
  have hadd {f g v : ℝ} (hf' : |f| ≤ A' * v * R x) (hg : |g| ≤ B' * v * R x) :
      |f + τ * g| ≤ (A' + 2 * B') * v * R x := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hτ.1]
    have hg' := mul_le_mul hτ.2 hg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    exact (add_le_add hf' hg').trans_eq (by ring)
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [hFJ]
    exact hadd (hF x) hG
  · have hh := (hFd.add (hGd.const_mul τ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun a => hFJ a x))
    rw [hh.deriv]
    exact hadd hFd' hGd'
  · rw [hFJ ν (x + unitSite k), hFJ ν x]
    rw [show F ν (x + unitSite k) + τ * G ν (x + unitSite k) - (F ν x + τ * G ν x) =
      (F ν (x + unitSite k) - F ν x) + τ * (G ν (x + unitSite k) - G ν x) by ring]
    exact hadd (hFΔ k) (hGΔ k)

end Phi44.Proofs
