module

public import Phi44Eps.Proofs.S1314.Sources.Tested
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Pairs
import Phi44Eps.Proofs.S1314.Sources.TraceBound
import Phi44Eps.Proofs.S1314.Sources.WaveJets
import Phi44Eps.Proofs.S9.LinearLoss.Spread
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Fourier transform at small momenta

Paper `paper/phi44eps.tex`, lines 5209–5225. For a kernel `b` that is bounded along smooth functions, `|b̂(0)| ≤ C R^α M` and `|b̂(p) - b̂(0)| ≤ C R^α M (R|p|)² (1+R|p|)²` (`exists_wave_bounds`). The value `b̂(p) - b̂(0) = ∑_y (cos p·(y-x) - 1) b(y-x)` is averaged over `x`
with a smooth function of size `R`, and `cos p·(y-x) - 1 = cos(p·x)(cos(p·y) - 1) + sin(p·x) sin(p·y) + (cos(p·x) - 1)`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open LinearLoss KernelNorm

variable {ε R M : ℝ} {b : Site → ℝ}

/-- The bilinear form of the convolution, in units of `R`. -/
private noncomputable def form (ε R : ℝ) (b : Site → ℝ) (φ₁ φ₂ : Space → ℝ) : ℝ := ∑' x, unitSource ε R φ₁ x * ∑' y, unitSource ε R φ₂ y * b (y - x)

private theorem summable_shift (hb : Summable b) (x : Site) : Summable fun y => b (y - x) := (Equiv.subRight x).summable_iff.2 hb

private theorem finite_ball {φ : Space → ℝ} (hR : 0 < R) (h0 : ∀ z, 1 < ‖z‖ → φ z = 0) : (Function.support (unitSource ε R φ)).Finite :=
  Transfer.finite_unitSource hR (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz => by
    by_contra h
    exact hz (h0 z (by simpa using h)))

/-- The second function need not have bounded support. -/
private theorem exists_extend : ∃ D : ℝ, 0 < D ∧ ∀ {ε R M : ℝ} {b : Site → ℝ}, 0 < R → IsTested ε R M b → ∀ {φ₁ φ₂ : Space → ℝ} {A₁ A₂ B : ℝ}, 0 ≤ A₁ → 0 ≤ A₂ → ContDiff ℝ 2 φ₁ → ContDiff ℝ 2 φ₂ → (∀ z, 1 < ‖z‖ → φ₁ z = 0) → (∀ z, |φ₂ z| ≤ B) →
    (∀ z, HasJet A₁ φ₁ z) → (∀ z, HasJet (A₂ * (1 + ‖z‖) ^ 2) φ₂ z) → |form ε R b φ₁ φ₂| ≤ D * (A₁ * A₂ * M) := by
  obtain ⟨ψ, hψ⟩ := Transfer.exists_cutoffProfile
  obtain ⟨D, hD, hcut⟩ := exists_cut_jet hψ
  obtain ⟨ρ, hρ⟩ := hψ.compact.isCompact.isBounded.subset_closedBall (0 : Space)
  refine ⟨4 * D + 1, by positivity, fun {ε R M b} hR hb {φ₁ φ₂ A₁ A₂ B} hA₁ hA₂ c1 c2 z1 hB j1 j2 => ?_⟩
  have hM := hb.nonneg
  let ζ (n : ℕ) (z : Space) : ℝ := ψ (((n : ℝ) + 1)⁻¹ • z)
  have hζ1 (n : ℕ) : ContDiff ℝ 2 (ζ n) := hψ.contDiff.comp (contDiff_id.const_smul _)
  have hζ0 (n : ℕ) (z : Space) (hz : |ρ| * ((n : ℝ) + 1) < ‖z‖) : ζ n z = 0 := by
    by_contra h
    have h1 := hρ (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self ρ) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    linarith
  have hζ (z : Space) : ∀ᶠ n in atTop, ζ n z = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
    filter_upwards [eventually_ge_atTop N] with n hn
    refine hψ.eq_one _ ?_
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  have h1 (n : ℕ) : |form ε R b φ₁ fun z => ζ n z * φ₂ z| ≤ (4 * D + 1) * (A₁ * A₂ * M) := by
    refine (hb.bound φ₁ _ A₁ (4 * D * A₂) (|ρ| * ((n : ℝ) + 1)) hA₁ (by positivity) (by positivity) c1 ((hζ1 n).mul c2) z1 (fun z hz => by rw [hζ0 n z hz, zero_mul]) j1 fun z => ?_).trans ?_
    · exact (HasJet.mul (hζ1 n) c2 (hcut n z) (j2 z)).mono (le_of_eq (by ring))
    · calc _ = 4 * D * (A₁ * A₂ * M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hf := finite_ball (ε := ε) hR z1
  have e (φ : Space → ℝ) : form ε R b φ₁ φ = ∑ x ∈ hf.toFinset, unitSource ε R φ₁ x * ∑' y, unitSource ε R φ y * b (y - x) :=
    tsum_eq_sum fun x hx => by rw [show unitSource ε R φ₁ x = 0 by simpa using hx, zero_mul]
  have hlim : Tendsto (fun n => form ε R b φ₁ fun z => ζ n z * φ₂ z) atTop (𝓝 (form ε R b φ₁ φ₂)) := by
    simp only [e]
    refine tendsto_finsetSum _ fun x _ => Tendsto.const_mul _ ?_
    refine tendsto_tsum_of_dominated_convergence ((summable_shift hb.summable x).norm.mul_left (R ^ (-((3 + alphaExp ε) / 2)) * B)) (fun y => ?_) (.of_forall fun n y => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hζ (scaledSite R y)] with n h
      rw [unitSource, unitSource, h, one_mul]
    · have hs : 0 ≤ R ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_nonneg hR.le _
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [unitSource, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs, abs_mul, abs_of_nonneg (hψ.mem_Icc _).1]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (hψ.mem_Icc _).2).trans (hB _)) hs
  exact le_of_tendsto hlim.abs (.of_forall h1)

/-! ### The average -/

private theorem norm_le_of_coord {v : Space} {a : ℝ} (ha : 0 ≤ a) (h : ∀ k, |v k| ≤ a) : ‖v‖ ≤ 2 * a := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 (k : Fin 3) : ‖v k‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h k) 2
  rw [Fin.sum_univ_three]
  nlinarith [h1 0, h1 1, h1 2, sq_nonneg a]

/-- A sum over a ball of radius `R` has at least `R³/64` terms. -/
private theorem count_le {η : Space → ℝ} (h0 : ∀ z, 0 ≤ η z) (h1 : ∀ z, ‖z‖ ≤ 1 / 2 → η z = 1) (hR : 0 < R) (Λ : Finset Site) (hΛ : ∀ x, x ∉ Λ → η (scaledSite R x) = 0) : R ^ 3 / 64 ≤ ∑ x ∈ Λ, η (scaledSite R x) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊R / 4⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) ≤ R / 4 := by rw [hm]; exact Nat.floor_le (by positivity)
  have hm2 : R / 4 < m + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
  let S : Finset Site := Fintype.piFinset fun _ => Icc (-(m : ℤ)) m
  have hS (x : Site) (hx : x ∈ S) : η (scaledSite R x) = 1 := by
    refine h1 _ ((norm_le_of_coord (a := 1 / 4) (by norm_num) fun k => ?_).trans_eq (by norm_num))
    have h2 := mem_Icc.1 (Fintype.mem_piFinset.1 hx k)
    have h3 : |(x k : ℝ)| ≤ m := abs_le.2 ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    have h4 : scaledSite R x k = R⁻¹ * x k := by simp [scaledSite, siteToSpace]
    rw [h4, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR]
    linarith
  have hsub : S ⊆ Λ := fun x hx => by
    by_contra h
    have := hΛ x h
    rw [hS x hx] at this
    exact one_ne_zero this
  have hcard : (S.card : ℝ) = (2 * m + 1) ^ 3 := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    have : (m + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [this]
    push_cast
    ring
  calc R ^ 3 / 64 = (R / 4) ^ 3 := by ring
    _ ≤ (2 * (m : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]) 3
    _ = ∑ x ∈ S, η (scaledSite R x) := by rw [sum_congr rfl hS, sum_const, nsmul_eq_mul, mul_one, hcard]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => h0 _

/-- **The transform of a kernel that is bounded along smooth functions.** -/
theorem exists_wave_bounds : ∃ C : ℝ, 0 < C ∧ ∀ {ε R M : ℝ} {b : Site → ℝ}, 0 < R → IsTested ε R M b →
    |wave b 0| ≤ C * R ^ alphaExp ε * M ∧ ∀ p, |wave b p - wave b 0| ≤ C * R ^ alphaExp ε * M * ((R * ‖p‖) ^ 2 * (1 + R * ‖p‖) ^ 2) := by
  obtain ⟨D, hD, hext⟩ := exists_extend
  let f : ContDiffBump (0 : Space) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let η : Space → ℝ := f
  have hη0 (z : Space) : 0 ≤ η z := f.nonneg
  have hη1 (z : Space) (hz : ‖z‖ ≤ 1 / 2) : η z = 1 := f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
  have hη2 (z : Space) (hz : 1 < ‖z‖) : η z = 0 := f.zero_of_le_dist ((dist_zero_right z).symm ▸ hz.le)
  have hηc : ContDiff ℝ 2 η := f.contDiff
  obtain ⟨B, hB, hηj⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, HasJet B η z := by
    have h (k : ℕ) (hk : k ≤ 2) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ k η x‖ ≤ B :=
      (hηc.continuous_iteratedFDeriv (by exact_mod_cast hk)).bounded_above_of_compact_support (f.hasCompactSupport.iteratedFDeriv k)
    choose! B hB using h
    have hB0 (k : ℕ) (hk : k ≤ 2) : 0 ≤ B k := (norm_nonneg _).trans (hB k hk 0)
    exact ⟨∑ k ∈ range 3, B k, sum_nonneg fun k hk => hB0 k (Nat.lt_succ_iff.1 (mem_range.1 hk)), fun z k hk =>
      (hB k hk _).trans (single_le_sum (f := B) (fun k hk => hB0 k (Nat.lt_succ_iff.1 (mem_range.1 hk))) (mem_range.2 (Nat.lt_succ_of_le hk)))⟩
  refine ⟨64 * (28 * B * D) + 1, by positivity, fun {ε R M b} hR hb => ?_⟩
  have hM := hb.nonneg
  obtain ⟨ν, hν⟩ : ∃ ν, ν = R ^ (-((3 + alphaExp ε) / 2)) := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; exact Real.rpow_pos_of_pos hR _
  have hRα : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  have hν2 : ν * ν * (R ^ 3 * R ^ alphaExp ε) = 1 := by
    have : (R : ℝ) ^ 3 = R ^ (3 : ℝ) := by exact_mod_cast (Real.rpow_natCast R 3).symm
    rw [hν, this, ← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hR, show -((3 + alphaExp ε) / 2) + -((3 + alphaExp ε) / 2) + (3 + alphaExp ε) = 0 by ring, Real.rpow_zero]
  have hf := finite_ball (ε := ε) hR hη2
  set Λ := hf.toFinset with hΛdef
  have hΛ (x : Site) (hx : x ∉ Λ) : η (scaledSite R x) = 0 := by
    have h1 : unitSource ε R η x = 0 := by simpa [Λ] using hx
    rw [unitSource, ← hν] at h1
    exact (mul_eq_zero.1 h1).resolve_left hν0.ne'
  set N := ∑ x ∈ Λ, η (scaledSite R x) with hN
  have hN1 : R ^ 3 / 64 ≤ N := count_le hη0 hη1 hR Λ hΛ
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN1
  -- the conclusion from a bound of the average
  have hfin {t A : ℝ} (hA : 0 ≤ A) (h : |ν * ν * (N * t)| ≤ 28 * B * D * A) : |t| ≤ 64 * (28 * B * D) * R ^ alphaExp ε * A := by
    rw [abs_mul (ν * ν), abs_mul N, abs_of_pos (mul_pos hν0 hν0), abs_of_pos hN0] at h
    have h1 : ν * ν * (R ^ 3 / 64 * |t|) ≤ 28 * B * D * A := le_trans (by gcongr) h
    calc |t| = ν * ν * (R ^ 3 * R ^ alphaExp ε) * |t| := by rw [hν2, one_mul]
      _ = 64 * R ^ alphaExp ε * (ν * ν * (R ^ 3 / 64 * |t|)) := by ring
      _ ≤ 64 * R ^ alphaExp ε * (28 * B * D * A) := by gcongr
      _ = _ := by ring
  have hform (θ φ : Space → ℝ) : form ε R b (fun z => η z * θ z) φ = ∑ x ∈ Λ, ν * ν * (η (scaledSite R x) * (θ (scaledSite R x) * ∑' y, φ (scaledSite R y) * b (y - x))) := by
    rw [form, tsum_eq_sum (s := Λ) fun x hx => by rw [unitSource, hΛ x hx, zero_mul, mul_zero, zero_mul]]
    refine sum_congr rfl fun x _ => ?_
    simp only [unitSource, ← hν, mul_assoc ν]
    rw [tsum_mul_left]
    ring
  have hbx (x : Site) : HasSum (fun y => b (y - x)) (wave b 0) := by
    have h1 : HasSum b (wave b 0) := (hasSum_wave hb.summable 0).congr_fun fun x => by simp [momentumDot]
    exact (Equiv.subRight x).hasSum_iff.2 h1
  constructor
  · have h1 := hext hR hb (φ₁ := fun z => η z * 1) (φ₂ := fun _ => 1) (A₁ := B) (A₂ := 1) (B := 1) hB zero_le_one (hηc.mul contDiff_const) contDiff_const (fun z hz => by rw [hη2 z hz, zero_mul]) (fun z => by rw [abs_one])
      (fun z => by simpa only [mul_one] using hηj z) fun z => (hasJet_one z).mono (by rw [one_mul]; exact one_le_pow₀ (by linarith [norm_nonneg z]))
    have h2 : form ε R b (fun z => η z * 1) (fun _ => 1) = ν * ν * (N * wave b 0) := by
      rw [hform (fun _ => 1), hN, sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [one_mul]
      rw [(hbx x).tsum_eq]
    rw [h2] at h1
    refine (hfin (A := M) hM (h1.trans ?_)).trans ?_
    · have : 0 ≤ B * D * M := by positivity
      linarith
    · have : 0 ≤ R ^ alphaExp ε * M := by positivity
      linarith
  · intro p
    set k : Space := R • p with hk
    have hkn : ‖k‖ = R * ‖p‖ := by rw [hk, norm_smul, Real.norm_of_nonneg hR.le]
    have hkx (x : Site) : inner ℝ k (scaledSite R x) = momentumDot p x := by
      rw [ResponseWave.momentumDot_eq_inner, hk, scaledSite, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    obtain ⟨cc, cs⟩ := contDiff_wave k
    have hn := norm_nonneg k
    -- the three terms
    have h1 := hext hR hb (φ₁ := fun z => η z * Real.cos (inner ℝ k z)) (φ₂ := fun z => Real.cos (inner ℝ k z) - 1) (A₁ := 4 * B * (1 + ‖k‖) ^ 2) (A₂ := ‖k‖ ^ 2) (B := 2) (by positivity) (by positivity) (hηc.mul cc) (cc.sub contDiff_const)
      (fun z hz => by rw [hη2 z hz, zero_mul]) (fun z => by rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (inner ℝ k z), Real.cos_le_one (inner ℝ k z)]) (fun z => HasJet.mul hηc cc (hηj z) (hasJet_cos k z)) fun z => hasJet_cos_sub_one k z
    have hball {θ : Space → ℝ} {A : Space → ℝ} {A' : ℝ} (hθ : ContDiff ℝ 2 θ) (hA' : 0 ≤ A') (hj : ∀ z, HasJet (A z) θ z) (h : ∀ z, ‖z‖ ≤ 1 → A z ≤ A') (z : Space) : HasJet (4 * B * A') (fun y => η y * θ y) z := by
      by_cases hz : ‖z‖ ≤ 1
      · exact (HasJet.mul hηc hθ (hηj z) (hj z)).mono (mul_le_mul_of_nonneg_left (h z hz) (by positivity))
      · refine HasJet.mono (HasJet.of_eventually_zero ?_) (by positivity : (0 : ℝ) ≤ _)
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hz)] with y hy
        rw [hη2 y hy, zero_mul]
    have h2 := hext hR hb (φ₁ := fun z => η z * Real.sin (inner ℝ k z)) (φ₂ := fun z => Real.sin (inner ℝ k z)) (A₁ := 4 * B * (2 * (‖k‖ * (1 + ‖k‖)))) (A₂ := ‖k‖ * (1 + ‖k‖)) (B := 1) (by positivity) (by positivity) (hηc.mul cs) cs
      (fun z hz => by rw [hη2 z hz, zero_mul]) (fun z => Real.abs_sin_le_one _)
      (hball cs (by positivity) (hasJet_sin k) fun z hz => by
        calc _ ≤ ‖k‖ * (1 + ‖k‖) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring) fun z => (hasJet_sin k z).mono (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith [norm_nonneg z]) two_ne_zero) (by positivity))
    have h3 := hext hR hb (φ₁ := fun z => η z * (Real.cos (inner ℝ k z) - 1)) (φ₂ := fun _ => 1) (A₁ := 4 * B * (4 * ‖k‖ ^ 2)) (A₂ := 1) (B := 1) (by positivity) zero_le_one (hηc.mul (cc.sub contDiff_const)) contDiff_const
      (fun z hz => by rw [hη2 z hz, zero_mul]) (fun z => by rw [abs_one])
      (hball (cc.sub contDiff_const) (by positivity) (hasJet_cos_sub_one k) fun z hz => by
        calc _ ≤ ‖k‖ ^ 2 * (1 + 1) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
          _ = _ := by ring) fun z => (hasJet_one z).mono (by rw [one_mul]; exact one_le_pow₀ (by linarith [norm_nonneg z]))
    have hsum : form ε R b (fun z => η z * Real.cos (inner ℝ k z)) (fun z => Real.cos (inner ℝ k z) - 1) + form ε R b (fun z => η z * Real.sin (inner ℝ k z)) (fun z => Real.sin (inner ℝ k z)) + form ε R b (fun z => η z * (Real.cos (inner ℝ k z) - 1)) (fun _ => 1) =
        ν * ν * (N * (wave b p - wave b 0)) := by
      rw [hform, hform, hform, ← sum_add_distrib, ← sum_add_distrib, hN, sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [hkx]
      have s0 := summable_shift hb.summable x
      have s1 : Summable fun y => (Real.cos (momentumDot p y) - 1) * b (y - x) := (s0.norm.mul_left 2).of_norm_bounded fun y => by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.neg_one_le_cos (momentumDot p y), Real.cos_le_one (momentumDot p y)]
      have s2 : Summable fun y => Real.sin (momentumDot p y) * b (y - x) := s0.norm.of_norm_bounded fun y => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      have h4 := ((s1.hasSum.mul_left (Real.cos (momentumDot p x))).add (s2.hasSum.mul_left (Real.sin (momentumDot p x)))).add (s0.hasSum.mul_left (Real.cos (momentumDot p x) - 1))
      have h5 : HasSum (fun y => b (y - x) * Real.cos (momentumDot p (y - x)) - b (y - x)) (wave b p - wave b 0) := ((Equiv.subRight x).hasSum_iff.2 (hasSum_wave hb.summable p)).sub (hbx x)
      have h6 := h5.unique (h4.congr_fun fun y => by
        rw [Fourier.momentumDot_sub_right, Real.cos_sub]
        ring)
      rw [h6]
      simp only [one_mul]
      ring
    rw [← hkn]
    have hP : 0 ≤ ‖k‖ ^ 2 * (1 + ‖k‖) ^ 2 := by positivity
    refine (hfin (A := M * (‖k‖ ^ 2 * (1 + ‖k‖) ^ 2)) (by positivity) ?_).trans ?_
    · rw [← hsum]
      refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add h1 h2) h3).trans ?_)
      have h7 : ‖k‖ ^ 2 ≤ ‖k‖ ^ 2 * (1 + ‖k‖) ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      calc _ = B * D * M * (12 * (‖k‖ ^ 2 * (1 + ‖k‖) ^ 2) + 16 * ‖k‖ ^ 2) := by ring
        _ ≤ B * D * M * (12 * (‖k‖ ^ 2 * (1 + ‖k‖) ^ 2) + 16 * (‖k‖ ^ 2 * (1 + ‖k‖) ^ 2)) := by gcongr
        _ = _ := by ring
    · calc _ = 64 * (28 * B * D) * (R ^ alphaExp ε * M * (‖k‖ ^ 2 * (1 + ‖k‖) ^ 2)) := by ring
        _ ≤ (64 * (28 * B * D) + 1) * (R ^ alphaExp ε * M * (‖k‖ ^ 2 * (1 + ‖k‖) ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

end Phi44Eps.Proofs.SourceFlow
