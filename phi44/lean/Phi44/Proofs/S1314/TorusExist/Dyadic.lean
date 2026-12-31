module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Dyadic chaining (background for `torusLangevinExists`)

If the dyadic increments of `f : ℝ → ℝ` on `[0,T]` at level `n ≥ J` are at most `ρⁿ`, `ρ < 1`, then the step approximations
`f(⌊2ⁿt⌋/2ⁿ)` converge, uniformly on `(-∞,T]`, to a continuous function (Kolmogorov–Chentsov, deterministic half).
-/

@[expose] public section

namespace Phi44.Proofs.TorusExist

open Filter Topology

/-- The step approximation of level `n`. -/
noncomputable def dstep (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := f ((⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / 2 ^ n)

/-- The limit of the step approximations. -/
noncomputable def dyadicLim (f : ℝ → ℝ) (t : ℝ) : ℝ := limUnder atTop (fun n => dstep f n t)

/-- The hypothesis on the dyadic increments on `[0,T]` from level `J` on. -/
def DyadicBound (f : ℝ → ℝ) (ρ : ℝ) (T J : ℕ) : Prop :=
  ∀ n ≥ J, ∀ k : ℕ, k < T * 2 ^ n → |f (((k : ℝ) + 1) / 2 ^ n) - f ((k : ℝ) / 2 ^ n)| ≤ ρ ^ n

variable {f : ℝ → ℝ} {ρ : ℝ} {T J : ℕ}

private lemma chain (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h : DyadicBound f ρ T J) {n : ℕ} (hn : J ≤ n) (d : ℕ) :
    ∀ k : ℕ, k ≤ T * 2 ^ (n + d) →
      |f ((k : ℝ) / 2 ^ (n + d)) - f (((k / 2 ^ d : ℕ) : ℝ) / 2 ^ n)| ≤ ρ ^ (n + 1) * (1 - ρ ^ d) / (1 - ρ) := by
  induction d with
  | zero => intro k _; simp
  | succ d ih =>
    intro k hk
    have hq : k / 2 ≤ T * 2 ^ (n + d) := by
      have : k ≤ T * 2 ^ (n + d) * 2 := by simpa [pow_succ, mul_assoc, ← add_assoc] using hk
      omega
    have ih' := ih (k / 2) hq
    have hdiv : k / 2 ^ (d + 1) = k / 2 / 2 ^ d := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    -- the step from level `n+d+1` to `n+d`
    have hstep : |f ((k : ℝ) / 2 ^ (n + (d + 1))) - f (((k / 2 : ℕ) : ℝ) / 2 ^ (n + d))| ≤ ρ ^ (n + d + 1) := by
      rcases Nat.even_or_odd' k with ⟨q, hq' | hq'⟩
      · have : k / 2 = q := by omega
        rw [this, hq']
        have : ((2 * q : ℕ) : ℝ) / 2 ^ (n + (d + 1)) = (q : ℝ) / 2 ^ (n + d) := by
          push_cast; rw [← add_assoc, pow_succ]; field_simp
        rw [this]; simp; positivity
      · have : k / 2 = q := by omega
        rw [this]
        have hlt : 2 * q < T * 2 ^ (n + d + 1) := by
          have : k ≤ T * 2 ^ (n + (d + 1)) := hk
          rw [← add_assoc] at this; omega
        have := h (n + d + 1) (by omega) (2 * q) hlt
        have e1 : (((2 * q : ℕ) : ℝ) + 1) / 2 ^ (n + d + 1) = (k : ℝ) / 2 ^ (n + (d + 1)) := by
          rw [hq', ← add_assoc]; push_cast; ring_nf
        have e2 : ((2 * q : ℕ) : ℝ) / 2 ^ (n + d + 1) = (q : ℝ) / 2 ^ (n + d) := by
          push_cast; rw [pow_succ]; field_simp
        rw [e1, e2] at this
        exact this
    calc |f ((k : ℝ) / 2 ^ (n + (d + 1))) - f (((k / 2 ^ (d + 1) : ℕ) : ℝ) / 2 ^ n)|
        ≤ |f ((k : ℝ) / 2 ^ (n + (d + 1))) - f (((k / 2 : ℕ) : ℝ) / 2 ^ (n + d))| +
          |f (((k / 2 : ℕ) : ℝ) / 2 ^ (n + d)) - f (((k / 2 / 2 ^ d : ℕ) : ℝ) / 2 ^ n)| := by
          rw [hdiv]; exact abs_sub_le _ _ _
      _ ≤ ρ ^ (n + d + 1) + ρ ^ (n + 1) * (1 - ρ ^ d) / (1 - ρ) := add_le_add hstep ih'
      _ = ρ ^ (n + 1) * (1 - ρ ^ (d + 1)) / (1 - ρ) := by
          have : (1 - ρ) ≠ 0 := by linarith
          field_simp
          ring

private lemma floor_le_mul {t : ℝ} {T : ℕ} (ht : t ≤ T) (N : ℕ) : ⌊(2 : ℝ) ^ N * t⌋₊ ≤ T * 2 ^ N := by
  apply Nat.floor_le_of_le
  push_cast
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) N]

private lemma dstep_diff (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h : DyadicBound f ρ T J) {n : ℕ} (hn : J ≤ n) (d : ℕ)
    {t : ℝ} (ht : t ≤ T) :
    |dstep f (n + d) t - dstep f n t| ≤ ρ ^ (n + 1) / (1 - ρ) := by
  have hk := floor_le_mul ht (n + d)
  have h1 := chain hρ0 hρ1 h hn d _ hk
  have e : ⌊(2 : ℝ) ^ (n + d) * t⌋₊ / 2 ^ d = ⌊(2 : ℝ) ^ n * t⌋₊ := by
    have : (2 : ℝ) ^ (n + d) * t / ((2 ^ d : ℕ) : ℝ) = 2 ^ n * t := by
      push_cast; rw [pow_add]; field_simp
    rw [← this, Nat.floor_div_natCast]
  rw [e] at h1
  refine h1.trans ?_
  have : 0 < 1 - ρ := by linarith
  rw [div_le_div_iff_of_pos_right this]
  have : 0 ≤ ρ ^ d := by positivity
  have : 0 < ρ ^ (n + 1) := by positivity
  nlinarith

private lemma floor_succ_le {a b : ℝ} (hb : b ≤ a + 1) : ⌊b⌋₊ ≤ ⌊a⌋₊ + 1 := by
  rcases lt_or_ge a 0 with ha | ha
  · have : b < 1 := by linarith
    rw [Nat.floor_eq_zero.2 this]; exact Nat.zero_le _
  · calc ⌊b⌋₊ ≤ ⌊a + 1⌋₊ := Nat.floor_le_floor hb
      _ = ⌊a⌋₊ + 1 := Nat.floor_add_one ha

private lemma dstep_mod_aux (hρ0 : 0 ≤ ρ) (h : DyadicBound f ρ T J) {n : ℕ} (hn : J ≤ n) {s t : ℝ} (ht : t ≤ T)
    (hst : s ≤ t) (hd : t - s ≤ 1 / 2 ^ n) : |dstep f n t - dstep f n s| ≤ ρ ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hmono : (2 : ℝ) ^ n * s ≤ 2 ^ n * t := by gcongr
  have hle : (2 : ℝ) ^ n * t ≤ 2 ^ n * s + 1 := by
    have : (2 : ℝ) ^ n * (t - s) ≤ 1 := by
      calc (2 : ℝ) ^ n * (t - s) ≤ 2 ^ n * (1 / 2 ^ n) := by gcongr
        _ = 1 := by field_simp
    linarith
  have h3 := floor_succ_le hle
  have h4 := Nat.floor_le_floor hmono
  have h5 := floor_le_mul ht n
  unfold dstep
  rcases Nat.lt_or_ge ⌊(2 : ℝ) ^ n * s⌋₊ ⌊(2 : ℝ) ^ n * t⌋₊ with hlt | hge
  · have : ⌊(2 : ℝ) ^ n * t⌋₊ = ⌊(2 : ℝ) ^ n * s⌋₊ + 1 := by omega
    rw [this]
    have := h n hn ⌊(2 : ℝ) ^ n * s⌋₊ (by omega)
    push_cast
    exact this
  · have : ⌊(2 : ℝ) ^ n * t⌋₊ = ⌊(2 : ℝ) ^ n * s⌋₊ := by omega
    rw [this]; simp; positivity

private lemma dstep_mod (hρ0 : 0 ≤ ρ) (h : DyadicBound f ρ T J) {n : ℕ} (hn : J ≤ n) {s t : ℝ} (hs : s ≤ T) (ht : t ≤ T)
    (hd : |t - s| ≤ 1 / 2 ^ n) : |dstep f n t - dstep f n s| ≤ ρ ^ n := by
  rcases le_total s t with hst | hst
  · exact dstep_mod_aux hρ0 h hn ht hst (by rwa [abs_of_nonneg (sub_nonneg.2 hst)] at hd)
  · rw [abs_sub_comm]
    exact dstep_mod_aux hρ0 h hn hs hst (by rwa [abs_of_nonpos (sub_nonpos.2 hst), neg_sub] at hd)

private lemma dstep_cauchy (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h : DyadicBound f ρ T J) {t : ℝ} (ht : t ≤ T) :
    CauchySeq (fun n => dstep f n t) := by
  rw [← cauchySeq_shift J]
  refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (ρ ^ (N + J + 1) / (1 - ρ))) ?_ ?_
  · intro a b N hNa hNb
    have h1 := dstep_diff hρ0 hρ1 h (n := N + J) (by omega) (a - N) ht
    have h2 := dstep_diff hρ0 hρ1 h (n := N + J) (by omega) (b - N) ht
    have ea : N + J + (a - N) = a + J := by omega
    have eb : N + J + (b - N) = b + J := by omega
    rw [ea] at h1; rw [eb] at h2
    rw [Real.dist_eq]
    calc |dstep f (a + J) t - dstep f (b + J) t|
        = |(dstep f (a + J) t - dstep f (N + J) t) - (dstep f (b + J) t - dstep f (N + J) t)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  · have h0 : Tendsto (fun N : ℕ => ρ ^ (N + J + 1) / (1 - ρ)) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => ρ ^ (N + J + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp
          (tendsto_atTop_mono (fun N => by simp only [id]; omega) tendsto_id)
      simpa using this.div_const (1 - ρ)
    simpa using h0.const_mul 2

private lemma dyadicLim_tendsto_aux (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h : DyadicBound f ρ T J) {t : ℝ} (ht : t ≤ T) :
    Tendsto (fun n => dstep f n t) atTop (𝓝 (dyadicLim f t)) :=
  (dstep_cauchy hρ0 hρ1 h ht).tendsto_limUnder

private lemma dyadicLim_close (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h : DyadicBound f ρ T J) {n : ℕ} (hn : J ≤ n)
    {t : ℝ} (ht : t ≤ T) : |dyadicLim f t - dstep f n t| ≤ ρ ^ (n + 1) / (1 - ρ) := by
  have hT := (dyadicLim_tendsto_aux hρ0 hρ1 h ht).comp (tendsto_atTop_mono (fun d : ℕ => Nat.le_add_left d n) tendsto_id)
  have : Tendsto (fun d : ℕ => |dstep f (n + d) t - dstep f n t|) atTop (𝓝 |dyadicLim f t - dstep f n t|) :=
    (hT.sub_const _).abs
  exact le_of_tendsto' this fun d => dstep_diff hρ0 hρ1 h hn d ht

/-- The step approximations converge everywhere, when the dyadic bounds hold on every `[0,T]`. -/
theorem dyadicLim_tendsto (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h : ∀ T : ℕ, ∃ J, DyadicBound f ρ T J) (t : ℝ) :
    Tendsto (fun n => dstep f n t) atTop (𝓝 (dyadicLim f t)) := by
  obtain ⟨J, hJ⟩ := h ⌈t⌉₊
  exact dyadicLim_tendsto_aux hρ0 hρ1 hJ (Nat.le_ceil t)

/-- The limit is continuous. -/
theorem dyadicLim_continuous (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h : ∀ T : ℕ, ∃ J, DyadicBound f ρ T J) :
    Continuous (dyadicLim f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨J, hJ⟩ := h (⌈t₀⌉₊ + 1)
  set T : ℕ := ⌈t₀⌉₊ + 1
  have hT : t₀ < T := by have := Nat.le_ceil t₀; simp only [T]; push_cast; linarith
  refine ContinuousOn.continuousAt ?_ (Iio_mem_nhds hT)
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  have hlim : Tendsto (fun n : ℕ => 2 * (ρ ^ (n + 1) / (1 - ρ)) + ρ ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ρ ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
    have h2 : Tendsto (fun n : ℕ => ρ ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 h1
    simpa using ((h2.div_const (1 - ρ)).const_mul 2).add h1
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  set n := max N J
  have hn : J ≤ n := le_max_right _ _
  have hNn : 2 * (ρ ^ (n + 1) / (1 - ρ)) + ρ ^ n < ε := hN n (le_max_left _ _)
  refine ⟨1 / 2 ^ n, by positivity, fun a ha hab => ?_⟩
  have ha' : a ≤ T := le_of_lt ha
  have hb' : b ≤ T := le_of_lt hb
  rw [Real.dist_eq] at hab ⊢
  have e1 := dyadicLim_close hρ0 hρ1 hJ hn ha'
  have e2 := dyadicLim_close hρ0 hρ1 hJ hn hb'
  have e3 := dstep_mod hρ0.le hJ hn hb' ha' hab.le
  calc |dyadicLim f a - dyadicLim f b|
      = |(dyadicLim f a - dstep f n a) + (dstep f n a - dstep f n b) + (dstep f n b - dyadicLim f b)| := by ring_nf
    _ ≤ |dyadicLim f a - dstep f n a| + |dstep f n a - dstep f n b| + |dstep f n b - dyadicLim f b| :=
        (abs_add_three _ _ _)
    _ ≤ ρ ^ (n + 1) / (1 - ρ) + ρ ^ n + ρ ^ (n + 1) / (1 - ρ) := by
        exact add_le_add (add_le_add e1 e3) (by rw [abs_sub_comm]; exact e2)
    _ < ε := by linarith

end Phi44.Proofs.TorusExist
