module

public import Phi44.Proofs.P1.Walk.Geometry
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The time-ordered jump expansion with a nonnegative diagonal killing rate. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Phi44.Proofs.WalkComparison

open Walk (Direction)

variable {X : Type*}

def adjacent (next : X → Direction → X) (f : ℝ → X → ℝ) (s : ℝ) (x : X) : ℝ :=
  ∑ d, f s (next x d)

def primitive (c : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ s in (0 : ℝ)..t, c s x

def jump (next : X → Direction → X) (c f : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  Real.exp (-primitive c t x) *
    ∫ s in (0 : ℝ)..t, Real.exp (primitive c s x) * adjacent next f s x

def jumpTerm (next : X → Direction → X) (c : ℝ → X → ℝ) (b : X → ℝ) :
    ℕ → ℝ → X → ℝ
  | 0 => fun t x => Real.exp (-primitive c t x) * b x
  | n + 1 => jump next c (jumpTerm next c b n)

private theorem deriv_primitive {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, f r) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem hasDerivAt_primitive {c : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (s : ℝ) (x : X) :
    HasDerivAt (fun r => primitive c r x) (c s x) s :=
  deriv_primitive (hc x) s

private theorem adjacent_continuousOn (next : X → Direction → X) {f : ℝ → X → ℝ}
    (hf : ∀ x, ContinuousOn (fun s => f s x) (Ici 0)) (x : X) :
    ContinuousOn (fun s => adjacent next f s x) (Ici 0) :=
  continuousOn_finsetSum _ fun d _ => hf (next x d)

private theorem integrand_continuousOn (next : X → Direction → X) {c f : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x))
    (hf : ∀ x, ContinuousOn (fun s => f s x) (Ici 0)) (x : X) :
    ContinuousOn (fun s => Real.exp (primitive c s x) * adjacent next f s x) (Ici 0) :=
  (continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_primitive hc s x).exp.continuousAt).continuousOn.mul
      (adjacent_continuousOn next hf x)

private theorem integrable_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t :=
  (hf.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable

private theorem deriv_jump (next : X → Direction → X) {c f : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (hf : ∀ x, Continuous (fun s => f s x))
    (s : ℝ) (x : X) :
    HasDerivAt (fun r => jump next c f r x)
      (adjacent next f s x - c s x * jump next c f s x) s := by
  have hI : Continuous (fun r => Real.exp (primitive c r x) * adjacent next f r x) :=
    (continuous_iff_continuousAt.mpr fun r =>
      (hasDerivAt_primitive hc r x).exp.continuousAt).mul
        (continuous_finsetSum _ fun d _ => hf (next x d))
  refine (((hasDerivAt_primitive hc s x).neg.exp).mul (deriv_primitive hI s)).congr_deriv ?_
  have he : Real.exp (-primitive c s x) * Real.exp (primitive c s x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold jump
  change Real.exp (-primitive c s x) * -c s x * _ + _ = _
  linear_combination adjacent next f s x * he

theorem jumpTerm_zero_time (next : X → Direction → X) (c : ℝ → X → ℝ) (b : X → ℝ)
    (n : ℕ) (x : X) :
    jumpTerm next c b n 0 x = if n = 0 then b x else 0 := by
  cases n <;> simp [jumpTerm, jump, primitive]

theorem jumpTerm_deriv (next : X → Direction → X) {c : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (b : X → ℝ) (n : ℕ) (s : ℝ) (x : X) :
    HasDerivAt (fun r => jumpTerm next c b n r x)
      ((match n with
        | 0 => 0
        | k + 1 => adjacent next (jumpTerm next c b k) s x) -
        c s x * jumpTerm next c b n s x) s := by
  induction n generalizing s x with
  | zero =>
    exact (((hasDerivAt_primitive hc s x).neg.exp).mul_const (b x)).congr_deriv (by
      simp only [jumpTerm, zero_sub]; change Real.exp (-primitive c s x) * -c s x * b x = _; ring)
  | succ n ih =>
    exact deriv_jump next hc (fun y =>
      continuous_iff_continuousAt.mpr fun r => (ih r y).continuousAt) s x

theorem jumpTerm_continuous (next : X → Direction → X) {c : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (b : X → ℝ) (n : ℕ) (x : X) :
    Continuous (fun s => jumpTerm next c b n s x) :=
  continuous_iff_continuousAt.mpr fun s => (jumpTerm_deriv next hc b n s x).continuousAt

private theorem primitive_mono {c : ℝ → X → ℝ} (hc : ∀ x, Continuous (fun s => c s x))
    (hpos : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c s x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : X) :
    primitive c s x ≤ primitive c t x := by
  have hp := intervalIntegral.integral_nonneg (μ := volume) hst (fun r hr => hpos r (hs.trans hr.1) x)
  change (∫ r in (0 : ℝ)..s, c r x) ≤ ∫ r in (0 : ℝ)..t, c r x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hc x).intervalIntegrable 0 s) ((hc x).intervalIntegrable s t)]
  linarith only [hp]

private theorem jump_nonneg (next : X → Direction → X) (c f : ℝ → X → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : X)
    (hf : ∀ s ∈ Icc 0 t, ∀ y, 0 ≤ f s y) : 0 ≤ jump next c f t x := by
  refine mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ht fun s hs => ?_)
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun d _ => hf s hs (next x d))

private theorem abs_jump_le (next : X → Direction → X) {c f : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (hpos : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c s x)
    (hf : ∀ x, ContinuousOn (fun s => f s x) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (x : X) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t)
    (hle : ∀ s ∈ Icc 0 t, (∑ d, |f s (next x d)|) ≤ g s) :
    |jump next c f t x| ≤ ∫ s in (0 : ℝ)..t, g s := by
  rw [jump, ← intervalIntegral.integral_const_mul]
  let F (s : ℝ) := Real.exp (-primitive c t x) *
    (Real.exp (primitive c s x) * adjacent next f s x)
  change |∫ s in (0 : ℝ)..t, F s| ≤ _
  have hF := integrable_of_continuousOn
    ((integrand_continuousOn next hc hf x).const_mul (Real.exp (-primitive c t x))) ht
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
    (intervalIntegral.integral_mono_on ht hF.abs hg fun s hs => ?_)
  have hexp : Real.exp (-primitive c t x) * Real.exp (primitive c s x) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith only [primitive_mono hc hpos hs.1 hs.2 x]
  simp only [F, ← mul_assoc, abs_mul, abs_of_nonneg (Real.exp_pos _).le, adjacent]
  exact ((mul_le_of_le_one_left (abs_nonneg _) hexp).trans
    (Finset.abs_sum_le_sum_abs _ _)).trans (hle s hs)

private theorem integral_factorial (n : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, s ^ n / (n.factorial : ℝ)) = t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_div]

private theorem jump_sub (next : X → Direction → X) {c f g : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x))
    (hf : ∀ x, ContinuousOn (fun s => f s x) (Ici 0))
    (hg : ∀ x, ContinuousOn (fun s => g s x) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    jump next c (fun s y => f s y - g s y) t x =
      jump next c f t x - jump next c g t x := by
  simp only [jump, adjacent, Finset.sum_sub_distrib, mul_sub]
  have h := intervalIntegral.integral_sub
    (integrable_of_continuousOn (integrand_continuousOn next hc hf x) ht)
    (integrable_of_continuousOn (integrand_continuousOn next hc hg x) ht)
  unfold adjacent at h
  rw [h, mul_sub]

private theorem variation (next : X → Direction → X) {c u : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x))
    (hu : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (fun r => u r x)
      (adjacent next u s x - c s x * u s x) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    u t x = jumpTerm next c (u 0) 0 t x + jump next c u t x := by
  have hd s (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun r => Real.exp (primitive c r x) * u r x)
        (Real.exp (primitive c s x) * adjacent next u s x) (Icc 0 t) s := by
    refine ((((hasDerivAt_primitive hc s x).exp).hasDerivWithinAt.mul (hu s hs.1 x)).mono
      Icc_subset_Ici_self).congr_deriv ?_
    ring
  have hI := integrable_of_continuousOn
    (integrand_continuousOn next hc (fun y s hs => (hu s hs y).continuousWithinAt) x) ht
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s hs => (hd s hs).continuousWithinAt) (fun s hs => (hd s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)) hI
  simp only [primitive, intervalIntegral.integral_same, Real.exp_zero, one_mul] at h
  simp only [jumpTerm, jump]
  rw [← mul_add]
  unfold primitive
  rw [h]
  rw [add_sub_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Free jump counts for the same adjacency and initial data as the time-ordered terms. -/
def freeTerm (next : X → Direction → X) (b : X → ℝ) : ℕ → X → ℝ
  | 0 => b
  | n + 1 => fun x => ∑ d, freeTerm next b n (next x d)

theorem jumpTerm_bounds (next : X → Direction → X) {c : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (hpos : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c s x)
    {b : X → ℝ} (hb : ∀ x, 0 ≤ b x) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    0 ≤ jumpTerm next c b n t x ∧
      jumpTerm next c b n t x ≤ freeTerm next b n x * (t ^ n / (n.factorial : ℝ)) := by
  induction n generalizing t x with
  | zero =>
    have hp : 0 ≤ primitive c t x := by
      simpa [primitive] using primitive_mono hc hpos le_rfl ht x
    simp only [jumpTerm, freeTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact ⟨mul_nonneg (Real.exp_pos _).le (hb x),
      mul_le_of_le_one_left (hb x) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))⟩
  | succ n ih =>
    rw [jumpTerm]
    have hn := jump_nonneg next c (jumpTerm next c b n) ht x
      (fun s hs y => (ih hs.1 y).1)
    refine ⟨hn, ?_⟩
    rw [← abs_of_nonneg hn, freeTerm, ← integral_factorial, ← intervalIntegral.integral_const_mul]
    apply abs_jump_le next hc hpos (fun y => (jumpTerm_continuous next hc b n y).continuousOn) ht x
      (by exact (continuous_const.mul ((continuous_id.pow n).div_const _)).intervalIntegrable _ _)
    intro s hs
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun d _ =>
      (abs_of_nonneg (ih hs.1 (next x d)).1).trans_le (ih hs.1 (next x d)).2

private theorem freeTerm_le (next : X → Direction → X) {b : X → ℝ}
    (hb : ∀ x, b x ≤ 1) (n : ℕ) (x : X) : freeTerm next b n x ≤ (8 : ℝ) ^ n := by
  induction n generalizing x with
  | zero => simpa [freeTerm] using hb x
  | succ n ih =>
    rw [freeTerm, pow_succ]
    calc
      _ ≤ ∑ _ : Direction, (8 : ℝ) ^ n := Finset.sum_le_sum fun d _ => ih (next x d)
      _ = _ := by simp [Direction, mul_comm]

private theorem jumpTerm_factorial_bound (next : X → Direction → X) {c : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (hpos : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c s x)
    {b : X → ℝ} (hb : ∀ x, b x ∈ Icc 0 1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    0 ≤ jumpTerm next c b n t x ∧
      jumpTerm next c b n t x ≤ (8 * t) ^ n / (n.factorial : ℝ) := by
  obtain ⟨hn, hle⟩ := jumpTerm_bounds next hc hpos (fun y => (hb y).1) n ht x
  refine ⟨hn, hle.trans ?_⟩
  rw [mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (freeTerm_le next (fun y => (hb y).2) n x) (by positivity)

private theorem jump_sum (next : X → Direction → X) {c : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (b : X → ℝ)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    jump next c (fun s y => ∑ k ∈ Finset.range n, jumpTerm next c b k s y) t x =
      ∑ k ∈ Finset.range n, jumpTerm next c b (k + 1) t x := by
  have he (s : ℝ) :
      adjacent next (fun r y => ∑ k ∈ Finset.range n, jumpTerm next c b k r y) s x =
        ∑ k ∈ Finset.range n, adjacent next (jumpTerm next c b k) s x :=
    Finset.sum_comm
  simp only [jumpTerm, jump, he, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  intro k _
  exact integrable_of_continuousOn (integrand_continuousOn next hc
    (fun y => (jumpTerm_continuous next hc b k y).continuousOn) x) ht

/-- Finite-order remainders are iterated Volterra integrals of the solution. -/
private theorem remainder_step (next : X → Direction → X) {c u : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x))
    (hu : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (fun r => u r x)
      (adjacent next u s x - c s x * u s x) (Ici 0) s)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    u t x - (∑ k ∈ Finset.range (n + 1), jumpTerm next c (u 0) k t x) =
      jump next c (fun s y => u s y - ∑ k ∈ Finset.range n, jumpTerm next c (u 0) k s y) t x := by
  rw [jump_sub next hc (fun y s hs => (hu s hs y).continuousWithinAt)
    (fun y => (continuous_finsetSum _ fun k _ => jumpTerm_continuous next hc (u 0) k y).continuousOn)
    ht x, jump_sum next hc (u 0) n ht x, Finset.sum_range_succ']
  linarith only [variation next hc hu ht x]

/-- An exponential spatial majorant controls the factorial remainder on a compact time interval. -/
private theorem remainder_bound (next : X → Direction → X) {c u : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (hpos : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c s x)
    (hu : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (fun r => u r x)
      (adjacent next u s x - c s x * u s x) (Ici 0) s)
    {T M B : ℝ} (hB : 0 ≤ B) (w : X → ℝ)
    (hw : ∀ x d, w (next x d) ≤ B * w x)
    (hM : ∀ s ∈ Icc 0 T, ∀ x, |u s x| ≤ M * w x) (hM₀ : 0 ≤ M)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : X) :
    |u t x - (∑ k ∈ Finset.range n, jumpTerm next c (u 0) k t x)| ≤
      M * w x * ((8 * B * t) ^ n / (n.factorial : ℝ)) := by
  induction n generalizing t x with
  | zero => simpa using hM t ht x
  | succ n ih =>
    rw [remainder_step next hc hu n ht.1 x]
    have hcont y : ContinuousOn
        (fun s => u s y - ∑ k ∈ Finset.range n, jumpTerm next c (u 0) k s y) (Ici 0) :=
      ContinuousOn.sub (fun s hs => (hu s hs y).continuousWithinAt)
        (continuous_finsetSum _ fun k _ => jumpTerm_continuous next hc (u 0) k y).continuousOn
    have he : M * w x * ((8 * B * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        (M * w x * (8 * B) ^ (n + 1)) * (t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      rw [mul_pow]
      ring
    rw [he, ← integral_factorial, ← intervalIntegral.integral_const_mul]
    apply abs_jump_le next hc hpos hcont ht.1 x
      ((continuous_const.mul ((continuous_id.pow n).div_const _)).intervalIntegrable _ _)
    intro s hs
    have hs₀ := hs.1
    calc
      _ ≤ ∑ _ : Direction, M * (B * w x) * ((8 * B * s) ^ n / (n.factorial : ℝ)) := by
        apply Finset.sum_le_sum
        intro d _
        exact (ih ⟨hs.1, hs.2.trans ht.2⟩ (next x d)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw x d) hM₀) (by positivity))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, show Fintype.card Direction = 8 by decide,
          nsmul_eq_mul, Nat.cast_ofNat, pow_succ (8 * B) n, mul_pow (8 * B) s, Pi.mul_apply, Pi.pow_apply, id_eq]
        ring

theorem jumpTerm_hasSum (next : X → Direction → X) {c u : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (hpos : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c s x)
    (hu : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (fun r => u r x)
      (adjacent next u s x - c s x * u s x) (Ici 0) s)
    (hb : ∀ x, u 0 x ∈ Icc 0 1)
    {t M B : ℝ} (ht : 0 ≤ t) (hM₀ : 0 ≤ M) (hB : 0 ≤ B) (w : X → ℝ)
    (hw : ∀ x d, w (next x d) ≤ B * w x)
    (hM : ∀ s ∈ Icc 0 t, ∀ x, |u s x| ≤ M * w x) (x : X) :
    HasSum (fun n => jumpTerm next c (u 0) n t x) (u t x) := by
  have hbnd n := jumpTerm_factorial_bound next hc hpos hb n ht x
  have hs := (Real.summable_pow_div_factorial (8 * t)).of_nonneg_of_le
    (fun n => (hbnd n).1) (fun n => (hbnd n).2)
  apply (hs.hasSum_iff_tendsto_nat).mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hzero := (Real.summable_pow_div_factorial (8 * B * t)).tendsto_atTop_zero.const_mul (M * w x)
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa only [mul_zero] using hzero)
  rw [dist_comm, Real.dist_eq]
  exact remainder_bound next hc hpos hu hB w hw hM hM₀ n ⟨ht, le_rfl⟩ x

theorem jumpTerm_tail (next : X → Direction → X) {c u : ℝ → X → ℝ}
    (hc : ∀ x, Continuous (fun s => c s x)) (hpos : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c s x)
    (hb : ∀ x, u 0 x ∈ Icc 0 1) {t : ℝ} (ht : 0 ≤ t) (x : X)
    (hs : HasSum (fun n => jumpTerm next c (u 0) n t x) (u t x))
    (r : ℕ) (hr : Summable (fun k : ℕ => if r ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0)) :
    |u t x - (∑ k ∈ Finset.range r, jumpTerm next c (u 0) k t x)| ≤ expTail t r := by
  let f (k : ℕ) := jumpTerm next c (u 0) k t x
  let g (k : ℕ) := if r ≤ k then f k else 0
  let p (k : ℕ) := if k < r then f k else 0
  have hn k : 0 ≤ f k := (jumpTerm_factorial_bound next hc hpos hb k ht x).1
  have hg₀ k : 0 ≤ g k := by unfold g; split <;> first | exact hn k | exact le_rfl
  have hg : Summable g := hs.summable.of_nonneg_of_le hg₀ (fun k => by
    unfold g
    split <;> first | exact hn k | exact le_rfl)
  have hp₀ k (hk : k ∉ Finset.range r) : p k = 0 := ite_eq_right (by simpa using hk)
  have hp : HasSum p (∑ k ∈ Finset.range r, p k) := hasSum_sum_of_ne_finset_zero hp₀
  have he : (fun k => p k + g k) = f := by
    funext k
    by_cases hk : k < r
    · simp [p, g, hk, not_le_of_gt hk]
    · simp [p, g, hk, le_of_not_gt hk]
  have hsum := hp.add hg.hasSum
  rw [he] at hsum
  have heq := hsum.unique hs
  have hsmall : (∑ k ∈ Finset.range r, p k) = ∑ k ∈ Finset.range r, f k :=
    Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
  rw [hsmall] at heq
  change |u t x - (∑ k ∈ Finset.range r, f k)| ≤ _
  rw [show u t x - (∑ k ∈ Finset.range r, f k) = ∑' k, g k by linarith only [heq],
    abs_of_nonneg (tsum_nonneg hg₀)]
  refine hg.tsum_le_tsum (fun k => ?_) hr
  by_cases hk : r ≤ k
  · simp only [g, hk, ite_true, f]
    exact (jumpTerm_factorial_bound next hc hpos hb k ht x).2
  · simp [g, hk]

end Phi44.Proofs.WalkComparison
