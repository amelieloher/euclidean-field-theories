module

public import SigmaModel.Proofs.Spin.Accumulation.Weights
public import SigmaModel.Proofs.Spin.Accumulation.Depth
public import SigmaModel.Proofs.Spin.Grouped.Scales

/-! Uniform budgets for L3747, L3755, L3767 and L3779. -/

public section

namespace SigmaModel.SpinAccumulation

open SpinMeanProof SpinPredictionBounds Real

noncomputable section

/-- Stiffness spacing and comparison on the longer prefix. -/
structure PrefixScales (n L j m : ℕ) (b B : ℕ → ℝ) (β M₀ : ℝ) : Prop where
  depth : j ≤ m
  mean : MeanScales n L m b B
  half : B j/2 ≤ B m
  initial : B 0 = β
  close : ∀ i ≤ m, |b i-B i| ≤ M₀
  remaining : ∀ i ≤ m, IsRemaining n β ((L:ℝ)^i) (B i)

variable {n L j m : ℕ} {b B : ℕ → ℝ} {β M₀ : ℝ}

theorem PrefixScales.base_pos (s : PrefixScales n L j m b B β M₀) (hn : 3 ≤ n)
    (hL : 2 ≤ L) : 0 < B j :=
  zero_lt_one.trans_le (s.mean.terminal.trans (s.mean.B_large hn hL s.depth))

theorem PrefixScales.bi (s : PrefixScales n L j m b B β M₀) (hn : 3 ≤ n)
    (hL : 2 ≤ L) {i : ℕ} (hi : i ≤ m) : B j/4 ≤ b i := by
  linarith [s.half, s.mean.B_large hn hL hi, (s.mean.compare i hi).1]

theorem PrefixScales.spacing (s : PrefixScales n L j m b B β M₀) (hn : 3 ≤ n)
    (hL : 2 ≤ L) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ m) :
    stiffGamma n L*(k-i : ℕ) ≤ B i-B k ∧
      B i-B k ≤ 2*stiffGamma n L*(k-i : ℕ) :=
  remaining_spacing hn hL (s.remaining i (hik.trans hk)) (s.remaining k hk) hik
    (s.mean.terminal.trans (s.mean.B_large hn hL hk))

theorem PrefixScales.anti (s : PrefixScales n L j m b B β M₀) (hn : 3 ≤ n)
    (hL : 2 ≤ L) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ m) : B k ≤ B i := by
  exact remaining_anti hn hL (s.remaining i (hik.trans hk)) (s.remaining k hk) hik

/-- The baseline weight from L3747. -/
@[expose] def baseline (n : ℕ) (B : ℕ → ℝ) (j i : ℕ) : ℝ := (B i/B j)^spinNu n 1

theorem baseline_pos (s : PrefixScales n L j m b B β M₀) (hn : 3 ≤ n)
    (hL : 2 ≤ L) {i : ℕ} (hi : i ≤ m) : 0 < baseline n B j i :=
  rpow_pos_of_pos (div_pos (zero_lt_one.trans_le
    (s.mean.terminal.trans (s.mean.B_large hn hL hi))) (s.base_pos hn hL)) _

theorem baseline_anti (s : PrefixScales n L j m b B β M₀) (hn : 3 ≤ n)
    (hL : 2 ≤ L) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ m) :
    baseline n B j k ≤ baseline n B j i := by
  unfold baseline
  exact rpow_le_rpow (by positivity [s.base_pos hn hL,
    (s.mean.terminal.trans (s.mean.B_large hn hL hk))])
    (div_le_div_of_nonneg_right (s.anti hn hL hik hk) (s.base_pos hn hL).le)
    (spinNu_nonneg hn)

theorem baseline_high (s : PrefixScales n L j m b B β M₀) (hn : 3 ≤ n)
    (hL : 2 ≤ L) {i : ℕ} (hi : i ≤ m) (hj : j ≤ i) : baseline n B j i ≤ 1 := by
  have h := baseline_anti s hn hL hj hi
  unfold baseline at h
  rw [div_self (s.base_pos hn hL).ne',one_rpow] at h
  exact h

theorem baseline_low (s : PrefixScales n L j m b B β M₀) (hn : 3 ≤ n)
    (hL : 2 ≤ L) {i : ℕ} (hi : i ≤ j) :
    baseline n B j i ≤ (1+2*stiffGamma n L)^spinNu n 1 *
      (1+(j-i : ℕ):ℝ)^spinNu n 1 := by
  have hB := s.base_pos hn hL
  have hγ := gamma_pos hn hL
  have hB₁ := s.mean.terminal.trans (s.mean.B_large hn hL s.depth)
  have hsp := (s.spacing hn hL hi s.depth).2
  have hr : B i / B j ≤ (1+2*stiffGamma n L)*(1+(j-i : ℕ)) := by
    apply (div_le_iff₀ hB).mpr
    nlinarith only [hsp, hB₁, mul_nonneg (sub_nonneg.mpr hB₁)
      (show 0 ≤ 2*stiffGamma n L*(j-i : ℕ) by positivity),
      mul_nonneg hB.le (show 0 ≤ 2*stiffGamma n L+(j-i : ℕ) by positivity)]
  rw [← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow (div_nonneg (hB.le.trans (s.anti hn hL hi s.depth)) hB.le)
    hr (spinNu_nonneg hn)

theorem baseline_sum {M : ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hM : 2*spinNu n 1+6 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b B : ℕ → ℝ) (β M₀ : ℝ) (j m : ℕ),
      PrefixScales n L j m b B β M₀ →
      (∑ i ∈ Finset.range m, baseline n B j i^2*(b i)^(-M)) ≤ K/(B j)^2 := by
  have hν := spinNu_nonneg (l := 1) hn
  obtain ⟨K,hK,H⟩ := SpinErrorSum.proof (stiffGamma n L) (1/2) (2*spinNu n 1) M
    (gamma_pos hn hL) (by norm_num) (by positivity) (by linarith)
  refine ⟨32*K,by positivity,?_⟩
  intro b B β M₀ j m s
  have hB := s.base_pos hn hL
  have hBm : 0 < B m := zero_lt_one.trans_le s.mean.terminal
  have hb i (hi : i < m) : 0 < b i := s.mean.b_pos hi.le
  have ht (i : ℕ) (hi : i < m) :
      baseline n B j i^2 ≤ (B i/B m)^(2*spinNu n 1) := by
    have hBi := hBm.trans_le (s.mean.B_large hn hL hi.le)
    have he : baseline n B j i^2 = (B i/B j)^(2*spinNu n 1) := by
      unfold baseline
      rw [← rpow_natCast,← rpow_mul (by positivity)]
      push_cast
      congr 1
      ring
    rw [he]
    exact rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hBi.le hBm (s.anti hn hL s.depth le_rfl)) (by positivity)
  have hsum := H B b 0 m (Nat.zero_le _) s.mean.terminal
    (fun i hi => ⟨s.mean.lower i hi, by linarith [(s.mean.compare i hi).1]⟩)
  rw [Finset.sum_Ico_eq_sum_range] at hsum
  simp only [Nat.sub_zero,Nat.zero_add] at hsum
  calc
    _ ≤ ∑ i ∈ Finset.range m, (B i/B m)^(2*spinNu n 1)*(b i)^(-M) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (ht i (Finset.mem_range.mp hi)) (rpow_nonneg (hb i (Finset.mem_range.mp hi)).le _)
    _ ≤ K*(B m)^(1-M) := hsum
    _ ≤ K*(B m)^(-(2:ℝ)) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le s.mean.terminal (by linarith)) hK.le
    _ ≤ _ := by
      rw [rpow_neg hBm.le,rpow_two,← one_div]
      have hq : (B j)^2 ≤ 4*(B m)^2 := by nlinarith [s.half,hB.le,hBm.le]
      have hd : (1:ℝ)/(B m)^2 ≤ 4/(B j)^2 :=
        (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
      have hh := mul_le_mul_of_nonneg_left hd hK.le
      calc
        _ ≤ K*(4/(B j)^2) := hh
        _ ≤ _ := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Weight and coefficient estimates at each level, relative to the original
scale, including the upper range. -/
structure WeightBudget (n j m : ℕ) (b B : ℕ → ℝ)
    (w : ℕ → Lattice → ℝ) (A K : ℝ) : Prop where
  value : ∀ i ≤ m, ∀ x, |w i x| ≤ 2*baseline n B j i
  difference : ∀ i ≤ m, ∀ x, |w i x-baseline n B j i| ≤
    2*A*baseline n B j i/B j
  pair : ∀ i ≤ m, ∀ x y, |w i x*w i y/b i-1/B j| ≤
    (K*baseline n B j i^2+K*(1+(j-i : ℕ)+(i-j : ℕ)))/(B j)^2
  base : ∀ i ≤ m, |baseline n B j i^2/b i-1/B j| ≤
    (K*baseline n B j i^2+K*(1+(j-i : ℕ)+(i-j : ℕ)))/(B j)^2

theorem weight_budget {g : ℕ → StepGrid} {D : SpinPredictionData n 1 g b 0}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {d : ℕ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (s : PrefixScales n L j m b B β M₀)
    (hA : 0 ≤ A) (hM : 0 ≤ M₀) (hlarge : 2*A ≤ B m)
    (ht : SpinPredictionTests C B m A d D) :
    WeightBudget n j m b B (fun i x => D.amplitude i x/spinAmplitude n 1 β (B j))
      A (24*A+8*M₀+2*stiffGamma n L) := by
  have hB := s.base_pos hn hL
  have hBm : 0 < B m := zero_lt_one.trans_le s.mean.terminal
  have hβ : 0 < β := by rw [← s.initial]; exact hBm.trans_le (s.mean.B_large hn hL (by omega))
  have hγ := gamma_pos hn hL
  have hν := nu_range hn
  have hbudget (i : ℕ) (hi : i ≤ m) (x y : Lattice) :
      let t := baseline n B j i
      let w := fun x => D.amplitude i x/spinAmplitude n 1 β (B j)
      |w x| ≤ 2*t ∧ |w x-t| ≤ 2*A*t/B j ∧
      |w x*w y/b i-1/B j| ≤
        ((24*A+8*M₀)*t^2+2*stiffGamma n L*((j-i : ℕ)+(i-j : ℕ)))/(B j)^2 ∧
      |t^2/b i-1/B j| ≤
        ((24*A+8*M₀)*t^2+2*stiffGamma n L*((j-i : ℕ)+(i-j : ℕ)))/(B j)^2 := by
    intro t w
    have hBi := hBm.trans_le (s.mean.B_large hn hL hi)
    have hBi' : B j/2 ≤ B i := s.half.trans (s.mean.B_large hn hL hi)
    have htpos := baseline_pos s hn hL hi
    let v := fun x => D.amplitude i x/spinAmplitude n 1 β (B i)
    have hw (x : Lattice) : w x = t*v x := by
      have h := amplitude_ratio (n := n) hβ hB hBi
      change _ = (B i/B j)^spinNu n 1 * _
      rw [← h]
      have ha : 0 < spinAmplitude n 1 β (B i) := rpow_pos_of_pos (by positivity) _
      dsimp [w,v]
      field_simp
    have hv (x : Lattice) : |v x-1| ≤ A/B i := by
      have h := (ht i (by omega) x).2.2.2.2.2.1
      simpa only [s.initial,Nat.zero_add] using h
    have hvv := weight_arithmetic hB hBi (s.mean.compare i hi).1 hA hM
      (hlarge.trans (s.mean.B_large hn hL hi)) (s.close i hi) hν.1 hν.2 (hv x) (hv y)
    change |t*v x| ≤ _ ∧ _ at hvv
    have hgap : |B i-B j| ≤ 2*stiffGamma n L*((j-i : ℕ)+(i-j : ℕ)) := by
      by_cases hj : i ≤ j
      · rw [abs_of_nonneg (sub_nonneg.mpr (s.anti hn hL hj s.depth)),
          Nat.sub_eq_zero_of_le hj,Nat.cast_zero,add_zero]
        exact (s.spacing hn hL hj s.depth).2
      · have hj' : j ≤ i := by omega
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (s.anti hn hL hj' hi)),
          Nat.sub_eq_zero_of_le hj',Nat.cast_zero,zero_add]
        exact (s.spacing hn hL hj' hi).2
    have hrec : 1/B i ≤ 2/B j :=
      (div_le_div_iff₀ hBi hB).2 (by linarith)
    have hrec2 : 1/(B i)^2 ≤ 4/(B j)^2 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2
        (by nlinarith [hBi'])
    have hdifference := hvv.2.1.trans (show t*A/B i ≤ 2*A*t/B j by
      calc
        _ = t*A*(1/B i) := by ring
        _ ≤ t*A*(2/B j) := mul_le_mul_of_nonneg_left hrec (by positivity)
        _ = _ := by ring)
    have hcoef (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 6*A+2*M₀) :
        t^2*z/(B i)^2+|B i-B j|/(B j)^2 ≤
        ((24*A+8*M₀)*t^2+2*stiffGamma n L*((j-i : ℕ)+(i-j : ℕ)))/(B j)^2 := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hz' (sq_nonneg t)) hrec2
        (by positivity) (by positivity)
      have h' := div_le_div_of_nonneg_right hgap (sq_nonneg (B j))
      calc
        _ = t^2*z*(1/(B i)^2)+|B i-B j|/(B j)^2 := by ring
        _ ≤ _ := (add_le_add h h').trans_eq (by ring)
    rw [hw x,hw y]
    exact ⟨hvv.1,hdifference,hvv.2.2.1.trans (hcoef _ (by positivity) le_rfl),
      hvv.2.2.2.trans (hcoef _ (by positivity) (by linarith))⟩
  refine ⟨fun i hi x => (hbudget i hi x x).1,fun i hi x => (hbudget i hi x x).2.1,
    fun i hi x y => (hbudget i hi x y).2.2.1.trans ?_,
    fun i hi => (hbudget i hi 0 0).2.2.2.trans ?_⟩ <;>
    apply div_le_div_of_nonneg_right _ (sq_nonneg (B j)) <;>
    nlinarith [sq_nonneg (baseline n B j i),
      mul_nonneg hγ.le (sq_nonneg (baseline n B j i)),
      mul_nonneg (show 0 ≤ 24*A+8*M₀ by positivity)
        (show 0 ≤ ((j-i : ℕ):ℝ)+(i-j : ℕ) by positivity)]

end

end SigmaModel.SpinAccumulation

