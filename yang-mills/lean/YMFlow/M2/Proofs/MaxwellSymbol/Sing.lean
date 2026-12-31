module

public import YMFlow.M2.Proofs.MaxwellSymbol.Entries
import YMFlow.Lib.Misc.Misc11

/-!
# The singular part near `k = 0` (Step 3 of l.maxwell, 06:529-533)

For real `k₀` with `0 < n = ‖k₀‖ < ϱ₁` and `z` in the polydisc `B(k₀, n/32)`: `n²/2 ≤ |q(z)| ≤ 5n²`,
`|𝒫_m(z)| ≥ n²/4` (Statement 4.11(b): `|𝒫_m - q| ≤ C‖z‖⁴`), and
`|ȟ_2²(Ĝ^s_m)_{11} + ȟ_1²(Ĝ^s_m)_{22} - 𝓘| ≤ (528C + 140)n²` (`|ℓ²t_{m,0} - 1| ≤ C‖z‖²`,
`ȟ_i² = z_i² + O(z_i⁴)`). Adapted from M1 Maxwell Step 3 (`abstract_bound`), there in one variable.
Also `‖k‖ ≤ |k| ≤ 2‖k‖` for the Euclidean norm `kEuc`.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology Matrix

namespace YMFlow.M2.Proofs.MaxwellSymbol

open YMFlow YMFlow.M2.MaxwellSymbol

/-! ## Euclidean and sup norms -/

theorem sq_le_sum_sq (k : Dir → ℝ) : ‖k‖ ^ 2 ≤ ∑ i, k i ^ 2 ∧ ∑ i, k i ^ 2 ≤ 4 * ‖k‖ ^ 2 := by
  have hS : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · have h : ‖k‖ ≤ Real.sqrt (∑ i, k i ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => k i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [Real.sq_sqrt hS] at this
  · have h : ∀ i, k i ^ 2 ≤ ‖k‖ ^ 2 := fun i => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm k i) 2
    calc ∑ i, k i ^ 2 ≤ ∑ _i : Dir, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
      _ = 4 * ‖k‖ ^ 2 := by simp

theorem norm_le_kEuc (k : Dir → ℝ) : ‖k‖ ≤ kEuc k ∧ kEuc k ≤ 2 * ‖k‖ := by
  obtain ⟨h1, h2⟩ := sq_le_sum_sq k
  unfold kEuc
  constructor
  · exact Real.le_sqrt_of_sq_le h1
  · rw [Real.sqrt_le_left (by positivity)]
    linarith

/-! ## The polydisc `B(k₀, n/32)` -/

section Disc

variable {k0 : Dir → ℝ} {z : Dir → ℂ}

private lemma coord_bounds (hz : z ∈ ball (realK k0) (‖k0‖ / 32)) (i : Dir) :
    ‖z i - (k0 i : ℂ)‖ < ‖k0‖ / 32 ∧ |k0 i| ≤ ‖k0‖ ∧ ‖z i‖ ≤ 33 / 32 * ‖k0‖ := by
  have h1 : ‖z i - (k0 i : ℂ)‖ < ‖k0‖ / 32 := ball_coord hz i
  have h2 : |k0 i| ≤ ‖k0‖ := norm_le_pi_norm k0 i
  refine ⟨h1, h2, ?_⟩
  have : ‖z i‖ ≤ ‖z i - (k0 i : ℂ)‖ + ‖(k0 i : ℂ)‖ := norm_le_norm_sub_add _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  linarith

theorem norm_disc_le (hz : z ∈ ball (realK k0) (‖k0‖ / 32)) : ‖z‖ ≤ 33 / 32 * ‖k0‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (coord_bounds hz i).2.2

private lemma pow_bounds {t n : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 33 / 32 * n) :
    t ^ 2 ≤ 3 / 2 * n ^ 2 ∧ t ^ 4 ≤ 2 * n ^ 4 := by
  have h2 : t ^ 2 ≤ (33 / 32 * n) ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have h4 : t ^ 4 ≤ (33 / 32 * n) ^ 4 := pow_le_pow_left₀ ht0 ht 4
  have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
  have hn4 : 0 ≤ n ^ 4 := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- `n²/2 ≤ |q(z)| ≤ 5n²` on the polydisc. -/
theorem q_bounds (hz : z ∈ ball (realK k0) (‖k0‖ / 32)) :
    ‖k0‖ ^ 2 / 2 ≤ ‖qform z‖ ∧ ‖qform z‖ ≤ 5 * ‖k0‖ ^ 2 := by
  set n := ‖k0‖
  have hn : 0 ≤ n := norm_nonneg _
  have hq0 : qform (realK k0) = ((∑ i, k0 i ^ 2 : ℝ) : ℂ) := by
    unfold qform realK; push_cast; rfl
  obtain ⟨hS1, hS2⟩ := sq_le_sum_sq k0
  have hnq0 : ‖qform (realK k0)‖ = ∑ i, k0 i ^ 2 := by
    rw [hq0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hd : ‖qform z - qform (realK k0)‖ ≤ n ^ 2 / 3 := by
    have e : qform z - qform (realK k0) = ∑ i, (z i - (k0 i : ℂ)) * (z i + (k0 i : ℂ)) := by
      unfold qform realK
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    have hterm : ∀ i, ‖(z i - (k0 i : ℂ)) * (z i + (k0 i : ℂ))‖ ≤ n / 32 * (65 / 32 * n) := by
      intro i
      obtain ⟨h1, h2, -⟩ := coord_bounds hz i
      rw [norm_mul]
      have h3 : ‖z i + (k0 i : ℂ)‖ ≤ 65 / 32 * n := by
        have : z i + (k0 i : ℂ) = (z i - (k0 i : ℂ)) + 2 * (k0 i : ℂ) := by ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs]
        linarith
      gcongr
    calc ‖∑ i, (z i - (k0 i : ℂ)) * (z i + (k0 i : ℂ))‖ ≤
        ∑ i, ‖(z i - (k0 i : ℂ)) * (z i + (k0 i : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Dir, n / 32 * (65 / 32 * n) := Finset.sum_le_sum fun i _ => hterm i
      _ ≤ n ^ 2 / 3 := by simp; nlinarith [sq_nonneg n]
  constructor
  · have := norm_sub_norm_le (qform (realK k0)) (qform z)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_norm_le (qform z) (qform (realK k0))
    linarith

/-- The hypotheses of Statement 4.11(b) used here. -/
def HypB (b r m : ℕ) (Cb : ℝ) : Prop :=
  0 ≤ Cb ∧
  (∀ z : Dir → ℂ, ‖z‖ < 1 → mnorm (ellC b m ^ 2 • tjz b r m 0 z - 1) ≤ Cb * ‖z‖ ^ 2) ∧
  ∀ z : Dir → ℂ, ‖z‖ < 1 → ‖Pm b m z - qform z‖ ≤ Cb * ‖z‖ ^ 4

private lemma abstract_bound {n Cb : ℝ} {P q N s0 : ℂ} (hn : 0 < n) (hn1 : n ≤ 1 / 4)
    (hC : 0 ≤ Cb) (hq1 : n ^ 2 / 2 ≤ ‖q‖) (hq2 : ‖q‖ ≤ 5 * n ^ 2) (hP1 : n ^ 2 / 4 ≤ ‖P‖)
    (hP2 : ‖P - q‖ ≤ 2 * Cb * n ^ 4) (hN : ‖N - s0‖ ≤ (12 * Cb + 2) * n ^ 4)
    (hs0 : ‖s0‖ ≤ 3 * n ^ 2) :
    ‖N / P - s0 / q * Complex.exp (-q)‖ ≤ (528 * Cb + 140) * n ^ 2 := by
  have hn2 : 0 < n ^ 2 := by positivity
  have hPpos : 0 < ‖P‖ := by linarith
  have hqpos : 0 < ‖q‖ := by linarith
  have hP0 : P ≠ 0 := norm_pos_iff.1 hPpos
  have hq0 : q ≠ 0 := norm_pos_iff.1 hqpos
  have hSQ : N / P - s0 / q = ((N - s0) * q - s0 * (P - q)) / (P * q) := by
    field_simp; ring
  have hSQb : ‖N / P - s0 / q‖ ≤ (528 * Cb + 80) * n ^ 2 := by
    rw [hSQ, norm_div, norm_mul, div_le_iff₀ (mul_pos hPpos hqpos)]
    have hA : ‖(N - s0) * q - s0 * (P - q)‖ ≤ (12 * Cb + 2) * n ^ 4 * (5 * n ^ 2) +
        3 * n ^ 2 * (2 * Cb * n ^ 4) := by
      calc ‖(N - s0) * q - s0 * (P - q)‖ ≤ ‖(N - s0) * q‖ + ‖s0 * (P - q)‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_mul, norm_mul]; gcongr
    have hPq : n ^ 2 / 4 * (n ^ 2 / 2) ≤ ‖P‖ * ‖q‖ := by gcongr
    calc ‖(N - s0) * q - s0 * (P - q)‖ ≤ (12 * Cb + 2) * n ^ 4 * (5 * n ^ 2) +
        3 * n ^ 2 * (2 * Cb * n ^ 4) := hA
      _ = (528 * Cb + 80) * n ^ 2 * (n ^ 2 / 4 * (n ^ 2 / 2)) := by ring
      _ ≤ (528 * Cb + 80) * n ^ 2 * (‖P‖ * ‖q‖) := by gcongr
  have hQb : ‖s0 / q‖ ≤ 6 := by
    rw [norm_div, div_le_iff₀ hqpos]
    nlinarith
  have hqle : ‖-q‖ ≤ 1 := by
    rw [norm_neg]
    have : n ^ 2 ≤ 1 / 16 := by nlinarith
    linarith
  have hMQ : ‖s0 / q * Complex.exp (-q) - s0 / q‖ ≤ 60 * n ^ 2 := by
    rw [show s0 / q * Complex.exp (-q) - s0 / q = s0 / q * (Complex.exp (-q) - 1) by ring,
      norm_mul]
    have h1 := Complex.norm_exp_sub_one_le hqle
    rw [norm_neg] at h1
    calc ‖s0 / q‖ * ‖Complex.exp (-q) - 1‖ ≤ 6 * (2 * (5 * n ^ 2)) := by
          gcongr; linarith
      _ = 60 * n ^ 2 := by ring
  calc ‖N / P - s0 / q * Complex.exp (-q)‖
      = ‖(N / P - s0 / q) - (s0 / q * Complex.exp (-q) - s0 / q)‖ := by ring_nf
    _ ≤ ‖N / P - s0 / q‖ + ‖s0 / q * Complex.exp (-q) - s0 / q‖ := norm_sub_le _ _
    _ ≤ (528 * Cb + 80) * n ^ 2 + 60 * n ^ 2 := add_le_add hSQb hMQ
    _ = (528 * Cb + 140) * n ^ 2 := by ring

variable {b r m : ℕ} {Cb ρ1 : ℝ}

private lemma N_close (H : HypB b r m Cb) (hn1 : ‖k0‖ ≤ 1 / 4)
    (hz : z ∈ ball (realK k0) (‖k0‖ / 32)) :
    ‖(hcheck z 1 ^ 2 * (ellC b m ^ 2 • tjz b r m 0 z) 0 0 +
        hcheck z 0 ^ 2 * (ellC b m ^ 2 • tjz b r m 0 z) 1 1) - (z 0 ^ 2 + z 1 ^ 2)‖ ≤
      (12 * Cb + 2) * ‖k0‖ ^ 4 ∧ ‖z 0 ^ 2 + z 1 ^ 2‖ ≤ 3 * ‖k0‖ ^ 2 := by
  obtain ⟨hC, hL, -⟩ := H
  set n := ‖k0‖
  have hn : 0 ≤ n := norm_nonneg _
  have hzn := norm_disc_le hz
  have hz1 : ‖z‖ < 1 := by linarith
  obtain ⟨hz2, hz4⟩ := pow_bounds (norm_nonneg z) hzn
  have hLi : ∀ i, ‖(ellC b m ^ 2 • tjz b r m 0 z) i i - 1‖ ≤ 2 * Cb * n ^ 2 := by
    intro i
    have h1 := Lib.Misc.norm_entry_le_mnorm (ellC b m ^ 2 • tjz b r m 0 z - 1) i i
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h1
    refine h1.trans ((hL _ hz1).trans ?_)
    nlinarith
  have hzi : ∀ i, ‖z i‖ ≤ 1 ∧ ‖z i‖ ^ 2 ≤ 3 / 2 * n ^ 2 ∧ ‖z i‖ ^ 4 ≤ 2 * n ^ 4 := fun i => by
    have h := (coord_bounds hz i).2.2
    exact ⟨by linarith, pow_bounds (norm_nonneg _) h⟩
  have ha : ∀ i, ‖hcheck z i ^ 2‖ ≤ 3 * n ^ 2 := fun i => by
    have := (hcheck_sq_close z i (hzi i).1).2
    linarith [(hzi i).2.1]
  have hd : ∀ i, ‖hcheck z i ^ 2 - z i ^ 2‖ ≤ n ^ 4 := fun i => by
    have := (hcheck_sq_close z i (hzi i).1).1
    have h4 : 0 ≤ n ^ 4 := by positivity
    linarith [(hzi i).2.2]
  set L := ellC b m ^ 2 • tjz b r m 0 z
  constructor
  · rw [show hcheck z 1 ^ 2 * L 0 0 + hcheck z 0 ^ 2 * L 1 1 - (z 0 ^ 2 + z 1 ^ 2) =
      hcheck z 1 ^ 2 * (L 0 0 - 1) + hcheck z 0 ^ 2 * (L 1 1 - 1) + (hcheck z 1 ^ 2 - z 1 ^ 2) +
        (hcheck z 0 ^ 2 - z 0 ^ 2) by ring]
    calc _ ≤ ‖hcheck z 1 ^ 2 * (L 0 0 - 1)‖ + ‖hcheck z 0 ^ 2 * (L 1 1 - 1)‖ +
          ‖hcheck z 1 ^ 2 - z 1 ^ 2‖ + ‖hcheck z 0 ^ 2 - z 0 ^ 2‖ := norm_add₄_le
      _ ≤ 3 * n ^ 2 * (2 * Cb * n ^ 2) + 3 * n ^ 2 * (2 * Cb * n ^ 2) + n ^ 4 + n ^ 4 := by
          rw [norm_mul, norm_mul]
          gcongr
          · exact ha 1
          · exact hLi 0
          · exact ha 0
          · exact hLi 1
          · exact hd 1
          · exact hd 0
      _ = (12 * Cb + 2) * n ^ 4 := by ring
  · calc ‖z 0 ^ 2 + z 1 ^ 2‖ ≤ ‖z 0 ^ 2‖ + ‖z 1 ^ 2‖ := norm_add_le _ _
      _ ≤ 3 / 2 * n ^ 2 + 3 / 2 * n ^ 2 := by
          rw [norm_pow, norm_pow]
          exact add_le_add (hzi 0).2.1 (hzi 1).2.1
      _ = 3 * n ^ 2 := by ring

/-- **The singular estimate**: on `B(k₀, ‖k₀‖/32)`, `D_0 ≠ 0`, `q ≠ 0` and
`|IGs - 𝓘| ≤ (528C + 140)‖k₀‖²`. -/
theorem sing_bound (H : HypB b r m Cb) (hb : 1 ≤ b) (hρ1 : ρ1 ≤ 1 / 4)
    (h8 : 8 * Cb * ρ1 ^ 2 ≤ 1) (hk0 : 0 < ‖k0‖) (hk : ‖k0‖ < ρ1)
    (hz : z ∈ ball (realK k0) (‖k0‖ / 32)) :
    Dz b m 0 z ≠ 0 ∧ qform z ≠ 0 ∧ ‖IGs b r m z - Iq z‖ ≤ (528 * Cb + 140) * ‖k0‖ ^ 2 := by
  have hC : 0 ≤ Cb := H.1
  set n := ‖k0‖ with hn_def
  have hn1 : n ≤ 1 / 4 := by linarith
  obtain ⟨hq1, hq2⟩ := q_bounds hz
  have hzn := norm_disc_le hz
  have hz1 : ‖z‖ < 1 := by linarith
  have hP2 : ‖Pm b m z - qform z‖ ≤ 2 * Cb * n ^ 4 := by
    refine (H.2.2 z hz1).trans ?_
    have := (pow_bounds (norm_nonneg z) hzn).2
    nlinarith
  have hP1 : n ^ 2 / 4 ≤ ‖Pm b m z‖ := by
    have h2 : 2 * Cb * n ^ 4 ≤ n ^ 2 / 4 := by
      have : n ^ 2 ≤ ρ1 ^ 2 := pow_le_pow_left₀ hk0.le hk.le 2
      have h5 : Cb * n ^ 2 ≤ Cb * ρ1 ^ 2 := mul_le_mul_of_nonneg_left this hC
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg n)
      nlinarith [sq_nonneg n]
    have := norm_sub_norm_le (qform z) (Pm b m z)
    rw [norm_sub_rev] at this
    linarith
  have hPpos : 0 < ‖Pm b m z‖ := lt_of_lt_of_le (by positivity) hP1
  have hPne : Pm b m z ≠ 0 := norm_pos_iff.1 hPpos
  have hell : ellC b m ≠ 0 := by
    unfold ellC
    exact Nat.cast_ne_zero.2 (pow_pos (by omega : 0 < b) m).ne'
  have hDz : Dz b m 0 z ≠ 0 := by
    intro h
    exact hPne (by unfold Pm; rw [h, mul_zero])
  have hq0 : qform z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hq1)
  refine ⟨hDz, hq0, ?_⟩
  obtain ⟨hN, hs0⟩ := N_close H hn1 hz
  have hS : IGs b r m z = (hcheck z 1 ^ 2 * (ellC b m ^ 2 • tjz b r m 0 z) 0 0 +
      hcheck z 0 ^ 2 * (ellC b m ^ 2 • tjz b r m 0 z) 1 1) / Pm b m z := by
    unfold IGs Pm
    simp only [Gsing_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
  have hI : Iq z = (z 0 ^ 2 + z 1 ^ 2) / qform z * Complex.exp (-qform z) := rfl
  rw [hS, hI]
  exact abstract_bound hk0 hn1 hC hq1 hq2 hP1 hP2 hN hs0

end Disc

end YMFlow.M2.Proofs.MaxwellSymbol
