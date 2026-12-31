module

public import Phi44.Statements.S9.CriticalFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform comparison of critical-flow coordinates in paper lines 3095 and 3111–3114. -/

namespace Phi44.Proofs

open Filter
open scoped Topology

private theorem telescoping_abs {a : ℕ → ℝ} {K : ℝ} (h : ∀ i, |a (i + 1) - a i| ≤ K)
    (i j : ℕ) : |a i - a j| ≤ K * |(i : ℝ) - j| := by
  have ht (i d : ℕ) : |a (i + d) - a i| ≤ K * d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.cast_succ, mul_add, mul_one]
      calc
        _ = |(a ((i + d) + 1) - a (i + d)) + (a (i + d) - a i)| := by
          rw [Nat.add_succ]
          congr 1
          ring
        _ ≤ _ := (abs_add_le ..).trans (add_le_add (h (i + d)) ih)
          |>.trans_eq (add_comm _ _)
  rcases le_total j i with hji | hij
  · have hh := ht j (i - j)
    rw [Nat.add_sub_of_le hji, Nat.cast_sub hji] at hh
    rwa [abs_of_nonneg (show 0 ≤ (i : ℝ) - j from sub_nonneg.mpr (by exact_mod_cast hji))]
  · have hh := ht i (j - i)
    rw [Nat.add_sub_of_le hij, Nat.cast_sub hij, abs_sub_comm (a j)] at hh
    rwa [abs_sub_comm (i : ℝ), abs_of_nonneg (show 0 ≤ (j : ℝ) - i from sub_nonneg.mpr (by exact_mod_cast hij))]

private theorem flow_comparison_aux {b : ℕ} (hb : 3 ≤ b) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ K > (0 : ℝ), ∀ {g : ℝ}, 0 < g → g ≤ 1 → ∀ {u v : ℕ → ℝ},
      v 0 = 1 →
      (∀ m : ℕ, c / (g⁻¹ + m) ≤ u m ∧ u m ≤ C / (g⁻¹ + m) ∧ |v m - 1| ≤ 1 / 4) →
      (∀ m : ℕ,
        |u (m + 1) - (u m - betaStar b * u m ^ 2)| ≤
          C * (u m ^ 3 + ((b : ℝ) ^ m) ^ (-c) * u m ^ 2) ∧
        |v (m + 1) - v m * (1 + betaStar b * u m ^ 2 / (48 * Real.pi ^ 2))| ≤
          C * (u m ^ 3 + ((b : ℝ) ^ m) ^ (-c) * u m ^ 2)) →
      (∃ vInf : ℝ, Tendsto v atTop (𝓝 vInf) ∧
        ∀ m : ℕ, |(vInf - v m) / vInf - u m / (48 * Real.pi ^ 2)| ≤ C * u m ^ 2) →
      (∀ m : ℕ, |v m - 1| ≤ K * m * g ^ 2) ∧
      ∀ i m : ℕ, u i ≤ (1 + K * g * |(i : ℝ) - m|) * u m ∧
        |(v i)⁻¹ - (v m)⁻¹| ≤ K * (1 + |(i : ℝ) - m|) ^ 2 * u m ^ 2 := by
  let β := betaStar b
  let P := 48 * Real.pi ^ 2
  have hP : 0 < P := by dsimp [P]; positivity
  let R := C * (C + 1)
  let A := R + |β|
  let L := A * (2 * C / c)
  let J := R + (5 / 4) * |β| / P
  let K := 1 + J * C ^ 2 + C * L + 4 * (L * (1 + C * L) / P + C * ((1 + C * L) ^ 2 + 1))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro g hg hg₁ u v hv0 hsize hrec hInf
  have hD (m : ℕ) : 0 < g⁻¹ + (m : ℝ) := by positivity
  have hu (m : ℕ) : 0 < u m := (div_pos hc (hD m)).trans_le (hsize m).1
  have hug (m : ℕ) : u m ≤ C * g :=
    (hsize m).2.1.trans ((div_le_div_of_nonneg_left hC.le (inv_pos.mpr hg)
      (le_add_of_nonneg_right (Nat.cast_nonneg m))).trans_eq (by rw [div_inv_eq_mul]))
  have huC (m : ℕ) : u m ≤ C := (hug m).trans (mul_le_of_le_one_right hC.le hg₁)
  have hv (m : ℕ) : (3 / 4 : ℝ) ≤ v m ∧ v m ≤ 5 / 4 := by
    have hh := abs_le.mp (hsize m).2.2
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  have herror (m : ℕ) : C * (u m ^ 3 + ((b : ℝ) ^ m) ^ (-c) * u m ^ 2) ≤ R * u m ^ 2 := by
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hb'' := one_le_pow₀ hb' (n := m)
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos hb'' (neg_nonpos.mpr hc.le)
    have hh := add_le_add (mul_le_mul_of_nonneg_right (huC m) (sq_nonneg (u m)))
      (mul_le_mul_of_nonneg_right hpow (sq_nonneg (u m)))
    dsimp only [R]
    nlinarith only [mul_le_mul_of_nonneg_left hh hC.le]
  have hstep (m : ℕ) : |u (m + 1) - u m| ≤ A * u m ^ 2 := calc
    _ = |(u (m + 1) - (u m - β * u m ^ 2)) + (-β * u m ^ 2)| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add ((hrec m).1.trans (herror m))
      (by rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (u m))]))
      |>.trans_eq (by dsimp only [A]; ring)
  have hratio (m : ℕ) : u m ≤ (2 * C / c) * u (m + 1) := by
    have ha : 1 ≤ g⁻¹ := (one_le_inv₀ hg).mpr hg₁
    have hD' : g⁻¹ + ((m + 1 : ℕ) : ℝ) ≤ 2 * (g⁻¹ + (m : ℝ)) := by
      push_cast
      linarith only [ha, Nat.cast_nonneg (α := ℝ) m]
    calc
      _ ≤ C / (g⁻¹ + (m : ℝ)) := (hsize m).2.1
      _ = (2 * C / c) * (c / (2 * (g⁻¹ + (m : ℝ)))) := by field_simp [hc.ne', (hD m).ne']
      _ ≤ (2 * C / c) * (c / (g⁻¹ + ((m + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc.le (hD (m + 1)) hD') (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsize (m + 1)).1 (by positivity)
  have hinvStep (m : ℕ) : |(u (m + 1))⁻¹ - (u m)⁻¹| ≤ L := by
    rw [show (u (m + 1))⁻¹ - (u m)⁻¹ =
      (u m - u (m + 1)) / (u (m + 1) * u m) by field_simp [(hu m).ne', (hu (m + 1)).ne'],
      abs_div, abs_of_pos (mul_pos (hu (m + 1)) (hu m)), abs_sub_comm]
    apply (div_le_iff₀ (mul_pos (hu (m + 1)) (hu m))).mpr
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hratio m) hA) (hu m).le
    apply (hstep m).trans
    dsimp only [L]
    convert hh using 1 <;> ring
  have hvStep (m : ℕ) : |v (m + 1) - v m| ≤ J * u m ^ 2 := by
    have hh : |v m * (β * u m ^ 2 / P)| ≤ (5 / 4) * (|β| * u m ^ 2 / P) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (u m)), abs_of_pos hP,
        abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans (hv m).1)]
      exact mul_le_mul_of_nonneg_right (hv m).2 (by positivity)
    calc
      _ = |(v (m + 1) - v m * (1 + β * u m ^ 2 / P)) + (v m * (β * u m ^ 2 / P))| := by
        congr 1
        ring
      _ ≤ R * u m ^ 2 + (5 / 4) * (|β| * u m ^ 2 / P) :=
        (abs_add_le ..).trans (add_le_add ((hrec m).2.trans (herror m)) hh)
      _ = _ := by dsimp only [J]; ring
  constructor
  · intro m
    have hvStep' (i : ℕ) : |v (i + 1) - v i| ≤ J * (C * g) ^ 2 :=
      (hvStep i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu i).le (hug i) 2) hJ)
    have hh := telescoping_abs hvStep' m 0
    rw [hv0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at hh
    refine hh.trans ?_
    have hJK : J * C ^ 2 ≤ K := by
      have hB : 0 ≤ C * L + 4 * (L * (1 + C * L) / P + C * ((1 + C * L) ^ 2 + 1)) := by positivity
      dsimp only [K]
      linarith only [hB]
    nlinarith only [mul_le_mul_of_nonneg_right hJK (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg g))]
  intro i m
  let d := |(i : ℝ) - m|
  let S := 1 + C * L
  have hd : 0 ≤ d := abs_nonneg _
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hgi : |u i - u m| ≤ u i * u m * (L * d) := by
    have hh := telescoping_abs (a := fun j => (u j)⁻¹) hinvStep i m
    have he : u i - u m = u i * u m * ((u m)⁻¹ - (u i)⁻¹) := by field_simp [(hu i).ne', (hu m).ne']
    rw [he, abs_mul, abs_of_pos (mul_pos (hu i) (hu m)), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hh (mul_nonneg (hu i).le (hu m).le)
  have hr : u i ≤ (1 + C * L * g * d) * u m := by
    have h := (le_abs_self (u i - u m)).trans (hgi.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hug i) (hu m).le)
        (mul_nonneg hL hd)))
    nlinarith only [h]
  have hr' : u i ≤ S * (1 + d) * u m := by
    have hgd := mul_le_mul_of_nonneg_right hg₁ (mul_nonneg (mul_nonneg hC.le hL) hd)
    apply hr.trans (mul_le_mul_of_nonneg_right _ (hu m).le)
    dsimp only [S]
    nlinarith only [hgd, mul_nonneg (mul_nonneg hC.le hL) hd, hC.le, hL, hd]
  have hCL : C * L ≤ K := by
    have hB : 0 ≤ J * C ^ 2 + 4 * (L * (1 + C * L) / P + C * ((1 + C * L) ^ 2 + 1)) := by positivity
    dsimp only [K]
    linarith only [hB]
  refine ⟨hr.trans (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hg.le) hd) _) (hu m).le), ?_⟩
  obtain ⟨vInf, hvlim, ha⟩ := hInf
  have hInfl : (3 / 4 : ℝ) ≤ vInf := ge_of_tendsto hvlim (Eventually.of_forall fun j => (hv j).1)
  have hInfu : vInf ≤ 5 / 4 := le_of_tendsto' hvlim fun j => (hv j).2
  have hInf0 : 0 < vInf := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hInfl
  let w (j : ℕ) := (vInf - v j) / vInf - u j / P
  have hν (j : ℕ) : v j = vInf - vInf * (w j + u j / P) := by dsimp [w]; field_simp [hInf0.ne', hP.ne']; ring
  have hνdiff : |v i - v m| ≤ vInf * (C * (u i ^ 2 + u m ^ 2) + |u i - u m| / P) := by
    have he : v i - v m = vInf * ((w m - w i) + (u m - u i) / P) := by
      rw [hν i, hν m]
      ring
    rw [he, abs_mul, abs_of_pos hInf0]
    apply mul_le_mul_of_nonneg_left _ hInf0.le
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_of_pos hP, abs_sub_comm (u m)]
    apply add_le_add_left
    calc
      _ ≤ |w m| + |w i| := abs_sub _ _
      _ ≤ C * u m ^ 2 + C * u i ^ 2 := add_le_add (ha m) (ha i)
      _ = _ := by ring
  have hdiffU : |u i - u m| ≤ L * S * (1 + d) ^ 2 * u m ^ 2 := by
    refine hgi.trans ?_
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr' (hu m).le) (mul_nonneg hL hd)
    have hh' := mul_le_mul_of_nonneg_left (show d ≤ 1 + d by linarith) 
      (show 0 ≤ L * S * (1 + d) * u m ^ 2 by positivity)
    nlinarith only [hh, hh']
  have hsq := pow_le_pow_left₀ (hu i).le hr' 2
  have hfac : 1 ≤ (1 + d) ^ 2 := by nlinarith only [hd, sq_nonneg d]
  have hsum : C * (u i ^ 2 + u m ^ 2) + |u i - u m| / P ≤
      (L * S / P + C * (S ^ 2 + 1)) * (1 + d) ^ 2 * u m ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hfac (sq_nonneg (u m))
    have hadd := mul_le_mul_of_nonneg_left (add_le_add hsq h) hC.le
    have hdv := div_le_div_of_nonneg_right hdiffU hP.le
    rw [one_mul] at hadd
    exact (add_le_add hadd hdv).trans_eq (by ring)
  have hvpos (j : ℕ) : 0 < v j := (by norm_num : (0 : ℝ) < 3 / 4).trans_le (hv j).1
  have he : (v i)⁻¹ - (v m)⁻¹ = (v m - v i) / (v i * v m) := by field_simp [(hvpos i).ne', (hvpos m).ne']
  have hprod : (9 / 16 : ℝ) ≤ v i * v m := by
    have hh := mul_le_mul (hv i).1 (hv m).1 (by norm_num) (hvpos i).le
    linarith only [hh]
  rw [he, abs_div, abs_of_pos (mul_pos (hvpos i) (hvpos m)), abs_sub_comm (v m)]
  calc
    _ ≤ vInf * (C * (u i ^ 2 + u m ^ 2) + |u i - u m| / P) / (v i * v m) :=
      div_le_div_of_nonneg_right hνdiff (by positivity)
    _ ≤ 4 * (C * (u i ^ 2 + u m ^ 2) + |u i - u m| / P) := by
      apply (div_le_iff₀ (mul_pos (hvpos i) (hvpos m))).mpr
      have hh : vInf ≤ 4 * (v i * v m) := by linarith only [hInfu, hprod]
      have h := mul_le_mul_of_nonneg_right hh
        (show 0 ≤ C * (u i ^ 2 + u m ^ 2) + |u i - u m| / P by positivity)
      nlinarith only [h]
    _ ≤ 4 * ((L * S / P + C * (S ^ 2 + 1)) * (1 + d) ^ 2 * u m ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc]
      have hK' : 4 * (L * S / P + C * (S ^ 2 + 1)) ≤ K := by
        have hB : 0 ≤ J * C ^ 2 + C * L := by positivity
        dsimp only [K, S]
        linarith only [hB]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (sq_nonneg _)) (sq_nonneg _)

/-- The two comparison bounds used by the alias induction, with a coupling
independent slope in the bound on consecutive inverse couplings. -/
public theorem covariance_flow_comparison (h : CriticalFlow.Stmt) :
    TunedSetup.Eventually fun D => ∃ K > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g,
        (∀ m : ℕ, |T.critNu m - 1| ≤ K * m * g ^ 2) ∧
        ∀ i m : ℕ, T.critG i ≤ (1 + K * g * |(i : ℝ) - m|) * T.critG m ∧
          |(T.critNu i)⁻¹ - (T.critNu m)⁻¹| ≤ K * (1 + |(i : ℝ) - m|) ^ 2 * T.critG m ^ 2 := by
  unfold CriticalFlow.Stmt TunedSetup.Eventually at h
  unfold TunedSetup.Eventually
  filter_upwards [h] with kap hkap
  filter_upwards [hkap, eventually_ge_atTop (3 : ℕ)] with b hb h3
  intro bpos ho
  filter_upwards [hb bpos ho] with θ hθ
  intro Q Qpos hratio
  filter_upwards [hθ Q Qpos hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨c, hc, C, hC, hsmall⟩ := hK'
  obtain ⟨K, hK, hcomp⟩ := flow_comparison_aux h3 hc hC
  refine ⟨K, hK, ?_⟩
  have hg : Set.Ioo 0 (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)
  filter_upwards [hsmall, hg] with g hflow hg
  intro T
  have ht := hflow.2 T
  refine hcomp hg.1 hg.2.le ht.1 ht.2.2.1 ht.2.2.2.1 ?_
  obtain ⟨vInf, hlim, hest, _⟩ := ht.2.2.2.2.2.2.2
  exact ⟨vInf, hlim, hest⟩

end Phi44.Proofs
