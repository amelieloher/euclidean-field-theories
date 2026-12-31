module

public import YMFlow.M2.Proofs.MaxwellSymbol.Point
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.Torus.Torus03
import YMFlow.Lib.Misc.XU4

/-!
# x.maxwellsymbol (Step 3 of l.maxwell, 06:529-539)

`D_m = 𝓘_m - Σ_n 𝓘(· + 2πn)`: the series converges (`summable_Iflat`), `D_m` is `2π`-periodic off the
poles (Statement 4.11(o) and the `InDm` clause of l.km), and on `[-π,π]⁴ \ {0}` its derivatives of
order `i ≤ 5` are at most `C(1 + |k|^{2-i}) ≤ C'|k|⁻³`, uniformly in `m`. The derivatives come from
Cauchy's estimates on polydiscs (helper `Cauchy`), applied near zero to the singular part
`ȟ_2²(Ĝ^s_m)_{11} + ȟ_1²(Ĝ^s_m)_{22} - 𝓘` (at most `C|k|²` on polydiscs of radius `|k|/32`, helper
`Sing`) and to the regular part (bounded on polydiscs of a fixed radius, Statement 4.11(a)), and away
from zero to `D_m` itself (Statement 4.11(e)); helper `Point`. The periodisation is smooth with bounded
derivatives on `[-π,π]⁴` (helper `Per`). The statement M1 Maxwell is not used.
-/

public section

noncomputable section

open Metric Set Filter Topology

namespace YMFlow.M2.Proofs.MaxwellSymbol

open YMFlow YMFlow.M2.MaxwellSymbol

/-! ## Arithmetic of the bounds -/

private lemma zpow_le_eight {n E : ℝ} (hn : 0 < n) (h1 : n ≤ E) (h2 : E ≤ 2 * n) {i : ℕ}
    (hi : i ≤ 5) : n ^ ((2 : ℤ) - i) ≤ 8 * E ^ ((2 : ℤ) - i) := by
  have hE : 0 < E := hn.trans_le h1
  rcases le_or_gt i 2 with h | h
  · have e : (2 : ℤ) - i = ((2 - i : ℕ) : ℤ) := by omega
    rw [e, zpow_natCast, zpow_natCast]
    have := pow_le_pow_left₀ hn.le h1 (2 - i)
    have : 0 ≤ E ^ (2 - i) := by positivity
    linarith
  · have e : (2 : ℤ) - i = -((i - 2 : ℕ) : ℤ) := by omega
    rw [e, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hj : i - 2 ≤ 3 := by omega
    have h3 : E ^ (i - 2) ≤ 8 * n ^ (i - 2) := by
      calc E ^ (i - 2) ≤ (2 * n) ^ (i - 2) := pow_le_pow_left₀ hE.le h2 _
        _ = 2 ^ (i - 2) * n ^ (i - 2) := mul_pow _ _ _
        _ ≤ 2 ^ 3 * n ^ (i - 2) := by
            gcongr
            · norm_num
        _ = 8 * n ^ (i - 2) := by norm_num
    have hEj : 0 < E ^ (i - 2) := by positivity
    have hnj : 0 < n ^ (i - 2) := by positivity
    rw [show (n ^ (i - 2))⁻¹ = 1 / n ^ (i - 2) by rw [one_div],
      show 8 * (E ^ (i - 2))⁻¹ = 8 / E ^ (i - 2) by rw [div_eq_mul_inv],
      div_le_div_iff₀ hnj hEj]
    linarith

private lemma sing_term {n E K : ℝ} (hn : 0 < n) (h1 : n ≤ E) (h2 : E ≤ 2 * n) (hK : 0 ≤ K)
    {i : ℕ} (hi : i ≤ 5) :
    2 ^ (i * i) * (K * n ^ 2) / (n / 32) ^ i ≤ 2 ^ 25 * 32 ^ 5 * 8 * K * E ^ ((2 : ℤ) - i) := by
  have e : 2 ^ (i * i) * (K * n ^ 2) / (n / 32) ^ i =
      2 ^ (i * i) * 32 ^ i * K * n ^ ((2 : ℤ) - i) := by
    rw [zpow_sub₀ hn.ne', zpow_natCast, div_pow]
    field_simp
  rw [e]
  have a1 : (2 : ℝ) ^ (i * i) ≤ 2 ^ 25 := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have a2 : (32 : ℝ) ^ i ≤ 32 ^ 5 := pow_le_pow_right₀ (by norm_num) hi
  have a3 := zpow_le_eight hn h1 h2 hi
  have hz : 0 ≤ n ^ ((2 : ℤ) - i) := by positivity
  calc 2 ^ (i * i) * 32 ^ i * K * n ^ ((2 : ℤ) - i) ≤
      2 ^ 25 * 32 ^ 5 * K * n ^ ((2 : ℤ) - i) := by gcongr
    _ ≤ 2 ^ 25 * 32 ^ 5 * K * (8 * E ^ ((2 : ℤ) - i)) := by gcongr
    _ = 2 ^ 25 * 32 ^ 5 * 8 * K * E ^ ((2 : ℤ) - i) := by ring

private lemma reg_term {r rmin K : ℝ} (hr0 : 0 < rmin) (hr : rmin ≤ r) (hr1 : r ≤ 1) (hK : 0 ≤ K)
    {i : ℕ} (hi : i ≤ 5) : 2 ^ (i * i) * K / r ^ i ≤ 2 ^ 25 * K / rmin ^ 5 := by
  have a1 : (2 : ℝ) ^ (i * i) ≤ 2 ^ 25 := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have a2 : rmin ^ 5 ≤ r ^ i :=
    (pow_le_pow_of_le_one hr0.le (hr.trans hr1) hi).trans (pow_le_pow_left₀ hr0.le hr i)
  have hp : 0 < rmin ^ 5 := by positivity
  calc 2 ^ (i * i) * K / r ^ i ≤ 2 ^ 25 * K / r ^ i :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a1 hK)
          (pow_nonneg (hr0.le.trans hr) i)
    _ ≤ 2 ^ 25 * K / rmin ^ 5 := div_le_div_of_nonneg_left (by positivity) hp a2

private lemma one_add_le {E : ℝ} (hE : 0 < E) (hE2 : E ≤ 2 * Real.pi) {i : ℕ} (hi : i ≤ 5) :
    1 + E ^ ((2 : ℤ) - i) ≤ ((2 * Real.pi) ^ 3 + (2 * Real.pi) ^ 5) * E ^ (-3 : ℤ) := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have e1 : E ^ ((2 : ℤ) - i) = E ^ (5 - i) / E ^ 3 := by
    rw [show (2 : ℤ) - i = ((5 - i : ℕ) : ℤ) - (3 : ℕ) by omega, zpow_sub₀ hE.ne', zpow_natCast,
      zpow_natCast]
  have e2 : E ^ (-3 : ℤ) = 1 / E ^ 3 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [e1, e2]
  have h3 : 0 < E ^ 3 := by positivity
  rw [← mul_div_assoc, mul_one, le_div_iff₀ h3, add_mul, div_mul_cancel₀ _ h3.ne', one_mul]
  have b1 : E ^ 3 ≤ (2 * Real.pi) ^ 3 := pow_le_pow_left₀ hE.le hE2 3
  have b2 : E ^ (5 - i) ≤ (2 * Real.pi) ^ 5 :=
    (pow_le_pow_left₀ hE.le hE2 _).trans (pow_le_pow_right₀ hpi (by omega))
  linarith

/-! ## Periodicity -/

private lemma realK_shift (k : Dir → ℝ) (α : Dir) :
    realK (k + Pi.single α (2 * Real.pi)) = _root_.YMFlow.Analytic.shift2pi α (realK k) := by
  ext i
  simp only [realK, _root_.YMFlow.Analytic.shift2pi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  split_ifs <;> push_cast <;> ring

private lemma hcheck_shift (z : Dir → ℂ) (α i : Dir) :
    hcheck (_root_.YMFlow.Analytic.shift2pi α z) i ^ 2 = hcheck z i ^ 2 := by
  rw [hcheck_sq, hcheck_sq]
  simp only [_root_.YMFlow.Analytic.shift2pi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  split_ifs
  · rw [mul_one, Complex.cos_add_two_pi]
  · rw [mul_zero, add_zero]

/-! ## The statement -/

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.Maxwell.Stmt N ε K) →
    (_root_.YMFlow.Analytic.Stmt N ε K) → _root_.YMFlow.M2.MaxwellSymbol.Stmt N ε K := by
  intro N ε K hKm _ hA
  obtain ⟨-, hO, w₀, ρ, ν, C, hw0, -, -, -, -, -, hAD, he⟩ := hA
  set p := K.params with hp
  have hb : 1 ≤ p.b := le_trans (by norm_num) K.three_le_b
  set Cb := |C| with hCb
  have hC0 : 0 ≤ Cb := abs_nonneg C
  set ρ1 := 1 / (8 * (Cb + 1)) with hρ1def
  obtain ⟨hρ1, hρ14, h8⟩ := Lib.Misc.rho_facts Cb hC0
  obtain ⟨wa, hwa, -, hfar⟩ := he (ρ1 / 2) (by positivity) (by linarith)
  set CE := Cb * (ρ1 / 2)⁻¹ ^ 2 with hCE
  have H : AHyp p.b p.r Cb w₀ Cb ρ1 wa CE := by
    refine ⟨hb, hC0, hw0, hC0, hρ1, hρ14, h8, hwa, by positivity, fun m => ?_⟩
    obtain ⟨-, ha2, -, ha4, -, -, -, -, -, hb4, -⟩ := hAD m
    refine ⟨⟨hC0, fun z hz => ?_, fun z hz => ?_⟩, fun z hz => ⟨ha2 z hz, ?_⟩, fun z hz => ?_⟩
    · exact (hb4 z hz).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    · exact (hb4 z hz).2.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    · exact (ha4 z hz).trans (le_abs_self C)
    · exact ⟨(hfar m z hz).1,
        (hfar m z hz).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩
  -- the constants
  set K1 := 528 * Cb + 140
  set K2 := 16 * Cb + CR
  set K3 := 16 * CE + 6 * Real.exp 80 + CR
  set r0 := min w₀ (1 / 2)
  set r1 := min wa (ρ1 / 32)
  set rmin := min r0 r1
  have hr0 : 0 < r0 := lt_min hw0 (by norm_num)
  have hr1 : 0 < r1 := lt_min hwa (by positivity)
  have hrmin : 0 < rmin := lt_min hr0 hr1
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := add_nonneg (by positivity) CR_nonneg
  have hK3 : 0 ≤ K3 := add_nonneg (by positivity) CR_nonneg
  set A1 := 2 ^ 25 * 32 ^ 5 * 8 * K1
  set A2 := 2 ^ 25 * (K2 + K3) / rmin ^ 5
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  set C0 := A1 + A2
  have hmain : ∀ m : ℕ, ∀ k ∈ kbox, k ≠ 0 → ContDiffAt ℝ 5 (Dsym p m) k ∧
      ∀ i : ℕ, i ≤ 5 → ‖iteratedFDeriv ℝ i (Dsym p m) k‖ ≤ C0 * (1 + kEuc k ^ ((2 : ℤ) - i)) := by
    intro m k hk hk0
    have hn : 0 < ‖k‖ := norm_pos_iff.2 hk0
    obtain ⟨hE1, hE2⟩ := norm_le_kEuc k
    have hEk : 0 ≤ kEuc k := Real.sqrt_nonneg _
    rcases lt_or_ge ‖k‖ ρ1 with hkρ | hkρ
    · refine ⟨by exact_mod_cast (caseA H m hk hn hkρ 5).1, fun i hi => ?_⟩
      refine (caseA H m hk hn hkρ i).2.trans ?_
      have s1 := sing_term hn hE1 hE2 hK1 hi
      have s2 := reg_term (K := K2) hrmin (min_le_left r0 r1)
        ((min_le_right _ _).trans (by norm_num)) hK2 hi
      have s3 : 2 ^ 25 * K2 / rmin ^ 5 ≤ A2 :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hz : 0 ≤ kEuc k ^ ((2 : ℤ) - i) := zpow_nonneg hEk _
      have : A1 * kEuc k ^ ((2 : ℤ) - i) ≤ C0 * kEuc k ^ ((2 : ℤ) - i) := by
        gcongr
        linarith
      nlinarith
    · refine ⟨by exact_mod_cast (caseB H m hk hkρ 5).1, fun i hi => ?_⟩
      refine (caseB H m hk hkρ i).2.trans ?_
      have s2 := reg_term (K := K3) hrmin (min_le_right r0 r1)
        ((min_le_right _ _).trans (by linarith)) hK3 hi
      have s3 : 2 ^ 25 * K3 / rmin ^ 5 ≤ A2 :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hz : 0 ≤ kEuc k ^ ((2 : ℤ) - i) := zpow_nonneg hEk _
      nlinarith
  refine ⟨C0 * ((2 * Real.pi) ^ 3 + (2 * Real.pi) ^ 5) + C0 + 1, by positivity,
    fun k _ => summable_Iflat k, ?_, ?_⟩
  · intro m k α hk
    have hD := (hKm.2.1 m k hk)
    unfold Dsym
    rw [tsum_periodic, Isym_eq, Isym_eq, realK_shift]
    unfold IG
    rw [hcheck_shift, hcheck_shift, (hO m).2.2.2.2 α (realK k) hD]
  · intro m k hk hk0
    obtain ⟨hcd, hbd⟩ := hmain m k hk hk0
    refine ⟨hcd, fun i hi => ⟨?_, ?_⟩⟩
    · have hE : 0 < kEuc k := (norm_pos_iff.2 hk0).trans_le (norm_le_kEuc k).1
      have hE2 : kEuc k ≤ 2 * Real.pi := by
        refine (norm_le_kEuc k).2.trans ?_
        have : ‖k‖ ≤ Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun α => by
          rw [Real.norm_eq_abs]; exact Lib.Torus.kbox_abs hk α
        linarith
      have h1 := one_add_le hE hE2 hi
      have hC0 : 0 ≤ C0 := add_nonneg hA1 hA2
      have h3 : 0 ≤ kEuc k ^ (-3 : ℤ) := zpow_nonneg hE.le _
      calc ‖iteratedFDeriv ℝ i (Dsym K.params m) k‖ ≤ C0 * (1 + kEuc k ^ ((2 : ℤ) - i)) := hbd i hi
        _ ≤ C0 * (((2 * Real.pi) ^ 3 + (2 * Real.pi) ^ 5) * kEuc k ^ (-3 : ℤ)) := by gcongr
        _ ≤ (C0 * ((2 * Real.pi) ^ 3 + (2 * Real.pi) ^ 5) + C0 + 1) * kEuc k ^ (-3 : ℤ) := by
            nlinarith
    · have hC0 : 0 ≤ C0 := add_nonneg hA1 hA2
      have hz : 0 ≤ 1 + kEuc k ^ ((2 : ℤ) - i) :=
        add_nonneg zero_le_one (zpow_nonneg (Real.sqrt_nonneg _) _)
      have hp5 : 0 ≤ C0 * ((2 * Real.pi) ^ 3 + (2 * Real.pi) ^ 5) := by positivity
      calc ‖iteratedFDeriv ℝ i (Dsym K.params m) k‖ ≤ C0 * (1 + kEuc k ^ ((2 : ℤ) - i)) := hbd i hi
        _ ≤ (C0 * ((2 * Real.pi) ^ 3 + (2 * Real.pi) ^ 5) + C0 + 1) *
            (1 + kEuc k ^ ((2 : ℤ) - i)) := by gcongr; linarith

end YMFlow.M2.Proofs.MaxwellSymbol
