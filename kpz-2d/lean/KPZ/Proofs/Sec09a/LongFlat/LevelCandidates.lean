module

public import KPZ.Proofs.Sec09a.LongFlat.ObservationScales
public import KPZ.Proofs.Sec09a.LongFlat.Passages
public import KPZ.Proofs.Sec09a.LongFlat.PassageLengths
import KPZ.Proofs.Sec09a.LongFlat.GrowthMax
import KPZ.Proofs.Sec09a.LongFlat.DoublingPassage
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The level clauses for a retained passage

The choices of `s, a, b, ℓ` and the checks of clauses (1)–(3) in
Step 5 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

/-- The common cap (M=lfloor r T^{0.99}
floor) on the first-passage times. -/
@[expose] noncomputable def passageCap (r T : ℕ) : ℕ := ⌊(r : ℝ) * (T : ℝ) ^ (0.99 : ℝ)⌋₊

/-- Height threshold (b_i=16^i h). -/
@[expose] noncomputable def passageHeight (h : ℝ) (i : ℕ) : ℝ := 16 ^ i * h

/-- The first-passage sequence in Step 3. -/
@[expose] noncomputable def levelPassages {Ω : Type} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (r T : ℕ) (h : ℝ) (i : ℕ) : ℕ :=
  cappedPassage (fun j => hatGrowthSize η d v P ξ j) (passageCap r T) (passageHeight h i)

theorem levelPassages_mono {Ω : Type} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (r T : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    Monotone (levelPassages η d v P ξ r T h) := by
  intro i j hij
  exact cappedPassage_mono _ _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hij) hh)

theorem passageCap_le_time {r T : ℕ} (hT : 1 ≤ T) : passageCap r T ≤ r * T := by
  apply (Nat.cast_le (α := ℝ)).1
  refine (Nat.floor_le (by positivity)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le (by exact_mod_cast hT) (by norm_num))
    (Nat.cast_nonneg _)

private theorem log_thirty_two_le : Real.log 32 ≤ 4 := by
  have hp : (32 : ℝ) ≤ Real.exp 4 := by
    rw [show Real.exp 4 = Real.exp 1 ^ (4 : ℕ) by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 4]
    exact (by norm_num : (32 : ℝ) ≤ (5 / 2) ^ (4 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4)
  exact (Real.log_le_log (by norm_num) hp).trans_eq (Real.log_exp _)

/-- A retained, uncapped passage defines a level satisfying clauses (1)–(3). -/
theorem levelBaseOfRetainedPassage
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {η : Mollifier} {d v : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} {Cw ε δ h H : ℝ} {T r i₀ i : ℕ}
    (hw : TwoSidedWindow Cw d v) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 4 ≤ T)
    (hobs : ObservationBounds η d v P ξ δ (ε / 2) H T r i₀ h)
    (h64 : 64 ≤ levelPassages η d v P ξ r T h 0)
    (hr : r ≤ levelPassages η d v P ξ r T h 0)
    (hs : levelPassages η d v P ξ r T h (i + 1) < passageCap r T)
    (hS : previousPassageLength (levelPassages η d v P ξ r T h) i ≤
      0.55 * flatPassageLength (levelPassages η d v P ξ r T h) i)
    (hL : 1 / ε ≤ flatPassageLength (levelPassages η d v P ξ r T h) i)
    (hshort : (T : ℝ) ^ (-0.01 : ℝ) ≤ min ε (1 / 16))
    (hsize : (T : ℝ) ^ (δ - 0.01) ≤ ε)
    (hlog : (T : ℝ) ^ (-0.01 : ℝ) * Real.log (2 + (T : ℝ) ^ (1 + δ)) ≤ ε) :
    IsLevelBase η Cw ε P ξ d v (r * T) (levelPassages η d v P ξ r T h (i + 1))
      (levelPassages η d v P ξ r T h i / 16) (passageHeight h (i + 1))
      (flatPassageLength (levelPassages η d v P ξ r T h) i) := by
  let t := levelPassages η d v P ξ r T h
  let M := passageCap r T
  let N := r * T
  let s := t (i + 1)
  let a := t i / 16
  let b := passageHeight h (i + 1)
  let ℓ := flatPassageLength t i
  have hh : 1 ≤ h := (le_max_left _ _).trans hobs.height_ge
  have ht := levelPassages_mono η d v P ξ r T (le_trans zero_le_one hh)
  have hlo (j : ℕ) : 64 ≤ t j := h64.trans (ht (Nat.zero_le j))
  have hMN : M ≤ N := passageCap_le_time (by omega)
  have hup (j : ℕ) : t j ≤ N := (cappedPassage_le_cap _ _ _).trans hMN
  have hs₁ : 4 ≤ s := (by decide : 4 ≤ 64).trans (hlo _)
  have ha₁ : 4 ≤ a := by
    have := hlo i
    dsimp only [a]
    omega
  have hN₄ : 4 ≤ N := hs₁.trans (hup _)
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have ha₀ : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hp₀ : (0 : ℝ) < t i := by exact_mod_cast (show 0 < t i by have := hlo i; omega)
  have hf₀ : (0 : ℝ) < t (i + 3) := by exact_mod_cast (show 0 < t (i + 3) by have := hlo (i + 3); omega)
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hb : h ≤ b := by
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))
  have hb₀ : 0 < b := by linarith
  have hL₀ : 0 ≤ ℓ := (by positivity : 0 ≤ 1 / ε).trans hL
  have hse : (s : ℝ) * Real.exp ℓ = t (i + 3) := by
    change (s : ℝ) * Real.exp (Real.log (t (i + 3)) - Real.log s) = _
    rw [← Real.log_div hf₀.ne' hs₀.ne', Real.exp_log (div_pos hf₀ hs₀)]
    field_simp
  have hsb : (levelSbar s ℓ : ℝ) ≤ M := by
    refine (Nat.floor_le (by positivity : 0 ≤ (s : ℝ) * Real.exp (0.9 * ℓ))).trans ?_
    calc
      _ ≤ s * Real.exp ℓ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hs₀.le
      _ = t (i + 3) := hse
      _ ≤ M := by exact_mod_cast (cappedPassage_le_cap (M := M) (fun j => hatGrowthSize η d v P ξ j)
        (passageHeight h (i + 3)))
  have hM : (M : ℝ) ≤ (N : ℝ) * (T : ℝ) ^ (-0.01 : ℝ) := by
    refine (Nat.floor_le (by positivity : 0 ≤ (r : ℝ) * (T : ℝ) ^ (0.99 : ℝ))).trans_eq ?_
    simp only [N, Nat.cast_mul]
    rw [mul_assoc, show (0.99 : ℝ) = 1 + (-0.01 : ℝ) by norm_num,
      Real.rpow_add hT₀, Real.rpow_one]
  have hsb' := hsb.trans hM
  have hsR : (r : ℝ) ≤ s := by exact_mod_cast hr.trans (ht (Nat.zero_le _))
  have hprod : (r : ℝ) * h ≤ s * b :=
    mul_le_mul hsR hb (by linarith) (Nat.cast_nonneg s)
  have hA := ((le_max_left (twoEndedGrowthSize η d v P ξ N) _).trans
    (le_hatGrowthSizeMax hN₄ le_rfl)).trans hobs.growth_cap
  have hratio : (N : ℝ) * twoEndedGrowthSize η d v P ξ N / (s * b) ≤ (T : ℝ) ^ (1 + δ) := by
    apply (div_le_iff₀ (mul_pos hs₀ hb₀)).2
    calc
      _ ≤ (N : ℝ) * (h * (T : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hA hN₀.le
      _ = (T : ℝ) ^ (1 + δ) * (r * h) := by
        simp only [N, Nat.cast_mul, Real.rpow_add hT₀, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hT₀.le _)
  refine ⟨hε, hε₁, hw, hN₄, hs₁, ha₁, hh.trans hb, hL, cappedPassage_hits hs, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · have hai : a < t i := by
      have := hlo i
      dsimp only [a]
      omega
    refine (lt_before_cappedPassage ha₁ hai).le.trans_eq ?_
    dsimp only [b, passageHeight]
    rw [pow_succ]
    ring
  · intro j hj hjs
    rw [hse] at hjs
    refine (lt_before_cappedPassage hj (by exact_mod_cast hjs)).trans_eq ?_
    dsimp only [passageHeight, b]
    rw [show i + 3 = i + 1 + 2 by omega, pow_add]
    ring
  · have hh' : t i ≤ t (i + 1) := ht (Nat.le_succ i)
    change 16 * (t i / 16) ≤ t (i + 1)
    omega
  · rw [Real.log_div hs₀.ne' ha₀.ne']
    have hpa : (t i : ℝ) ≤ 32 * a := by
      have h := hlo i
      have h' : t i ≤ 32 * a := by dsimp only [a]; omega
      exact_mod_cast h'
    have hpa' : Real.log (t i) - Real.log a ≤ 4 := by
      have hh' := Real.log_le_log hp₀ hpa
      rw [Real.log_mul (by norm_num) ha₀.ne'] at hh'
      linarith only [hh', log_thirty_two_le]
    change Real.log s - Real.log (t i) ≤ 0.55 * ℓ at hS
    linarith only [hpa', hS]
  · have hLg : ℓ ≤ Real.log N := by
      have hlf := Real.log_le_log hf₀ (Nat.cast_le.2 (hup (i + 3)))
      have hsLog : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast (show 1 ≤ s by omega))
      change Real.log (t (i + 3)) - Real.log s ≤ _
      linarith only [hlf, hsLog]
    have hbud := hobs.log_budget
    have hbud' := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ε / 2)
    linarith only [hLg, hbud, hbud']
  · exact hsb'.trans (by simpa only [mul_comm (N : ℝ)] using mul_le_mul_of_nonneg_left hshort hN₀.le)
  · calc
      _ ≤ (N * (T : ℝ) ^ (-0.01 : ℝ)) * (h * (T : ℝ) ^ δ) := by
        exact mul_le_mul hsb' hobs.growth_cap
          (zero_le_one.trans (one_le_hatGrowthSizeMax (by exact_mod_cast hN₄))) (by positivity)
      _ = (T : ℝ) ^ (δ - 0.01) * (N * h) := by
        rw [sub_eq_add_neg, Real.rpow_add hT₀]
        ring
      _ ≤ ε * (N * b) := mul_le_mul hsize (mul_le_mul_of_nonneg_left hb hN₀.le)
        (by positivity) hε.le
      _ = _ := by ring
  · have hf : 0 ≤ Real.log (2 + (N : ℝ) * twoEndedGrowthSize η d v P ξ N / (s * b)) := by
      exact Real.log_nonneg (by
        have hA₀ : 0 ≤ twoEndedGrowthSize η d v P ξ N := add_nonneg zero_le_one (Real.sqrt_nonneg _)
        linarith only [div_nonneg (mul_nonneg hN₀.le hA₀) (mul_nonneg hs₀.le hb₀.le)])
    have hA₀ : 0 ≤ twoEndedGrowthSize η d v P ξ N := add_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hlogpos : 0 < 2 + (N : ℝ) * twoEndedGrowthSize η d v P ξ N / (s * b) := by positivity
    have hl := Real.log_le_log hlogpos (add_le_add le_rfl hratio)
    calc
      _ ≤ (N * (T : ℝ) ^ (-0.01 : ℝ)) * Real.log (2 + (T : ℝ) ^ (1 + δ)) :=
        mul_le_mul hsb' hl hf (by positivity)
      _ ≤ N * ε := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog hN₀.le
      _ = _ := mul_comm _ _

end KPZ.LongFlat
