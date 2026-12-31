module

public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Volume
public import YMFlow.Lib.Misc.Misc02

/-!
# YMFlow.Lib.Misc.Misc03

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.LastStep`
- `YMFlow.M1.Proofs.Legendre.Box`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}
variable {μ : ProbabilityMeasure (Field ℤ (SU N))}

theorem mem_iter {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) (j : ℕ) :
    Murp.theta^[j] F ∈ positiveAlgebra N := by
  induction j with
  | zero => simpa using hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact mem_theta ih

theorem step2_iter (hP : Murp.Props μ) {r : ℝ} (hr0 : 0 ≤ r)
    (h1 : ∀ K ∈ positiveAlgebra N, ∫ U, K U ∂(μ : Measure (Field ℤ (SU N))) = 0 →
      Murp.B1 μ K K ≤ r * Murp.B μ K K) (j : ℕ) :
    ∀ K ∈ positiveAlgebra N, ∫ U, K U ∂(μ : Measure (Field ℤ (SU N))) = 0 →
      Murp.B μ (Murp.theta^[j] K) (Murp.theta^[j] K) ≤ (r ^ 2) ^ j * Murp.B μ K K := by
  induction j with
  | zero => intro K _ _; simp
  | succ j ih =>
    intro K hK hc
    rw [Function.iterate_succ_apply]
    have hθ := mem_theta hK
    have hθc : ∫ U, Murp.theta K U ∂(μ : Measure (Field ℤ (SU N))) = 0 := by
      rw [integral_theta hP hK, hc]
    refine (ih _ hθ hθc).trans ?_
    rw [pow_succ (r ^ 2) j, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using step2 hP hr0 h1 hK hc) (by positivity)

theorem B_iter (hP : Murp.Props μ) (k : ℕ) :
    ∀ F ∈ positiveAlgebra N, ∀ G ∈ positiveAlgebra N,
      Murp.B μ (Murp.theta^[k] F) G = Murp.B μ F (Murp.theta^[k] G) := by
  induction k with
  | zero => intro F _ G _; simp
  | succ k ih =>
    intro F hF G hG
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih _ (mem_theta hF) G hG]
    exact (hP.2.1 F hF _ (mem_iter hG k)).2.2.2

/-- Step 3 of the note. -/
theorem step3 (hP : Murp.Props μ) {r : ℝ} (hr0 : 0 ≤ r)
    (h1 : ∀ K ∈ positiveAlgebra N, ∫ U, K U ∂(μ : Measure (Field ℤ (SU N))) = 0 →
      Murp.B1 μ K K ≤ r * Murp.B μ K K)
    {F G : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) (hG : G ∈ positiveAlgebra N)
    (hFc : ∫ U, F U ∂(μ : Measure (Field ℤ (SU N))) = 0)
    (hGc : ∫ U, G U ∂(μ : Measure (Field ℤ (SU N))) = 0) (j : ℕ) :
    Murp.B μ F (Murp.theta^[2 * j] G) ^ 2 ≤
      ((r ^ 2) ^ j * Murp.B μ F F) * ((r ^ 2) ^ j * Murp.B μ G G) := by
  have e : Murp.B μ F (Murp.theta^[2 * j] G) =
      Murp.B μ (Murp.theta^[j] F) (Murp.theta^[j] G) := by
    rw [two_mul, Function.iterate_add_apply, ← B_iter hP j F hF _ (mem_iter hG j)]
  rw [e]
  refine (cs_B hP (mem_iter hF j) (mem_iter hG j)).trans ?_
  exact mul_le_mul (step2_iter hP hr0 h1 j F hF hFc) (step2_iter hP hr0 h1 j G hG hGc)
    (hP.2.2.2 _ (mem_iter hG j)).1 (by have := (hP.2.2.2 F hF).1; positivity)

theorem integral_abs_le_four (μ : ProbabilityMeasure (Field ℤ (SU N)))
    (f : Field ℤ (SU N) → ℝ) (hf : ∀ U, |f U| ≤ 4) :
    |∫ U, f U ∂(μ : Measure (Field ℤ (SU N)))| ≤ 4 := by
  calc
    _ ≤ ∫ U, ‖f U‖ ∂(μ : Measure (Field ℤ (SU N))) :=
      norm_integral_le_integral_norm f
    _ ≤ ∫ _ : Field ℤ (SU N), (4 : ℝ) ∂(μ : Measure (Field ℤ (SU N))) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun U => hf U)
    _ = _ := by simp

theorem abs_mul_le_four {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) : |x * y| ≤ 4 := by
  rw [abs_mul]
  calc
    |x| * |y| ≤ 2 * 2 := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    _ = 4 := by norm_num

theorem abs_B_le (μ : ProbabilityMeasure (Field ℤ (SU N))) {F G : Field ℤ (SU N) → ℝ}
    (hF : ∀ U, |F U| ≤ 2) (hG : ∀ U, |G U| ≤ 2) : |Murp.B μ F G| ≤ 4 :=
  integral_abs_le_four μ _ fun U => abs_mul_le_four (hF _) (hG U)

theorem refl_single (m : ℤ) : refl (Pi.single 3 m : Pt ℤ) = -Pi.single 3 m := by
  funext k
  by_cases hk : k = 3 <;> simp [refl, hk]

theorem step4_eq (hP : Murp.Props μ) (h : ℕ) {H : Field ℤ (SU N) → ℝ}
    (hH : IsLocalObservable H) :
    Murp.B μ (fun U => H (reflect4.pull (translate (Pi.single 3 (h : ℤ)) U)))
      (Murp.theta^[2 * h] fun U => H (translate (Pi.single 3 (h : ℤ)) U)) =
    ∫ U, H U * H (translate (Pi.single 3 (4 * (h : ℤ))) U) ∂(μ : Measure (Field ℤ (SU N))) := by
  have hΨ : IsLocalObservable fun U => H U * H (translate (Pi.single 3 (4 * (h : ℤ))) U) :=
    isLocal_mul hH (isLocal_translate hH _)
  rw [← (hP.1 _ hΨ (-Pi.single 3 (h : ℤ))).1, Murp.B]
  congr 1
  funext U
  rw [iter_translate]
  simp only [pull_translate_pull, refl_single, translate_translate]
  congr 3
  · funext k
    by_cases hk : k = 3 <;> simp [hk]
    ring

theorem final_numeric {c' r X : ℝ} {h : ℕ} (hh : 1 ≤ h) (hc' : 0 < c') (hc4 : c' ≤ 4)
    (hX : 0 < X) (hXle : X ≤ 2 * h / Real.log (8 / c')) (hr0 : 0 ≤ r)
    (hr : r < Real.exp (-1 / X)) (hle : c' ≤ 4 * (r ^ 2) ^ h) : False := by
  have h8 : 0 < 8 / c' := by positivity
  have hL : 0 < Real.log (8 / c') := by
    apply Real.log_pos
    rw [lt_div_iff₀ hc']
    linarith
  have h1 : Real.log (8 / c') ≤ 2 * h / X := by
    rw [le_div_iff₀ hX]
    rw [le_div_iff₀ hL] at hXle
    linarith
  have h2 : r ^ (2 * h) < Real.exp (-1 / X) ^ (2 * h) :=
    pow_lt_pow_left₀ hr hr0 (by omega)
  have h3 : Real.exp (-1 / X) ^ (2 * h) ≤ c' / 8 := by
    rw [← Real.exp_nat_mul]
    have : ((2 * h : ℕ) : ℝ) * (-1 / X) ≤ -Real.log (8 / c') := by
      push_cast
      have : (2 * (h : ℝ)) * (-1 / X) = -(2 * h / X) := by ring
      rw [this]
      linarith
    refine (Real.exp_le_exp.mpr this).trans ?_
    rw [Real.exp_neg, Real.exp_log h8]
    rw [inv_div]
  rw [pow_mul r 2 h] at h2
  linarith

/-- The contradiction of Step 4 once Step 1 holds with `r = max a 0`. -/
theorem contra (hP : Murp.Props μ) (h : ℕ) (hh : 1 ≤ h) {H : Field ℤ (SU N) → ℝ}
    (hc : Continuous H) (hg : GaugeInv H) {Y : Finset (Link ℤ)}
    (hY : ∀ e ∈ Y, |e.1 3| ≤ (h : ℤ) ∧ |e.tgt 3| ≤ (h : ℤ))
    (hd : DependsOn H (Y : Set (Link ℤ))) (hb : ∀ U, |H U| ≤ 2)
    (h0 : ∫ U, H U ∂(μ : Measure (Field ℤ (SU N))) = 0) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ ∫ U, H U * H (translate (Pi.single 3 (4 * (h : ℤ))) U)
      ∂(μ : Measure (Field ℤ (SU N)))) {r : ℝ} (hr0 : 0 ≤ r)
    (h1 : ∀ K ∈ positiveAlgebra N, ∫ U, K U ∂(μ : Measure (Field ℤ (SU N))) = 0 →
      Murp.B1 μ K K ≤ r * Murp.B μ K K) : c' ≤ 4 * (r ^ 2) ^ h := by
  have hH : IsLocalObservable H := ⟨hc, Y, hd⟩
  have hhz : (0 : ℤ) ≤ h := by positivity
  have hG : (fun U => H (translate (Pi.single 3 (h : ℤ)) U)) ∈ positiveAlgebra N :=
    mem_translate' hc hg hd _ fun e he => by
      have := (hY e he).1
      simp only [Pi.single_eq_same]
      have := (_root_.abs_le.mp this).1
      omega
  have hF : (fun U => H (reflect4.pull (translate (Pi.single 3 (h : ℤ)) U))) ∈
      positiveAlgebra N :=
    mem_reflTranslate hc hg hd _ fun e he => by
      have := (_root_.abs_le.mp (hY e he).2).2
      simpa using this
  have hGc : ∫ U, H (translate (Pi.single 3 (h : ℤ)) U) ∂(μ : Measure (Field ℤ (SU N))) = 0 := by
    rw [(hP.1 H hH (Pi.single 3 (h : ℤ))).1, h0]
  have hFc : ∫ U, H (reflect4.pull (translate (Pi.single 3 (h : ℤ)) U))
      ∂(μ : Measure (Field ℤ (SU N))) = 0 := by
    rw [(hP.1 (fun U => H (reflect4.pull U)) (isLocal_pull hH) (Pi.single 3 (h : ℤ))).1,
      (hP.1 H hH 0).2, h0]
  have hs := step3 hP hr0 h1 hF hG hFc hGc h
  rw [step4_eq hP h hH] at hs
  have hDF : Murp.B μ (fun U => H (reflect4.pull (translate (Pi.single 3 (h : ℤ)) U)))
      (fun U => H (reflect4.pull (translate (Pi.single 3 (h : ℤ)) U))) ≤ 4 :=
    (le_abs_self _).trans (abs_B_le μ (fun U => hb _) fun U => hb _)
  have hDG : Murp.B μ (fun U => H (translate (Pi.single 3 (h : ℤ)) U))
      (fun U => H (translate (Pi.single 3 (h : ℤ)) U)) ≤ 4 :=
    (le_abs_self _).trans (abs_B_le μ (fun U => hb _) fun U => hb _)
  have hpF := (hP.2.2.2 _ hF).1
  have hpG := (hP.2.2.2 _ hG).1
  have hq : 0 ≤ (r ^ 2) ^ h := by positivity
  have hs2 : ((r ^ 2) ^ h * Murp.B μ (fun U => H (reflect4.pull (translate (Pi.single 3 (h : ℤ)) U)))
      (fun U => H (reflect4.pull (translate (Pi.single 3 (h : ℤ)) U)))) *
      ((r ^ 2) ^ h * Murp.B μ (fun U => H (translate (Pi.single 3 (h : ℤ)) U))
      (fun U => H (translate (Pi.single 3 (h : ℤ)) U))) ≤ (4 * (r ^ 2) ^ h) ^ 2 := by
    rw [pow_two (4 * (r ^ 2) ^ h)]
    calc _ ≤ ((r ^ 2) ^ h * 4) * ((r ^ 2) ^ h * 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hDF hq) (mul_le_mul_of_nonneg_left hDG hq)
            (by positivity) (by positivity)
      _ = _ := by ring
  have hsq : c' ^ 2 ≤ (4 * (r ^ 2) ^ h) ^ 2 := by
    have := pow_le_pow_left₀ hc'.le hcc 2
    linarith
  exact (pow_le_pow_iff_left₀ hc'.le (by positivity) (by norm_num)).mp hsq

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Filter Topology
open YMFlow

/-- The box `[0,n)⁴`. -/
def boxN (n : ℕ) : Finset (Pt ℤ) := Fintype.piFinset fun _ => Finset.Ico 0 (n : ℤ)

theorem mem_boxN {n : ℕ} {x : Pt ℤ} : x ∈ boxN n ↔ ∀ a, 0 ≤ x a ∧ x a < n := by
  simp [boxN, Fintype.mem_piFinset]

/-- The number of `x ∈ [0,n)⁴` with `x + z ∈ [0,n)⁴`. -/
def overlapN (n : ℕ) (z : Pt ℤ) : ℕ := ((boxN n).filter fun x => x + z ∈ boxN n).card

end YMFlow.Lib.Misc
