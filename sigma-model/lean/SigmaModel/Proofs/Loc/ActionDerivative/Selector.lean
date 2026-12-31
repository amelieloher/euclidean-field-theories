module

public import SigmaModel.Proofs.Loc.ActionDerivative.Jets
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Flat selector derivatives after division by the positive mixture in
`LocBlockDerivative` (L2754–L2758). -/

public section

namespace SigmaModel.LocDerivative

open Set
open scoped Nat

private theorem selector_pos {z : ℝ} (hz : 1 / 2 < z) : 0 < selector z := by
  unfold selector
  split_ifs with h h'
  · linarith
  · norm_num
  · positivity

private theorem selector_lt_one {z : ℝ} (hz : z < 3 / 4) : selector z < 1 := by
  unfold selector
  split_ifs with h h'
  · norm_num
  · linarith
  · rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_right _ (Real.exp_pos _)

private theorem selector_zero_jet (w : ℝ → ℝ) (hw : w = selector ∨ w = fun z => 1 - selector z)
    (z : ℝ) (hz : w z = 0) (j : ℕ) :
    iteratedFDeriv ℝ j w z = 0 := by
  have h := Bg.SelectorFlatDeriv.proof
  rcases hw with rfl | rfl
  · have hz' : z ∈ Iic (1 / 2 : ℝ) := by
      exact le_of_not_gt fun hgt => (selector_pos hgt).ne' hz
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic _)
      (h.1.contDiffAt.of_le (by simp)) hz',
      iteratedFDerivWithin_congr (s := Iic (1 / 2 : ℝ)) (f := fun _ => (0 : ℝ))
        (fun y hy => h.2.2.1 y hy) hz']
    cases j <;> simp
  · have hz' : z ∈ Ici (3 / 4 : ℝ) := by
      exact le_of_not_gt fun hlt => (sub_pos.mpr (selector_lt_one hlt)).ne' hz
    have hc := contDiff_const.sub h.1 (f := fun _ : ℝ => (1 : ℝ))
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici _)
      (hc.contDiffAt.of_le (by simp)) hz',
      iteratedFDerivWithin_congr (f := fun _ => (0 : ℝ))
        (fun y hy => by simp [h.2.2.2.1 y hy]) hz']
    cases j <;> simp

theorem selector_jet_constant (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ,
      ∀ (w : ℝ → ℝ), (w = selector ∨ w = fun z => 1 - selector z) →
      ∀ z j, j ≤ r → ‖iteratedFDeriv ℝ j w z‖ ≤ C * w z * (1 + |Real.log (w z)|) ^ p := by
  classical
  have H := Bg.SelectorFlatDeriv.proof
  choose C p hC h using H.2.2.2.2
  let S := Finset.range (r + 1)
  let D := 1 + ∑ j ∈ S, C j
  refine ⟨D, le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hC j).le),
    ∑ j ∈ S, p j, ?_⟩
  intro w hw z j hj
  have hmem : j ∈ S := Finset.mem_range.mpr (by omega)
  have hw0 : 0 ≤ w z := by
    rcases hw with rfl | rfl
    · exact (H.2.1 _).1
    · exact sub_nonneg.mpr (H.2.1 _).2
  rcases hw0.eq_or_lt with he | hp
  · simp [selector_zero_jet w hw z he.symm j, ← he]
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine (h j w hw z hp).trans ?_
    have hCD : C j ≤ D := (Finset.single_le_sum (fun j _ => (hC j).le) hmem).trans
      (le_add_of_nonneg_left zero_le_one)
    have hp' : p j ≤ ∑ i ∈ S, p i := Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) hmem
    have hlog : 1 ≤ 1 + |Real.log (w z)| := le_add_of_nonneg_right (abs_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCD hp.le)
      (pow_le_pow_right₀ hlog hp') (by positivity)
      (mul_nonneg (zero_le_one.trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun k _ => (hC k).le))) hp.le)

private theorem selector_ratio_cost (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b v : ℝ), 1 ≤ b → 0 < v → v ≤ 1 →
      ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → a ≤ v * Real.exp (2 * b) →
      a * (1 + |Real.log v|) ^ p ≤ C * b ^ p := by
  let C := (5 : ℝ) ^ p + 2 ^ p * p.factorial * Real.exp (1 / 2)
  refine ⟨C, by dsimp [C]; positivity, fun b v hb hv hv₁ a ha ha₁ hax => ?_⟩
  let t := |Real.log v|
  have ht : 0 ≤ t := abs_nonneg _
  have hv_eq : v = Real.exp (-t) := by
    have hlog : -t = Real.log v := by
      simp only [t, abs_of_nonpos (Real.log_nonpos hv.le hv₁), neg_neg]
    rw [hlog, Real.exp_log hv]
  by_cases hh : t ≤ 4 * b
  · calc
      a * (1 + t) ^ p ≤ (1 + t) ^ p := mul_le_of_le_one_left (by positivity) ha₁
      _ ≤ (5 * b) ^ p := by gcongr; linarith
      _ ≤ C * b ^ p := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (by positivity)
  · have hax' : a ≤ Real.exp (-t / 2) := by
      rw [hv_eq, ← Real.exp_add] at hax
      exact hax.trans (Real.exp_monotone (by linarith))
    have hpow := Real.pow_div_factorial_le_exp (x := (1 + t) / 2) (by positivity) p
    have hpow' : (1 + t) ^ p ≤ 2 ^ p * p.factorial * Real.exp ((1 + t) / 2) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < p.factorial), div_pow] at hpow
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ p)] at hpow
      calc _ ≤ Real.exp ((1 + t) / 2) * p.factorial * 2 ^ p := hpow
           _ = _ := by ring
    calc
      a * (1 + t) ^ p ≤ Real.exp (-t / 2) * (2 ^ p * p.factorial *
          Real.exp ((1 + t) / 2)) := by gcongr
      _ = 2 ^ p * p.factorial * Real.exp (1 / 2) := by
        rw [← mul_assoc, mul_comm (Real.exp (-t / 2)), mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ C := le_add_of_nonneg_left (by positivity)
      _ ≤ C * b ^ p := le_mul_of_one_le_right (by dsimp [C]; positivity) (one_le_pow₀ hb)

theorem selector_branch_jet (r : ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {x : E} {b K : ℝ},
      1 ≤ b → 0 < K → Real.exp (-b) ≤ K →
      ∀ (w : ℝ → ℝ), (w = selector ∨ w = fun z => 1 - selector z) →
      ∀ (v f : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) v → ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j v x‖ ≤ B ^ j) →
      JetBound r f x (f x) (D * b) → 0 ≤ f x →
      f x ≤ Real.exp b → w (v x) * f x ≤ K →
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun y => w (v y) * f y) x‖ ≤
        C * K * b ^ p := by
  obtain ⟨A, hA, p, ha⟩ := selector_jet_constant r
  obtain ⟨C, hC, hc⟩ := selector_ratio_cost p
  let R : ℝ := r.factorial * A
  let M := max 1 (B + D)
  refine ⟨R * C * M ^ r, by dsimp [R, M]; positivity, p + r, ?_⟩
  intro E _ _ x b K hb hK hKlow w hw v f hv hf hvj hfj hf0 hfup hsum j hj
  have H := Bg.SelectorFlatDeriv.proof
  have hs : ContDiff ℝ (⊤ : ℕ∞) w := by
    rcases hw with rfl | rfl
    · exact H.1
    · exact contDiff_const.sub H.1
  have hw0 : 0 ≤ w (v x) := by
    rcases hw with rfl | rfl
    · exact (H.2.1 _).1
    · exact sub_nonneg.mpr (H.2.1 _).2
  have hw1 : w (v x) ≤ 1 := by
    rcases hw with rfl | rfl
    · exact (H.2.1 _).2
    · linarith [(H.2.1 (v x)).1]
  let θ := (1 + |Real.log (w (v x))|) ^ p
  have hjw : JetBound r (w ∘ v) x (R * w (v x) * θ) B := by
    intro k hk
    have hkr : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
    refine (norm_comp_at (hv.contDiffAt.of_le hkr) (hs.contDiffAt.of_le hkr)
      (C := A * w (v x) * θ) (B := B) (fun l hl => ha w hw _ l (hl.trans hk))
      (fun l hl₁ hl => hvj l hl₁ (hl.trans hk))).trans ?_
    have hfk : (k.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hk
    dsimp [R]
    calc _ ≤ (r.factorial : ℝ) * (A * w (v x) * θ) * B ^ k := by gcongr
         _ = _ := by ring
  have ht := hjw.mul hfj (hs.comp hv) hf (by positivity) hf0 hB (by positivity) j hj
  have hrati : (w (v x) * f x) * θ ≤ C * K * b ^ p := by
    rcases hw0.eq_or_lt with hz | hp
    · rw [← hz]
      simpa using (show 0 ≤ C * K * b ^ p by positivity)
    · have hq : w (v x) * f x / K ≤ w (v x) * Real.exp (2 * b) := by
        have hh : f x / K ≤ Real.exp (2 * b) := by
          apply (div_le_iff₀ hK).mpr
          refine hfup.trans ?_
          calc Real.exp b = Real.exp (2 * b) * Real.exp (-b) := by
                 rw [← Real.exp_add]; congr 1; ring
               _ ≤ _ := by gcongr
        rw [mul_div_assoc]
        gcongr
      have he := hc b (w (v x)) hb hp hw1 _ (by positivity) ((div_le_one hK).mpr hsum) hq
      have hmul := mul_le_mul_of_nonneg_left he hK.le
      calc
        _ = K * ((w (v x) * f x / K) * θ) := by field_simp
        _ ≤ K * (C * b ^ p) := hmul
        _ = _ := by ring
  have hbase : B + D * b ≤ M * b := by
    calc
      _ ≤ (B + D) * b := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hM : 1 ≤ M * b := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hb
  have hpow : (B + D * b) ^ j ≤ (M * b) ^ r :=
    (pow_le_pow_left₀ (by positivity) hbase j).trans (pow_le_pow_right₀ hM hj)
  calc
    _ ≤ (R * w (v x) * θ * f x) * (B + D * b) ^ j := ht
    _ = (R * ((w (v x) * f x) * θ)) * (B + D * b) ^ j := by ring
    _ ≤ (R * (C * K * b ^ p)) * (M * b) ^ r := by gcongr
    _ = _ := by rw [mul_pow, pow_add]; ring

end SigmaModel.LocDerivative
