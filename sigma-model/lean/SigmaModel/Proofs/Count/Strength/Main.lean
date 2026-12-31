module

public import SigmaModel.Statements.Count.Common
import SigmaModel.Proofs.Bg.Lattice.Sums.PowerSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common strengths

`CountCommonStrength`, L6765–L6766 and L6929–L6942.
The stopped comparison uses the summable coefficient and error bounds,
followed by the distance of the ordinary strength from the grid.
-/

public section

open Real Filter
open scoped BigOperators

namespace SigmaModel

namespace CountStrength

private lemma weight_sum {n L N j : ℕ} {H : ℝ} (hγ : 0 < stiffGamma n L)
    (hH : 1 ≤ H) (hj : j ≤ N) :
    (∑ i ∈ Finset.range j, stepH n L H (N - i) ^ (-(3 / 2) : ℝ)) ≤
      1 + 2 / stiffGamma n L := by
  let b := fun i : ℕ => stepH n L H (N - (j - 1 - i))
  have hb (i : ℕ) (hi : i < j) : 1 + stiffGamma n L * i ≤ b i := by
    have hk : i ≤ N - (j - 1 - i) := by omega
    have hk' : (i : ℝ) ≤ (↑(N - (j - 1 - i)) : ℝ) := by exact_mod_cast hk
    exact add_le_add hH (mul_le_mul_of_nonneg_left hk' hγ.le)
  have hp := Bg.PowerSumComparison.proof (3 / 2) 1 (stiffGamma n L)
    (by norm_num) zero_lt_one hγ j b hb
  simp only [one_rpow] at hp
  calc
    _ = ∑ i ∈ Finset.range j, b i ^ (-(3 / 2) : ℝ) := by
      exact (Finset.sum_range_reflect
        (fun i => stepH n L H (N - i) ^ (-(3 / 2) : ℝ)) j).symm
    _ ≤ 1 + 1 / (stiffGamma n L * (3 / 2 - 1)) := hp
    _ = _ := by ring

private lemma log_weight_small (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ h ≥ T, 1 ≤ h →
      log h ^ D / h ^ 2 ≤ ε * h ^ (-(3 / 2) : ℝ) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop D (show 0 < (1 / 2 : ℝ) by norm_num)).bound hε)
  refine ⟨T, fun h hh h₁ => ?_⟩
  have h₀ := zero_lt_one.trans_le h₁
  have hlog := rpow_nonneg (log_nonneg h₁) D
  have hb := hT h hh
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (rpow_nonneg h₀.le _)] at hb
  rw [show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, rpow_sub h₀, rpow_ofNat]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb (sq_nonneg h)

private lemma reciprocal_difference {h b b₀ ζ₀ C : ℝ} (hh : 0 < h)
    (hb : h / 2 ≤ b) (hb₀ : h / 2 ≤ b₀) (hz : |ζ₀| ≤ C) :
    |ζ₀ / b - ζ₀ / b₀| ≤ (4 * C / h ^ 2) * |b - b₀| := by
  have hbpos : 0 < b := by linarith
  have hb₀pos : 0 < b₀ := by linarith
  have hprod : h ^ 2 / 4 ≤ b * b₀ := by
    have := mul_le_mul hb hb₀ (by positivity : 0 ≤ h / 2) hbpos.le
    nlinarith only [this]
  have heq : ζ₀ / b - ζ₀ / b₀ = ζ₀ * (b₀ - b) / (b * b₀) := by
    field_simp
  rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hbpos hb₀pos), abs_sub_comm b₀ b]
  calc
    _ ≤ (C * |b - b₀|) / (b * b₀) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) (by positivity)
    _ ≤ (C * |b - b₀|) / (h ^ 2 / 4) :=
      div_le_div_of_nonneg_left (mul_nonneg ((abs_nonneg _).trans hz) (abs_nonneg _))
        (by positivity) hprod
    _ = _ := by ring

private lemma increment_difference {h b b₀ b' b₀' α α₀ ζ ζ₀ C r R : ℝ}
    (hh : 2 ≤ h) (hb : h / 2 ≤ b) (hb₀ : h / 2 ≤ b₀)
    (hz : |ζ₀| ≤ C) (hc : |α - α₀| + |ζ - ζ₀| ≤ r)
    (he : |b' - b - (α + ζ / b)| ≤ R)
    (he₀ : |b₀' - b₀ - (α₀ + ζ₀ / b₀)| ≤ R) :
    |b' - b₀'| ≤ (1 + 4 * C / h ^ 2) * |b - b₀| + r + 2 * R := by
  let e := b' - b - (α + ζ / b)
  let e₀ := b₀' - b₀ - (α₀ + ζ₀ / b₀)
  have hb₁ : 1 ≤ b := by linarith
  have hd : |(α - α₀) + (ζ - ζ₀) / b| ≤ r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hb₁)]
    exact (add_le_add le_rfl (div_le_self (abs_nonneg _) hb₁)).trans hc
  have hr := reciprocal_difference (by linarith : 0 < h) hb hb₀ hz
  have herr : |e - e₀| ≤ R + R :=
    (abs_sub e e₀).trans (add_le_add he he₀)
  have heq : b' - b₀' = (b - b₀) + ((α - α₀) + (ζ - ζ₀) / b) +
      (ζ₀ / b - ζ₀ / b₀) + (e - e₀) := by
    dsimp only [e, e₀]
    rw [sub_div]
    ring
  rw [heq]
  calc
    _ ≤ |b - b₀| + |(α - α₀) + (ζ - ζ₀) / b| +
        |ζ₀ / b - ζ₀ / b₀| + |e - e₀| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ |b - b₀| + r + (4 * C / h ^ 2) * |b - b₀| + (R + R) :=
      add_le_add (add_le_add (add_le_add le_rfl hd) hr) herr
    _ = _ := by ring

private lemma exponential_step {x y a f S T : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hx : x ≤ S * exp T)
    (hy : y ≤ (1 + a) * x + f) :
    y ≤ (S + f) * exp (T + a) := by
  have he : 1 ≤ exp (T + a) := by
    simpa only [exp_zero] using exp_le_exp.mpr (add_nonneg hT ha)
  have h₁ : 1 + a ≤ exp a := by linarith only [add_one_le_exp a]
  have h₂ : f ≤ f * exp (T + a) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hf
  calc
    y ≤ (1 + a) * (S * exp T) + f :=
      hy.trans (add_le_add (mul_le_mul_of_nonneg_left hx (by linarith)) le_rfl)
    _ = S * exp T * (1 + a) + f := by ring
    _ ≤ S * exp T * exp a + f * exp (T + a) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
    _ = _ := by rw [exp_add]; ring

private lemma range_of_distance {H h b b₀ A K : ℝ} (hH : 0 < H) (hh : H ≤ h)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hlarge : 2 * (A + K) ≤ H)
    (hb₀ : |b₀ - h| ≤ A * (1 + log (h / H))) (hd : |b - b₀| ≤ K) :
    h / 2 ≤ b ∧ b ≤ 2 * h := by
  have hpos := hH.trans_le hh
  have hratio : 1 ≤ h / H := (le_div_iff₀ hH).mpr (by simpa only [one_mul])
  have hlog : 1 + log (h / H) ≤ h / H := by
    linarith only [log_le_sub_one_of_pos (div_pos hpos hH)]
  have hbound : |b - h| ≤ h / 2 := by
    calc
      _ ≤ |b - b₀| + |b₀ - h| := abs_sub_le _ _ _
      _ ≤ K + A * (1 + log (h / H)) := add_le_add hd hb₀
      _ ≤ K * (h / H) + A * (h / H) := add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio hK)
        (mul_le_mul_of_nonneg_left hlog hA)
      _ = (A + K) * (h / H) := by ring
      _ ≤ (H / 2) * (h / H) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hpos.le hH.le)
      _ = _ := by field_simp
  obtain ⟨hl, hu⟩ := abs_le.mp hbound
  exact ⟨by linarith, by linarith⟩

private lemma recurrence_weight {h b b₀ b' b₀' α α₀ ζ ζ₀ C r R Q : ℝ}
    (hh : 2 ≤ h) (hb : h / 2 ≤ b) (hb₀ : h / 2 ≤ b₀)
    (hz : |ζ₀| ≤ C) (hc : |α - α₀| + |ζ - ζ₀| ≤ r)
    (he : |b' - b - (α + ζ / b)| ≤ R)
    (he₀ : |b₀' - b₀ - (α₀ + ζ₀ / b₀)| ≤ R)
    (hR : R ≤ Q * h ^ (-(3 / 2) : ℝ)) :
    |b' - b₀'| ≤ (1 + 4 * C * h ^ (-(3 / 2) : ℝ)) * |b - b₀| +
      (r + 2 * Q * h ^ (-(3 / 2) : ℝ)) := by
  have h₁ : 1 ≤ h := by linarith
  have hpow := rpow_le_rpow_of_exponent_le h₁
    (by norm_num : (-2 : ℝ) ≤ -(3 / 2))
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, rpow_neg (by linarith : 0 ≤ h),
    rpow_ofNat] at hpow
  have hC : 0 ≤ C := (abs_nonneg _).trans hz
  have hcoef : 4 * C / h ^ 2 ≤ 4 * C * h ^ (-(3 / 2) : ℝ) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmul := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 : ℝ)) hcoef)
    (abs_nonneg (b - b₀))
  have hR₂ := mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ 2 by norm_num)
  exact (increment_difference hh hb hb₀ hz hc he he₀).trans (by linarith only [hmul, hR₂])

end CountStrength

open CountStrength

theorem CountCommonStrength.proof : CountCommonStrength.Stmt := by
  intro n L hn hL C ρ hC hρ hρ₁
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hγ : 0 < stiffGamma n L :=
    div_pos (mul_pos (by linarith) (log_pos hL')) (by positivity)
  let K := 1 + 2 / stiffGamma n L
  have hK : 0 < K := by dsimp [K]; positivity
  let F := C / (1 - ρ) + 1
  have hF : 0 < F := by dsimp [F]; positivity
  let B := F * exp (4 * C * K)
  have hB : 0 < B := mul_pos hF (exp_pos _)
  refine ⟨B, hB, ?_⟩
  intro D E A _ hE hA
  let ε := ((2 * E + 1) * K)⁻¹
  have hden : 0 < (2 * E + 1) * K := by positivity
  have hε : 0 < ε := inv_pos.mpr hden
  have hbudget : 2 * E * ε * K ≤ 1 := by
    have heq : ((2 * E + 1) * K) * ε = 1 := mul_inv_cancel₀ hden.ne'
    nlinarith only [heq, mul_nonneg hK.le hε.le]
  obtain ⟨T, hT⟩ := log_weight_small D hε
  let H₀ := max T (max 2 (2 * (A + B)))
  refine ⟨H₀, (by norm_num : (1 : ℝ) < 2).trans_le
    ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro H hH N b₀ b α₀ ζ₀ α ζ
  dsimp only
  intro hstart hord hcoef herr hstop
  let s : StepScales n := ⟨L, H, 0, D, N⟩
  have hH₂ : 2 ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have hHpos : 0 < H := by linarith
  have hlarge : 2 * (A + B) ≤ H :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  have hscale (i : ℕ) : H ≤ s.h i :=
    le_add_of_nonneg_right (mul_nonneg hγ.le (Nat.cast_nonneg _))
  have hh (i : ℕ) : 2 ≤ s.h i := hH₂.trans (hscale i)
  let w := fun i => s.h i ^ (-(3 / 2) : ℝ)
  let a := fun i => 4 * C * w i
  let f := fun i => C * ρ ^ i + 2 * (E * ε) * w i
  have hw (i : ℕ) : 0 ≤ w i := rpow_nonneg (by linarith [hh i]) _
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (by positivity) (hw i)
  have hf (i : ℕ) : 0 ≤ f i := add_nonneg (by positivity) (mul_nonneg (by positivity) (hw i))
  have hwsum (j : ℕ) (hj : j ≤ N) : (∑ i ∈ Finset.range j, w i) ≤ K :=
    weight_sum hγ (by linarith) hj
  have hasum (j : ℕ) (hj : j ≤ N) :
      (∑ i ∈ Finset.range j, a i) ≤ 4 * C * K := by
    dsimp only [a]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hwsum j hj) (by positivity)
  have hfsum (j : ℕ) (hj : j ≤ N) : (∑ i ∈ Finset.range j, f i) ≤ F := by
    have hg : (∑ i ∈ Finset.range j, ρ ^ i) ≤ 1 / (1 - ρ) := by
      rw [le_div_iff₀ (sub_pos.mpr hρ₁), geom_sum_mul_neg]
      linarith only [pow_nonneg hρ.le j]
    dsimp only [f, F]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left hg hC.le
    have h₂ := mul_le_mul_of_nonneg_left (hwsum j hj)
      (show 0 ≤ 2 * (E * ε) by positivity)
    calc
      _ ≤ C * (1 / (1 - ρ)) + 2 * (E * ε) * K := add_le_add h₁ h₂
      _ = C / (1 - ρ) + 2 * E * ε * K := by ring
      _ ≤ _ := add_le_add le_rfl hbudget
  have huniform (j : ℕ) (hj : j ≤ N) :
      (∑ i ∈ Finset.range j, f i) * exp (∑ i ∈ Finset.range j, a i) ≤ B :=
    mul_le_mul (hfsum j hj) (exp_le_exp.mpr (hasum j hj)) (exp_pos _).le hF.le
  have herror (i : ℕ) : E * s.h i * s.δ i ≤ E * ε * w i := by
    have h₁ : 1 ≤ s.h i := by linarith [hh i]
    have hpos := zero_lt_one.trans_le h₁
    have hs := hT (s.h i) ((le_max_left _ _).trans (hH.trans (hscale i))) h₁
    calc
      _ = E * (log (s.h i) ^ D / s.h i ^ 2) := by
        change E * s.h i * (log (s.h i) ^ D / s.h i ^ 3) = _
        field_simp
      _ ≤ E * (ε * w i) := mul_le_mul_of_nonneg_left hs hE
      _ = _ := by ring
  have hprefix : ∀ j ≤ N, s.InRange j (b j) ∧
      |b j - b₀ j| ≤ (∑ i ∈ Finset.range j, f i) * exp (∑ i ∈ Finset.range j, a i) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      cases j with
      | zero =>
        rw [hstart]
        exact ⟨(hord 0 (by omega)).1, by simp⟩
      | succ i =>
        have hi : i < N := by omega
        obtain ⟨hvalid, hprev⟩ := ih i (by omega) (by omega)
        have hpast : ∀ k ≤ i, s.InRange k (b k) := fun k hk =>
          (ih k (by omega) (by omega)).1
        have hstep : |b (i + 1) - b₀ (i + 1)| ≤
            (1 + a i) * |b i - b₀ i| + f i :=
          recurrence_weight (hh i) hvalid.1 (hord i (by omega)).1.1 (hcoef i hi).1
            (hcoef i hi).2 (hstop i hi hpast) (herr i hi) (herror i)
        have hnext := exponential_step (ha i) (hf i)
          (Finset.sum_nonneg fun k _ => hf k) (Finset.sum_nonneg fun k _ => ha k) hprev hstep
        rw [← Finset.sum_range_succ, ← Finset.sum_range_succ] at hnext
        have hdist := hnext.trans (huniform (i + 1) hj)
        exact ⟨range_of_distance hHpos (hscale (i + 1)) hA hB.le hlarge
          (hord (i + 1) hj).2 hdist, hnext⟩
  intro j hj
  exact ⟨(hprefix j hj).1, (hprefix j hj).2.trans (huniform j hj)⟩

end SigmaModel
