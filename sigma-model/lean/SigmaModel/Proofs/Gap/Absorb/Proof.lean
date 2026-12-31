module

public import SigmaModel.Statements.Gap.Summation
import SigmaModel.Proofs.Gap.Absorb.GeometricRecurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorption of the normalized costs

`GapCostAbsorb`, P2:L6292–6316. The cost at each level is real by hypothesis, so
the maximum of the normalized disk costs exists even when the chain has length zero.
-/

public section

namespace SigmaModel

open Finset

namespace GapCostAbsorb

private theorem projection_and_removal {J : ℕ} {B E ε Q : ℝ} {d p u : ℕ → ℝ}
    (hB : 1 ≤ B) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hd : ∀ i ≤ J, 0 ≤ d i) (hsum : (∑ i ∈ range (J + 1), d i) ≤ B * ε)
    (hinit : p 0 ≤ B * E)
    (hp : ∀ i < J, p (i + 1) ≤ p i + B * Q * d i)
    (hu : ∀ i < J, u i ≤ p i + B * Q * d i) :
    (∀ i ≤ J, p i ≤ B ^ 2 * (E + ε * Q)) ∧
      (∀ i < J, u i ≤ B ^ 2 * (E + ε * Q)) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hB₂ : B ≤ B ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hB₀ hB
  have hprefix (i : ℕ) (hi : i ≤ J) :
      p i ≤ p 0 + ∑ l ∈ range i, B * Q * d l := by
    have htel :
        (∑ l ∈ range i, (p (l + 1) - p l)) ≤ ∑ l ∈ range i, B * Q * d l :=
      sum_le_sum fun l hl => sub_le_iff_le_add'.2 (hp l ((mem_range.mp hl).trans_le hi))
    rw [sum_range_sub] at htel
    exact sub_le_iff_le_add'.1 htel
  have hbudget (i : ℕ) (hi : i ≤ J + 1) :
      p 0 + (∑ l ∈ range i, B * Q * d l) ≤ B ^ 2 * (E + ε * Q) := by
    have hd' : (∑ l ∈ range i, d l) ≤ B * ε :=
      (sum_le_sum_of_subset_of_nonneg (range_mono hi)
        fun l hl _ => hd l (Nat.lt_succ_iff.mp (mem_range.mp hl))).trans hsum
    calc
      _ = p 0 + (B * Q) * (∑ l ∈ range i, d l) := by rw [mul_sum]
      _ ≤ B * E + (B * Q) * (B * ε) :=
        add_le_add hinit (mul_le_mul_of_nonneg_left hd' (mul_nonneg hB₀ hQ))
      _ ≤ B ^ 2 * E + (B * Q) * (B * ε) :=
        add_le_add (mul_le_mul_of_nonneg_right hB₂ hE) le_rfl
      _ = _ := by ring
  refine ⟨fun i hi => (hprefix i hi).trans (hbudget i (Nat.le_succ_of_le hi)), ?_⟩
  intro i hi
  calc
    u i ≤ p i + B * Q * d i := hu i hi
    _ ≤ (p 0 + ∑ l ∈ range i, B * Q * d l) + B * Q * d i :=
      add_le_add (hprefix i hi.le) le_rfl
    _ = p 0 + ∑ l ∈ range (i + 1), B * Q * d l := by rw [sum_range_succ, add_assoc]
    _ ≤ _ := hbudget (i + 1) (Nat.succ_le_succ hi.le)

private theorem disk_window {J k : ℕ} {B E P I U : ℝ} {p j u q : ℕ → ℝ}
    (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hp : ∀ i ≤ J, p i ≤ P) (hj : ∀ i ≤ J, j i ≤ I) (hu : ∀ i < J, u i ≤ U)
    (hq : ∀ i ≤ J,
      q i ≤ B * (E + p (i - k) + j (i - k) + ∑ l ∈ Ico (i - k) i, u l)) :
    ∀ i ≤ J, q i ≤ B * (E + P + I + (k : ℝ) * U) := by
  intro i hi
  have hprev : i - k ≤ J := (Nat.sub_le i k).trans hi
  have hcard : ((Ico (i - k) i).card : ℝ) ≤ k := by
    rw [Nat.card_Ico]
    exact_mod_cast (show i - (i - k) ≤ k by omega)
  have hwindow : (∑ l ∈ Ico (i - k) i, u l) ≤ (k : ℝ) * U := calc
    _ ≤ (Ico (i - k) i).card • U :=
      sum_le_card_nsmul _ _ _ fun l hl => hu l ((mem_Ico.mp hl).2.trans_le hi)
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hU
  exact (hq i hi).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add le_rfl (hp _ hprev)) (hj _ hprev)) hwindow) hB)

end GapCostAbsorb

theorem GapCostAbsorb.proof : GapCostAbsorb.Stmt := by
  intro B ρ cη hB hρ hρ₁ hcη k _
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hB₀ := hBpos.le
  have hden : 0 < 1 - ρ := sub_pos.mpr hρ₁
  let A := B ^ 2
  let I := A + B * (B * A) / (1 - ρ)
  let D := B * (1 + A + I + (k : ℝ) * A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hI : 0 < I := by dsimp only [I]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  let C := max A (max I D)
  refine ⟨2 * C, max 1 (Real.log (2 * D) / cη),
    mul_pos two_pos (hA.trans_le (le_max_left _ _)), le_max_left _ _, ?_⟩
  intro H hH J E hE b p j q u a hnon hstep hsum hprod hp₀ hj₀ hp hu hj hq
  have hlog : Real.log (2 * D) ≤ cη * H := by
    rw [mul_comm cη H]
    exact (div_le_iff₀ hcη).mp ((le_max_right _ _).trans hH)
  have hsmall : D * Real.exp (-cη * H) ≤ 1 / 2 := by
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (mul_pos two_pos hD)] at hexp
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hexp]
  classical
  let costs := (range (J + 1)).image q
  have hcosts : costs.Nonempty :=
    ⟨q 0, mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos J), rfl⟩⟩
  let Q := costs.max' hcosts
  have hQ (i : ℕ) (hi : i ≤ J) : q i ≤ Q :=
    le_max' _ _ (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
  have hQ₀ : 0 ≤ Q := (hnon 0 (Nat.zero_le J)).2.2.2.trans (hQ 0 (Nat.zero_le J))
  let d i := Real.exp (-cη * b i)
  let ε := Real.exp (-cη * H)
  let M := E + ε * Q
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  have hEM : E ≤ M := le_add_of_nonneg_right (mul_nonneg hε hQ₀)
  have hM : 0 ≤ M := hE.trans hEM
  have hfeedback (i : ℕ) (hi : i < J) : B * d i * q i ≤ B * Q * d i := by
    rw [mul_right_comm B Q (d i)]
    exact mul_le_mul_of_nonneg_left (hQ i hi.le) (mul_nonneg hB₀ (Real.exp_pos _).le)
  obtain ⟨hpBound, huBound⟩ := GapCostAbsorb.projection_and_removal (Q := Q) (d := d) (ε := ε)
    hB hE hQ₀ (fun _ _ => (Real.exp_pos _).le) hsum hp₀
    (fun i hi => (hp i hi).trans (add_le_add le_rfl (hfeedback i hi)))
    (fun i hi => (hu i hi).trans (add_le_add le_rfl (hfeedback i hi)))
  have hjBound (i : ℕ) (hi : i ≤ J) : j i ≤ I * M := by
    calc
      _ ≤ B * (B * M) + B * (B * (A * M)) / (1 - ρ) := by
        apply GapCostAbsorb.affine_le_of_geometric_products hρ.le hρ₁
          (mul_nonneg hB₀ hM) (mul_nonneg hB₀ (mul_nonneg hA.le hM))
        · exact fun l hl => (hstep l (hl.trans_le hi)).2
        · exact fun l hl => hprod l i hl hi
        · exact hj₀.trans (mul_le_mul_of_nonneg_left hEM hB₀)
        · intro l hl
          have hlJ := hl.trans_le hi
          exact (hj l hlJ).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (huBound l hlJ) hB₀))
      _ = I * M := by simp only [I, A, div_eq_mul_inv]; ring
  have hqBound (i : ℕ) (hi : i ≤ J) : q i ≤ D * M := calc
    _ ≤ B * (E + A * M + I * M + (k : ℝ) * (A * M)) :=
      GapCostAbsorb.disk_window hB₀ (mul_nonneg hA.le hM) hpBound hjBound huBound hq i hi
    _ ≤ B * (M + A * M + I * M + (k : ℝ) * (A * M)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hEM le_rfl) le_rfl) le_rfl) hB₀
    _ = D * M := by dsimp only [D]; ring
  have hQBound : Q ≤ D * M := by
    apply max'_le
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact hqBound i (Nat.lt_succ_iff.mp (mem_range.mp hi))
  have habsorb : ε * Q ≤ (1 / 2) * M := calc
    _ ≤ ε * (D * M) := mul_le_mul_of_nonneg_left hQBound hε
    _ = (D * ε) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hM
  have hMBound : M ≤ 2 * E := by
    dsimp only [M] at habsorb ⊢
    linarith only [habsorb]
  have finish {x K : ℝ} (hx : x ≤ K * M) (hK : 0 ≤ K) (hKC : K ≤ C) :
      x ≤ 2 * C * E := calc
    _ ≤ K * (2 * E) := hx.trans (mul_le_mul_of_nonneg_left hMBound hK)
    _ ≤ C * (2 * E) := mul_le_mul_of_nonneg_right hKC (mul_nonneg two_pos.le hE)
    _ = _ := by ring
  intro i hi
  exact ⟨finish (hpBound i hi) hA.le (le_max_left _ _),
    finish (hjBound i hi) hI.le ((le_max_left _ _).trans (le_max_right _ _)),
    finish (hqBound i hi) hD.le ((le_max_right _ _).trans (le_max_right _ _))⟩

end SigmaModel
