module

public import Phi44Eps.Proofs.S10.Evolution.Kernel
public import Phi44Eps.Proofs.S10.Evolution.Jets
public import Phi44Eps.Proofs.S10.Evolution.Numbers
import Phi44Eps.Proofs.S10.Evolution.Close
import Mathlib.Tactic.Linarith

/-!
# The product of the weights for measures of total mass zero (paper, lines 3630–3638)

`prod_one_le` bounds the product of the weights of the localised tests for `s = 1`, where at least one test is replaced by a difference `q(u ·) - q(u c)`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ}

/-- The bounds of the localised tests for `s = 1`: near `b` for the first one, for the differences (`i ∈ S`) and for the constants. -/
@[expose] public def smallJet (u P : ℝ) (j : Fin m) (S : Finset (Fin m)) (a : Fin m → Space) (c : Space) (i : Fin m) (b : Space) : ℝ :=
  if i = j then 4 * (9 * flag (‖u • b - a i‖ ≤ 2)) * (P * flag (‖b - c‖ ≤ 2))
  else if i ∈ S then 9 * min 1 (u * (1 + ‖b - c‖)) * flag (‖u • b - a i‖ ≤ 2 ∨ ‖u • c - a i‖ ≤ 1) else flag (‖u • c - a i‖ ≤ 1)

private theorem smallJet_first {u P : ℝ} {j : Fin m} {S : Finset (Fin m)} {a : Fin m → Space} {c : Space} {b : Space} :
    smallJet u P j S a c j b = 4 * (9 * flag (‖u • b - a j‖ ≤ 2)) * (P * flag (‖b - c‖ ≤ 2)) := by
  unfold smallJet
  exact ite_eq_left rfl

private theorem smallJet_mem {u P : ℝ} {j i : Fin m} {S : Finset (Fin m)} {a : Fin m → Space} {c : Space} {b : Space} (hij : i ≠ j) (hi : i ∈ S) :
    smallJet u P j S a c i b = 9 * min 1 (u * (1 + ‖b - c‖)) * flag (‖u • b - a i‖ ≤ 2 ∨ ‖u • c - a i‖ ≤ 1) := by
  unfold smallJet
  exact (ite_eq_right hij).trans (ite_eq_left hi)

private theorem smallJet_notMem {u P : ℝ} {j i : Fin m} {S : Finset (Fin m)} {a : Fin m → Space} {c : Space} {b : Space} (hij : i ≠ j) (hi : i ∉ S) :
    smallJet u P j S a c i b = flag (‖u • c - a i‖ ≤ 1) := by
  unfold smallJet
  exact (ite_eq_right hij).trans (ite_eq_right hi)

private theorem min_nonneg' {u : ℝ} (hu : 0 ≤ u) (x : Space) : 0 ≤ min 1 (u * (1 + ‖x‖)) :=
  le_min zero_le_one (mul_nonneg hu (add_nonneg zero_le_one (norm_nonneg _)))

private theorem smallJet_bound {u P : ℝ} (hu : 0 ≤ u) (hP : 0 < P) {j : Fin m} {S : Finset (Fin m)} (a : Fin m → Space) (c : Space) (i : Fin m) (b : Space) :
    0 ≤ smallJet u P j S a c i b ∧ smallJet u P j S a c i b ≤ 36 * (1 + P) := by
  by_cases hij : i = j
  · subst hij
    rw [smallJet_first]
    have f1 := flag_le_one (‖u • b - a i‖ ≤ 2)
    have f1' := flag_nonneg (‖u • b - a i‖ ≤ 2)
    have f2 := flag_le_one (‖b - c‖ ≤ 2)
    have f2' := flag_nonneg (‖b - c‖ ≤ 2)
    have h3 := (mul_le_mul f1 f2 f2' zero_le_one).trans_eq (one_mul 1)
    refine ⟨by positivity, ?_⟩
    have h4 := mul_le_mul_of_nonneg_left h3 hP.le
    linarith only [h4]
  · by_cases hiS : i ∈ S
    · rw [smallJet_mem hij hiS]
      have f1 := flag_le_one (‖u • b - a i‖ ≤ 2 ∨ ‖u • c - a i‖ ≤ 1)
      have f1' := flag_nonneg (‖u • b - a i‖ ≤ 2 ∨ ‖u • c - a i‖ ≤ 1)
      have h0 := min_nonneg' hu (b - c)
      have h1 : min 1 (u * (1 + ‖b - c‖)) ≤ 1 := min_le_left _ _
      have h2 := (mul_le_mul h1 f1 f1' zero_le_one).trans_eq (one_mul 1)
      refine ⟨mul_nonneg (mul_nonneg (by norm_num) h0) f1', ?_⟩
      linarith only [h2, hP]
    · rw [smallJet_notMem hij hiS]
      exact ⟨flag_nonneg _, (flag_le_one _).trans (by linarith only [hP])⟩

private theorem smallJet_small {u P : ℝ} (hu : 0 ≤ u) (hP : 0 < P) {j i : Fin m} {S : Finset (Fin m)} (a : Fin m → Space) (c : Space) (b : Space) (hij : i ≠ j) (hi : i ∈ S) :
    smallJet u P j S a c i b ≤ 36 * (1 + P) * min 1 (u * (1 + ‖b - c‖)) := by
  rw [smallJet_mem hij hi]
  have h0 := min_nonneg' hu (b - c)
  refine (mul_le_of_le_one_right (mul_nonneg (by norm_num) h0) (flag_le_one _)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hP]) h0

/-- If the product does not vanish, then `c` is close to `b_j`, and the points `a_i` are close to `u b_i` or to `u b_j`. -/
private theorem smallJet_close {u P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (j : Fin m) {S : Finset (Fin m)} (b a : Fin m → Space) (c : Space)
    (h : ∀ i, smallJet u P j S a c i (b i) ≠ 0) : ‖b j - c‖ ≤ 2 ∧ Close u j b a := by
  have hj := h j
  rw [smallJet_first] at hj
  have hb : ‖b j - c‖ ≤ 2 := by
    by_contra hb
    exact hj (by rw [flag_neg hb, mul_zero, mul_zero])
  have hbj : ‖u • b j - a j‖ ≤ 2 := by
    by_contra hb
    exact hj (by rw [flag_neg hb, mul_zero, mul_zero, zero_mul])
  have hcb := scale_dist hu hu1 hb
  refine ⟨hb, fun i => ?_⟩
  by_cases hij : i = j
  · rw [hij]; exact Or.inl (hbj.trans (by norm_num))
  · have hi : ‖u • b i - a i‖ ≤ 2 ∨ ‖u • c - a i‖ ≤ 1 := by
      by_contra hc
      by_cases hiS : i ∈ S
      · exact h i (by rw [smallJet_mem hij hiS, flag_neg hc, mul_zero])
      · exact h i (by rw [smallJet_notMem hij hiS, flag_neg fun h3 => hc (Or.inr h3)])
    refine hi.elim (fun h => Or.inl (h.trans (by norm_num))) fun h => Or.inr ?_
    linarith only [norm_sub_le_norm_sub_add_norm_sub (u • b j) (u • c) (a i), hcb, h]

private theorem prod_le_small {ι : Type*} [Fintype ι] {w : ι → ℝ} {G s : ℝ} (h0 : ∀ i, 0 ≤ w i) (hG : ∀ i, w i ≤ G) (i₀ : ι) (h : w i₀ ≤ G * s) : ∏ i, w i ≤ G ^ Fintype.card ι * s := by
  classical
  have hG0 : 0 ≤ G := (h0 i₀).trans (hG i₀)
  have h1 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have h2 : ∏ i ∈ Finset.univ.erase i₀, w i ≤ G ^ (Fintype.card ι - 1) := by
    refine (Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => hG i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
  refine (mul_le_mul h h2 (Finset.prod_nonneg fun i _ => h0 i) ((h0 i₀).trans h)).trans_eq ?_
  rw [mul_right_comm, ← pow_succ', Nat.sub_add_cancel h1]

/-- The weights for `s = 1`. -/
public theorem prod_one_le {u P : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hP : 0 < P) (j : Fin m) {S : Finset (Fin m)} (hS : S.Nonempty) (hj : j ∉ S) (b a : Fin m → Space) (c : Space) :
    ∏ i, ENNReal.ofReal (4 * smallJet u P j S a c i (b i) * P) ≤
      ENNReal.ofReal (flag (‖b j - c‖ ≤ 2)) * (ENNReal.ofReal ((4 * P * (36 * (1 + P))) ^ m * (3 * cap) * u) * dilationKernel u j b a) := by
  by_cases h : ∀ i, smallJet u P j S a c i (b i) ≠ 0
  swap
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, mul_zero, zero_mul, ENNReal.ofReal_zero])]
    exact zero_le
  obtain ⟨hb, hc⟩ := smallJet_close hu.le hu1 j b a c h
  rw [flag_pos hb, ENNReal.ofReal_one, one_mul]
  obtain ⟨i₀, hi₀⟩ := hS
  have hi₀j : i₀ ≠ j := fun h => hj (h ▸ hi₀)
  have hcap := cap_pos
  have hP4 : 0 ≤ 4 * P := by linarith only [hP]
  have e (i : Fin m) : 4 * smallJet u P j S a c i (b i) * P = 4 * P * smallJet u P j S a c i (b i) := by ring
  have hw0 (i : Fin m) : 0 ≤ 4 * smallJet u P j S a c i (b i) * P := by rw [e]; exact mul_nonneg hP4 (smallJet_bound hu.le hP a c i (b i)).1
  have hprod := prod_le_small hw0 (G := 4 * P * (36 * (1 + P))) (fun i => by rw [e]; exact mul_le_mul_of_nonneg_left (smallJet_bound hu.le hP a c i (b i)).2 hP4) i₀
    (s := min 1 (u * (1 + ‖b i₀ - c‖))) (by
      rw [e, mul_assoc (4 * P)]
      exact mul_le_mul_of_nonneg_left (smallJet_small hu.le hP a c (b i₀) hi₀j hi₀) hP4)
  rw [Fintype.card_fin] at hprod
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => hw0 i]
  refine (ENNReal.ofReal_le_ofReal hprod).trans (ofReal_le_kernel hc (by positivity) ?_)
  have hD : 1 ≤ 1 + configDiam b := by linarith only [configDiam_nonneg b]
  have h1 : min 1 (u * (1 + ‖b i₀ - c‖)) ≤ min 1 (3 * (u * (1 + configDiam b))) := by
    refine min_le_min le_rfl ?_
    have := mul_le_mul_of_nonneg_left (dist_centre hb i₀) hu.le
    linarith only [this]
  have h2 : 1 + configDiam a ≤ 9 * (1 + u * (1 + configDiam b)) := by
    have := diam_le_of_close hu.le hc
    have h3 := mul_nonneg hu.le (configDiam_nonneg b)
    linarith only [this, h3, hu]
  have hA : 0 ≤ 1 + configDiam a := by linarith only [configDiam_nonneg a]
  have h4 := (mul_le_mul_of_nonneg_right h1 (pow_nonneg hA 400)).trans (cap_one hu.le hu1 hD hA h2)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  simp only [mul_assoc]

end Phi44Eps.Proofs.KernelEvolution
