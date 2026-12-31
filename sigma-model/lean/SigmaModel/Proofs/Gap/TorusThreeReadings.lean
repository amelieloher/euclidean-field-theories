module

public import SigmaModel.Statements.Del.Recurrences
public import SigmaModel.Statements.Gap.ChainAssembly

/-!
# Readings of the extended real recurrences at three components
P2:L6266–6316.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- A smooth cutoff for the insertion exists. -/
theorem Gap.exists_cutoff : ∃ ψ : ℝ → ℝ, InsertionCutoff ψ := by
  refine ⟨fun u => Real.smoothTransition (2-u),
    Real.smoothTransition.contDiff.comp (by fun_prop),fun u =>
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,fun u hu =>
      Real.smoothTransition.one_of_one_le (by linarith),fun u hu =>
      Real.smoothTransition.zero_of_nonpos (by linarith)⟩

/-- The insertion rate is below one half. P2:L6308–6312. -/
theorem Gap.rate_half (L : ℕ) (hL : 10 ≤ L) (η : ℝ) (hη : η < 1/10) :
    2*(L:ℝ)^(-2+η/Real.pi) < 1/2 := by
  have hL' : (10 : ℝ) ≤ L := by exact_mod_cast hL
  have hπ := Real.pi_gt_three
  have h₁ : -2+η/Real.pi ≤ -1 := by
    have : η/Real.pi ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  have h₂ := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) h₁
  rw [Real.rpow_neg_one] at h₂
  have h₃ : (L : ℝ)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) hL'
  linarith

/-- A variance is nonnegative. -/
theorem Gap.varL2_nonneg {ι : Type*} {n : ℕ} (μ : Measure (Config ι n)) (f : Config ι n → ℂ) :
    0 ≤ varL2 μ f := by unfold varL2; positivity

/-- Reading of the insertion recurrence. -/
theorem Gap.insertionRead (x y C : ℝ≥0∞) (c' u' : ℝ) (hx : x ≤ C*y+ENNReal.ofReal u')
    (hC : C = ENNReal.ofReal c') (hc : 0 ≤ c') (hy : y ≠ ⊤) (hu : 0 ≤ u') :
    x.toReal ≤ c'*y.toReal+u' := by
  subst hC
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy,ENNReal.ofReal_ne_top⟩) hx
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal hu] at h

/-- Reading of the disk recurrence, with the window of the filtered finite index. -/
theorem Gap.windowRead {J : ℕ} (U : Fin J → ℝ) (hU : ∀ l, 0 ≤ U l) (k : ℕ) (i : Fin (J+1))
    (q j' : ℝ≥0∞) (C E P s : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E) (hP : 0 ≤ P) (hs : 0 ≤ s) (hj : j' ≠ ⊤)
    (h : q ≤ ENNReal.ofReal C*
      ((∑ l ∈ (Finset.univ : Finset (Fin J)).filter
        (fun l => i.val-k ≤ l.val ∧ l.val < i.val), ENNReal.ofReal (U l)) +
      if i.val < k then ENNReal.ofReal E else ENNReal.ofReal P+ENNReal.ofReal s*j')) :
    q.toReal ≤ C*((∑ l ∈ Finset.Ico (i.val-k) i.val, gapCostSequence U l) +
      if i.val < k then E else P+s*j'.toReal) := by
  have hset : Finset.Ico (i.val-k) i.val =
      ((Finset.univ : Finset (Fin J)).filter
        (fun l => i.val-k ≤ l.val ∧ l.val < i.val)).map Fin.valEmbedding := by
    ext l
    simp only [Finset.mem_Ico,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Fin.valEmbedding_apply]
    constructor
    · intro hl
      exact ⟨⟨l,by have := i.isLt; omega⟩,hl,rfl⟩
    · rintro ⟨m,hm,rfl⟩
      exact hm
  have hsum : (∑ l ∈ Finset.Ico (i.val-k) i.val, gapCostSequence U l) =
      ∑ l ∈ (Finset.univ : Finset (Fin J)).filter
        (fun l => i.val-k ≤ l.val ∧ l.val < i.val), U l := by
    rw [hset,Finset.sum_map]
    exact Finset.sum_congr rfl fun l _ => gapCostSequence_at U l
  rw [hsum]
  have hS : 0 ≤ ∑ l ∈ (Finset.univ : Finset (Fin J)).filter
        (fun l => i.val-k ≤ l.val ∧ l.val < i.val), U l := Finset.sum_nonneg fun l _ => hU l
  have hlast : 0 ≤ if i.val < k then E else P+s*j'.toReal := by
    split
    · exact hE
    · exact add_nonneg hP (mul_nonneg hs ENNReal.toReal_nonneg)
  have he : (if i.val < k then ENNReal.ofReal E else ENNReal.ofReal P+ENNReal.ofReal s*j') =
      ENNReal.ofReal (if i.val < k then E else P+s*j'.toReal) := by
    split
    · rfl
    · rw [ENNReal.ofReal_add hP (mul_nonneg hs ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul hs,ENNReal.ofReal_toReal hj]
  rw [he,← ENNReal.ofReal_sum_of_nonneg fun l _ => hU l,← ENNReal.ofReal_add hS hlast,
    ← ENNReal.ofReal_mul hC] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (mul_nonneg hC (add_nonneg hS hlast))] at h'

end SigmaModel
