module

public import YMFlow.M2.Proofs.FormalZ.YMaj
public import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Series.Series01

/-!
# x.formalz, helper: the pointwise majorant of the vertices satisfies `YBound`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The constant of `YBound` for `Yr`. -/
def YBr (N : ℕ) (C r : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ e ∈ Finset.range k, ((e : ℝ≥0∞) + 1) * ENNReal.ofReal C *
    ((Fintype.card (LieIdx N) : ℝ≥0∞) * (8 * ENNReal.ofReal (Lib.Misc.Sp (r / (2 * k))))) ^ e

theorem YBr_ne_top (N : ℕ) (C r : ℝ) (k : ℕ) : YBr N C r k ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)))

theorem real_term_le {r C δ : ℝ} (hC : 0 ≤ C) (hr : 0 < r) {k e : ℕ} (hk : 1 ≤ k) (hek : e ≤ k) (hδ : δ = r / (2 * k))
    {dl D : ℕ} (a : Fin e → ℕ) (hdl : dl ≤ D) (ha : ∀ i, a i ≤ D) :
    Real.exp (r / 2 * dl) * (C * Real.exp (-(r * D))) ≤ C * Real.exp (-(δ * ∑ i, (a i : ℝ))) := by
  have hsum : ∑ i, (a i : ℝ) ≤ k * D := by
    have h1 : ∑ i, (a i : ℝ) ≤ ∑ _i : Fin e, (D : ℝ) := Finset.sum_le_sum fun i _ => by exact_mod_cast ha i
    have h2 : (e : ℝ) ≤ k := by exact_mod_cast hek
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδk : δ * k = r / 2 := by rw [hδ]; field_simp
  have hdl' : (dl : ℝ) ≤ D := by exact_mod_cast hdl
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hδ0]

theorem ybound_Yr {b : ℕ} (hb : b ≠ 0) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    Lib.Majorant.YBound (posZ b) (r / 2) (Yr (N := N) b C r k) (YBr N C r k) := by
  intro e y α
  unfold Lib.Majorant.edfine
  by_cases he : e + 1 ≤ k
  · rw [esym_eq_of_symm _ (Yr_symm b C r k (e + 1))]
    set δ := r / (2 * k) with hδ
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hterm : ∀ s : Fin e → MSlot (FineZ b) (Link ℤ) N,
        ENNReal.ofReal (Real.exp (r / 2 * Lib.Majorant.dlt (posZ b) y s)) *
          (((e : ℝ≥0∞) + 1) * Yr b C r k (e + 1) (Fin.cons (Sum.inl y, α) s)) ≤
        ((e : ℝ≥0∞) + 1) * ENNReal.ofReal C *
          ∏ i, ENNReal.ofReal (Real.exp (-(δ * pdist (posZ b (Sum.inl y)) (posZ b (s i).1)))) := by
      intro s
      set v : Fin (e + 1) → FineZ b ⊕ Link ℤ :=
        fun i => (Fin.cons (Sum.inl y, α) s : Fin (e + 1) → MSlot (FineZ b) (Link ℤ) N) i |>.1
      have hv : ∀ i : Fin e, pdist (posZ b (Sum.inl y)) (posZ b (s i).1) ≤ posDiam (posZ b) v := by
        intro i
        have := Lib.Majorant.pdist_le_posDiam (posZ b) v 0 i.succ
        simpa [v] using this
      have hdlt : Lib.Majorant.dlt (posZ b) y s ≤ posDiam (posZ b) v := Finset.sup_le fun i _ => hv i
      have hR := real_term_le hC hr hk (by omega) hδ _ hdlt hv
      simp only [Yr, show e + 1 ≠ 0 by omega, if_false, if_pos he]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
        mul_assoc, ← ENNReal.ofReal_mul hC, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_of_le_of_eq hR ?_))
      congr 2
      simp [Finset.mul_sum, Finset.sum_neg_distrib]
    calc _ ≤ ∑' s : Fin e → MSlot (FineZ b) (Link ℤ) N, ((e : ℝ≥0∞) + 1) * ENNReal.ofReal C *
          ∏ i, ENNReal.ofReal (Real.exp (-(δ * pdist (posZ b (Sum.inl y)) (posZ b (s i).1)))) :=
          ENNReal.tsum_le_tsum hterm
      _ = ((e : ℝ≥0∞) + 1) * ENNReal.ofReal C * (∑' u : MSlot (FineZ b) (Link ℤ) N,
          ENNReal.ofReal (Real.exp (-(δ * pdist (posZ b (Sum.inl y)) (posZ b u.1))))) ^ e := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          have h := Lib.Series.tsum_pi_prod (β := MSlot (FineZ b) (Link ℤ) N) e (fun _ u => ENNReal.ofReal
            (Real.exp (-(δ * pdist (posZ b (Sum.inl y)) (posZ b u.1)))))
          simpa [Finset.prod_const] using h
      _ ≤ ((e : ℝ≥0∞) + 1) * ENNReal.ofReal C *
          ((Fintype.card (LieIdx N) : ℝ≥0∞) * (8 * ENNReal.ofReal (Lib.Misc.Sp δ))) ^ e :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (slot_sum_le hb hδ0 _) e)
      _ ≤ YBr N C r k :=
          Finset.single_le_sum (f := fun e : ℕ => ((e : ℝ≥0∞) + 1) * ENNReal.ofReal C *
            (((Fintype.card (LieIdx N) : ℝ≥0∞) * (8 * ENNReal.ofReal (Lib.Misc.Sp (r / (2 * k))))) ^ e))
            (fun _ _ => zero_le) (Finset.mem_range.2 (show e < k by omega))
  · have h0 : Yr (N := N) b C r k (e + 1) = 0 := Yr_deg b C r k (e + 1) (by omega)
    simp [h0, Lib.Majorant.esym_zero]

theorem YBound_mono {Fi Co : Type} (pos : Fi ⊕ Co → Pt ℤ) {r r' : ℝ} (hr : r ≤ r') {Ψ : Lib.Majorant.EF Fi Co N}
    {YB : ℝ≥0∞} (h : Lib.Majorant.YBound pos r' Ψ YB) : Lib.Majorant.YBound pos r Ψ YB := by
  intro e y α
  refine le_trans (ENNReal.tsum_le_tsum fun s => mul_le_mul' ?_ le_rfl) (h e y α)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))

end YMFlow.M2.Proofs.FormalZ
