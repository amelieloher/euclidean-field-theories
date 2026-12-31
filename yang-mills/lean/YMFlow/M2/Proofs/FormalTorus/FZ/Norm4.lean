module

public import YMFlow.M2.Proofs.FormalTorus.FZ.Norm3
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04

/-!
# x.formaltorus, helper (copied from x.formalz): the anchored norm of the majorant of the formal average
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalTorus.FZ

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type}

theorem FN_eMG_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (G Ge : Fi → Fi → ℝ≥0∞) {g mG : ℝ≥0∞}
    (hG : ∀ x y, Ge x y ≤ g) (hGr : Lib.Majorant.RowBound (pos ∘ Sum.inl) (pos ∘ Sum.inl) ν G mG)
    (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) {M : ℝ≥0∞} (hM : 1 ≤ M) (hS : Lib.Majorant.RowBound pos pos ν S M)
    (Ψ Φ : Lib.Majorant.EF Fi Co N) {YB : ℝ≥0∞} (hY : Lib.Majorant.YBound pos ν Ψ YB) (D i : ℕ) (hΦ : Φ.DegLE D)
    (hΨ : Ψ.DegLE (i + 3)) :
    Lib.Majorant.FN pos ν (eMG G Ge S Ψ Φ) ≤
      ((D + i + 2 : ℕ) : ℝ≥0∞) ^ 2 * (M ^ (D + i + 1) * (Lib.Majorant.heatC D g * (D : ℝ≥0∞)) * mG * YB) * Lib.Majorant.FN pos ν Φ := by
  set D' := D + i + 1
  set K := M ^ D' * (Lib.Majorant.heatC D g * ((D : ℝ≥0∞) * Lib.Majorant.FN pos ν Φ)) * mG * YB
  have h1 : ∀ d, d ≤ D' → Lib.Majorant.AN pos ν 0 (eMG G Ge S Ψ Φ d) ≤ ((D' + 1 : ℕ) : ℝ≥0∞) * K := by
    intro d hd
    refine (AN_eMG_le pos hν G Ge hGr S Ψ Φ hY d).trans ?_
    calc ∑ a : Fin (d + 1), (∑' q : Fi × LieIdx N,
          Lib.Majorant.AN pos ν (pdist (pos (Sum.inl q.1)) 0) (Lib.Majorant.ebracket Ge S Φ q.1 q.2 a)) * mG * YB
        ≤ ∑ _a : Fin (d + 1), K := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_left (mul_le_mul_left ?_ _) _
          refine (Lib.Majorant.BN_le pos hν Ge hG S hS D Φ hΦ a).trans (mul_le_mul_left ?_ _)
          exact pow_le_pow_right₀ hM (by omega)
      _ = ((d + 1 : ℕ) : ℝ≥0∞) * K := by simp
      _ ≤ ((D' + 1 : ℕ) : ℝ≥0∞) * K := mul_le_mul_left (by exact_mod_cast (by omega : d + 1 ≤ D' + 1)) _
  rw [Lib.Majorant.FN_eq_sum pos ν D' _ (eMG_deg G Ge S Ψ Φ D i hΦ hΨ)]
  calc ∑ d ∈ Finset.range (D' + 1), Lib.Majorant.AN pos ν 0 (eMG G Ge S Ψ Φ d)
      ≤ ∑ _d ∈ Finset.range (D' + 1), ((D' + 1 : ℕ) : ℝ≥0∞) * K :=
        Finset.sum_le_sum fun d hd => h1 d (by simp at hd; omega)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, K, D']
        push_cast
        ring

theorem FN_eavg_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) {g mG M MJ YB : ℝ≥0∞}
    (hg : g ≠ ⊤) (hmG : mG ≠ ⊤) (hM : 1 ≤ M) (hM' : M ≠ ⊤) (hMJ : 1 ≤ MJ) (hMJ' : MJ ≠ ⊤) (hYB : YB ≠ ⊤) :
    ∀ j D : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (G Ge : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞)
      (SJ : Fi ⊕ Co → Co → ℝ≥0∞) (Ψ : ℕ → Lib.Majorant.EF Fi Co N) (Φ : Lib.Majorant.EF Fi Co N), (∀ x y, Ge x y ≤ g) →
      Lib.Majorant.RowBound (pos ∘ Sum.inl) (pos ∘ Sum.inl) ν G mG → Lib.Majorant.RowBound pos pos ν S M →
      Lib.Majorant.RowBound pos (pos ∘ Sum.inr) ν SJ MJ →
      (∀ i, i + 1 ≤ j → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos ν (Ψ (i + 1)) YB) → Φ.DegLE D →
      Lib.Majorant.FN (pos ∘ Sum.inr) ν (eavg G Ge S SJ Ψ j Φ) ≤ C * Lib.Majorant.FN pos ν Φ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro D
  rcases j with _ | j
  · refine ⟨MJ ^ D * Lib.Majorant.heatC D g, ENNReal.mul_ne_top (ENNReal.pow_ne_top hMJ') (Lib.Majorant.heatC_ne_top D hg), ?_⟩
    intro G Ge S SJ Ψ Φ hG hGr hS hSJ hΨ hΦ
    rw [eavg_zero]
    unfold Lib.Majorant.FN
    calc ∑' d, Lib.Majorant.AN (pos ∘ Sum.inr) ν 0 (Lib.Majorant.esubst SJ (Lib.Majorant.eheat Ge Φ d))
        ≤ ∑' d, MJ ^ D * Lib.Majorant.AN pos ν 0 (Lib.Majorant.eheat Ge Φ d) := by
          refine ENNReal.tsum_le_tsum fun d => (Lib.Majorant.AN_esubst_le pos _ hν 0 SJ hSJ _).trans ?_
          by_cases hd : d ≤ D
          · exact mul_le_mul_left (pow_le_pow_right₀ hMJ hd) _
          · rw [Lib.Majorant.eheat_zero_of Ge Φ d (fun e he => hΦ e (by omega)), Lib.Majorant.AN_zero, mul_zero, mul_zero]
      _ = MJ ^ D * Lib.Majorant.FN pos ν (Lib.Majorant.eheat Ge Φ) := ENNReal.tsum_mul_left
      _ ≤ MJ ^ D * (Lib.Majorant.heatC D g * Lib.Majorant.FN pos ν Φ) := mul_le_mul_right (Lib.Majorant.FN_eheat_le pos hν Ge hG D Φ hΦ) _
      _ = _ := by rw [← mul_assoc]; rfl
  · have hex : ∀ i : Fin (j + 1), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (G Ge : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞)
        (SJ : Fi ⊕ Co → Co → ℝ≥0∞) (Ψ : ℕ → Lib.Majorant.EF Fi Co N) (Φ : Lib.Majorant.EF Fi Co N), (∀ x y, Ge x y ≤ g) →
        Lib.Majorant.RowBound (pos ∘ Sum.inl) (pos ∘ Sum.inl) ν G mG → Lib.Majorant.RowBound pos pos ν S M →
        Lib.Majorant.RowBound pos (pos ∘ Sum.inr) ν SJ MJ →
        (∀ i', i' + 1 ≤ j - i → (Ψ (i' + 1)).DegLE (i' + 3) ∧ Lib.Majorant.YBound pos ν (Ψ (i' + 1)) YB) →
        Φ.DegLE (D + i + 1) → Lib.Majorant.FN (pos ∘ Sum.inr) ν (eavg G Ge S SJ Ψ (j - i) Φ) ≤ C * Lib.Majorant.FN pos ν Φ :=
      fun i => ih (j - i) (by omega) (D + i + 1)
    choose C hC hCb using hex
    set Kc : Fin (j + 1) → ℝ≥0∞ := fun i =>
      ((D + i + 2 : ℕ) : ℝ≥0∞) ^ 2 * (M ^ (D + i + 1) * (Lib.Majorant.heatC D g * (D : ℝ≥0∞)) * mG * YB)
    refine ⟨∑ i, C i * Kc i, ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (hC i) ?_, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top hM') (ENNReal.mul_ne_top (Lib.Majorant.heatC_ne_top D hg) (by simp)))
        hmG) hYB)
    intro G Ge S SJ Ψ Φ hG hGr hS hSJ hΨ hΦ
    have e1 : Lib.Majorant.FN (pos ∘ Sum.inr) ν (eavg G Ge S SJ Ψ (j + 1) Φ) =
        ∑ i : Fin (j + 1), Lib.Majorant.FN (pos ∘ Sum.inr) ν (eavg G Ge S SJ Ψ (j - i) (eMG G Ge S (Ψ (i + 1)) Φ)) := by
      unfold Lib.Majorant.FN Lib.Majorant.AN
      simp only [eavg_succ, Finset.mul_sum]
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine tsum_congr fun d => ?_
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    rw [e1, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hΨi := hΨ i (by omega)
    refine (hCb i G Ge S SJ Ψ _ hG hGr hS hSJ (fun i' hi' => hΨ i' (by omega))
      (eMG_deg G Ge S _ Φ D i hΦ hΨi.1)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right (FN_eMG_le pos hν G Ge hG hGr S hM hS _ Φ hΨi.2 D i hΦ hΨi.1) _

end YMFlow.M2.Proofs.FormalTorus.FZ
