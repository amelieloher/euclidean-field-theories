module

public import YMFlow.M2.Proofs.FormalTorus.ES.Brack
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04

/-!
# x.formaltorus, helper: the change of the formal average with the covariance of the expectations

`‖⟨f⟩_j^{Γp} - ⟨f⟩_j^Γ‖_{ν'} ≤ C δ ‖f‖_ν`, by induction on `j`: in (e.formalrec) the change of `𝓜 f` is `O(δ)` at the
rate `ν'` and enters the average with `Γp`; the change of the average is taken at `𝓜 f`, which is bounded at the rate
`ν`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory

namespace YMFlow.M2.Proofs.FormalTorus.ES

open YMFlow YMFlow.M2 FZ

variable {N : ℕ} {Fi Co : Type}

theorem RowBound_rate {X Y : Type} {posX : X → Pt ℤ} {posY : Y → Pt ℤ} {ν ν' : ℝ} (h : ν' ≤ ν) {S : X → Y → ℝ≥0∞}
    {M : ℝ≥0∞} (hS : Lib.Majorant.RowBound posX posY ν S M) : Lib.Majorant.RowBound posX posY ν' S M := fun u =>
  (ENNReal.tsum_le_tsum fun _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))) _).trans (hS u)

theorem YBound_rate {pos : Fi ⊕ Co → Pt ℤ} {ν ν' : ℝ} (h : ν' ≤ ν) {Ψ : Lib.Majorant.EF Fi Co N} {YB : ℝ≥0∞}
    (hY : Lib.Majorant.YBound pos ν Ψ YB) : Lib.Majorant.YBound pos ν' Ψ YB := fun e y α =>
  (ENNReal.tsum_le_tsum fun _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))) _).trans (hY e y α)

theorem FN_sum {X ι : Type} (I : Finset ι) (pos : X → Pt ℤ) (ν : ℝ) (P : ι → (d : ℕ) → Lib.Majorant.EK X N d) :
    Lib.Majorant.FN pos ν (fun d s => ∑ i ∈ I, P i d s) = ∑ i ∈ I, Lib.Majorant.FN pos ν (P i) := by
  unfold Lib.Majorant.FN Lib.Majorant.AN
  simp only [Finset.mul_sum]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact tsum_congr fun d => Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

/-- The constant of `FN_eMG_le`. -/
def eMC (D i : ℕ) (g mG M YB : ℝ≥0∞) : ℝ≥0∞ :=
  ((D + i + 2 : ℕ) : ℝ≥0∞) ^ 2 * (M ^ (D + i + 1) * (Lib.Majorant.heatC D g * (D : ℝ≥0∞)) * mG * YB)

theorem eMC_ne_top (D i : ℕ) {g mG M YB : ℝ≥0∞} (hg : g ≠ ⊤) (hmG : mG ≠ ⊤) (hM : M ≠ ⊤) (hYB : YB ≠ ⊤) :
    eMC D i g mG M YB ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top hM) (ENNReal.mul_ne_top (Lib.Majorant.heatC_ne_top D hg) (by simp))) hmG) hYB)

variable [DecidableEq Fi] [DecidableEq Co]

/-- Two covariances `Γp, Γ` of the expectations with the same majorants, `|Γp - Γ| ≤ δ e^{κ(|x| + |y|)}`, and the row
sums at the rate `ν`. -/
structure Two (pos : Fi ⊕ Co → Pt ℤ) (ν κ : ℝ) (δ : ℝ≥0∞) (Γ Γp : Fi → Fi → ℝ) (J : Fi → Co → ℝ)
    (G Ge : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (SJ : Fi ⊕ Co → Co → ℝ≥0∞)
    (g smax sJ M mG MJ : ℝ≥0∞) : Prop where
  hp : Dom pos Γ Γp J G Ge S SJ g smax sJ M mG
  h0 : Dom pos Γ Γ J G Ge S SJ g smax sJ M mG
  hE : ∀ x y, ‖Γp x y - Γ x y‖ₑ ≤ Er pos κ δ x y
  hδ : δ ≠ ⊤
  hG : Lib.Majorant.RowBound (pos ∘ Sum.inl) (pos ∘ Sum.inl) ν G mG
  hS : Lib.Majorant.RowBound pos pos ν S M
  hJ : Lib.Majorant.RowBound pos (pos ∘ Sum.inr) ν SJ MJ

variable {pos : Fi ⊕ Co → Pt ℤ} {ν ν' κ : ℝ} {δ : ℝ≥0∞} {Γ Γp : Fi → Fi → ℝ} {J : Fi → Co → ℝ}
  {G Ge : Fi → Fi → ℝ≥0∞} {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞}
  {g smax sJ M mG MJ YB : ℝ≥0∞}

/-- The change of the average at `f`. -/
def dA (Γ Γp : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) (j : ℕ) (f : MFam Fi Co N) :
    (d : ℕ) → Lib.Majorant.EK Co N d := fun d s => ‖formalAvgZPer Γ Γp J Y j f d s - formalAvgZPer Γ Γ J Y j f d s‖ₑ

/-- The weight zero: `S_J (T_1^{Γp} - T_1^Γ) f`. -/
theorem dA_zero (hν' : 0 ≤ ν') (hκ : 0 ≤ κ) (hr : ν' + 2 * κ ≤ ν)
    (hT : Two pos ν κ δ Γ Γp J G Ge S SJ g smax sJ M mG MJ) (hMJ : 1 ≤ MJ) (Y : ℕ → MFam Fi Co N)
    (f : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (h : ∀ d s, ‖f d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D)
    (hF : Lib.Majorant.FN pos ν Φ ≠ ⊤) :
    Lib.Majorant.FN (pos ∘ Sum.inr) ν' (dA Γ Γp J Y 0 f) ≤ MJ ^ D * (D * Lib.Majorant.heatC D (g + 1)) * (δ * Lib.Majorant.FN pos ν Φ) := by
  have hF0 : Lib.Majorant.FN pos 0 Φ ≠ ⊤ := ne_top_of_le_ne_top hF (FN_rate pos (by linarith) Φ)
  have h1 : ∀ d s, dA Γ Γp J Y 0 f d s ≤ Lib.Majorant.esubst SJ (dheat Ge (Er pos κ δ) Φ d) s := fun d s => by
    unfold dA
    rw [avgPer_zero, avgPer_zero]
    exact gauss_diff hT.hp hT.h0 hT.hE f Φ h hΦ hF0 d s
  refine (Lib.Majorant.FN_mono _ ν' h1).trans ?_
  unfold Lib.Majorant.FN
  calc ∑' d, Lib.Majorant.AN (pos ∘ Sum.inr) ν' 0 (Lib.Majorant.esubst SJ (dheat Ge (Er pos κ δ) Φ d))
      ≤ ∑' d, MJ ^ D * Lib.Majorant.AN pos ν' 0 (dheat Ge (Er pos κ δ) Φ d) := by
        refine ENNReal.tsum_le_tsum fun d =>
          (Lib.Majorant.AN_esubst_le pos _ hν' 0 SJ (RowBound_rate (by linarith) hT.hJ) _).trans ?_
        by_cases hd : d ≤ D
        · exact mul_le_mul_left (pow_le_pow_right₀ hMJ hd) _
        · rw [dheat_zero_of Ge _ Φ d (fun e he => hΦ e (by omega)), Lib.Majorant.AN_zero, mul_zero, mul_zero]
    _ = MJ ^ D * Lib.Majorant.FN pos ν' (dheat Ge (Er pos κ δ) Φ) := ENNReal.tsum_mul_left
    _ ≤ MJ ^ D * (δ * D * (Lib.Majorant.heatC D (g + 1) * Lib.Majorant.FN pos ν Φ)) :=
        mul_le_mul_right (FN_dheat_le pos hν' hκ hr Ge hT.hp.hg δ D Φ hΦ) _
    _ = _ := by unfold Lib.Majorant.FN; ring

/-- The split of one term of the recursion: the change of `𝓜 f` and the change of the average at `𝓜 f`. -/
theorem dA_split (hκ : 0 ≤ κ) (hν' : 0 ≤ ν') (hr : ν' + 2 * κ ≤ ν)
    (hT : Two pos ν κ δ Γ Γp J G Ge S SJ g smax sJ M mG MJ) (hYB : YB ≠ ⊤) (Y : ℕ → MFam Fi Co N)
    (Ψ : ℕ → Lib.Majorant.EF Fi Co N) (hYΨ : ∀ i d s, ‖Y i d s‖ₑ ≤ Ψ i d s) (j i : ℕ) (hij : i ≤ j)
    (hΨ : ∀ i, i + 1 ≤ j + 1 → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos ν (Ψ (i + 1)) YB)
    (f : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (h : ∀ d s, ‖f d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D)
    (hF : Lib.Majorant.FN pos ν Φ ≠ ⊤) (d : ℕ) (s : Fin d → Co × LieIdx N) :
    ‖formalAvgZPer Γ Γp J Y (j - i) (mgPer Γ Γp J (Y (i + 1)) f) d s -
        formalAvgZPer Γ Γ J Y (j - i) (mgPer Γ Γ J (Y (i + 1)) f) d s‖ₑ ≤
      eavg G Ge S SJ Ψ (j - i) (dMG G Ge (Er pos κ δ) S (Ψ (i + 1)) Φ) d s +
        dA Γ Γp J Y (j - i) (mgPer Γ Γ J (Y (i + 1)) f) d s := by
  have h0ν : 0 ≤ ν := by linarith
  have hF0 : Lib.Majorant.FN pos 0 Φ ≠ ⊤ := ne_top_of_le_ne_top hF (FN_rate pos h0ν Φ)
  have hi := hΨ i (by omega)
  have hi0 := YBound_rate h0ν hi.2
  set Q := mgPer Γ Γp J (Y (i + 1)) f - mgPer Γ Γ J (Y (i + 1)) f
  have hQ : ∀ d s, ‖Q d s‖ₑ ≤ dMG G Ge (Er pos κ δ) S (Ψ (i + 1)) Φ d s := fun d s =>
    MG_diff hT.hp hT.h0 hT.hE _ _ (hYΨ _) hi0 hYB f Φ h hΦ hF0 d s
  have hP : ∀ d s, ‖mgPer Γ Γ J (Y (i + 1)) f d s‖ₑ ≤ eMG G Ge S (Ψ (i + 1)) Φ d s := fun d s =>
    MG_le Γ Γ G Ge hT.h0.hG hT.h0.hGe J S hT.h0.hS _ f _ Φ (hYΨ _) h d s
  have hQF : Lib.Majorant.FN pos 0 (dMG G Ge (Er pos κ δ) S (Ψ (i + 1)) Φ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ ((FN_rate pos hν' _).trans (FN_dMG_le pos hν' hκ hr G Ge hT.hp.hg
      (RowBound_rate (by linarith) hT.hG) δ S hT.hp.hM (RowBound_rate (by linarith) hT.hS) _ Φ
      (YBound_rate (by linarith) hi.2) D i hΦ hi.1))
    exact ENNReal.mul_ne_top (dMC_ne_top D i hT.hp.hg' hT.hp.hmG' hT.hp.hM' hYB) (ENNReal.mul_ne_top hT.hδ hF)
  have hadd := avg_add hT.hp Y Ψ hYΨ hYB (j - i)
    (fun i' hi' => ⟨(hΨ i' (by omega)).1, YBound_rate h0ν (hΨ i' (by omega)).2⟩)
    (mgPer Γ Γ J (Y (i + 1)) f) Q _ _ (D + i + 1) hP hQ (eMG_deg G Ge S _ Φ D i hΦ hi.1)
    (dMG_deg G Ge _ S _ Φ D i hΦ hi.1) (eMG_FN_ne_top hT.hp hi0 hYB hΦ hi.1 hF0) hQF
  have e : mgPer Γ Γp J (Y (i + 1)) f = mgPer Γ Γ J (Y (i + 1)) f + Q := (add_sub_cancel _ _).symm
  rw [e, hadd]
  simp only [Pi.add_apply]
  rw [add_comm (formalAvgZPer Γ Γp J Y (j - i) (mgPer Γ Γ J (Y (i + 1)) f) d s), add_sub_assoc]
  refine (enorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact avg_le Γ Γp G Ge hT.hp.hG hT.hp.hGe J S hT.hp.hS SJ hT.hp.hSJ Y Ψ hYΨ (j - i) Q _ hQ d s

/-- The bound of the terms of one step, from the constants of the shorter averages. -/
theorem dA_step (hκ : 0 ≤ κ) (hν' : 0 ≤ ν') (hr : ν' + 2 * κ ≤ ν)
    (hT : Two pos ν κ δ Γ Γp J G Ge S SJ g smax sJ M mG MJ) (hYB : YB ≠ ⊤) (Y : ℕ → MFam Fi Co N)
    (Ψ : ℕ → Lib.Majorant.EF Fi Co N) (hYΨ : ∀ i d s, ‖Y i d s‖ₑ ≤ Ψ i d s) (j : ℕ)
    (hΨ : ∀ i, i + 1 ≤ j + 1 → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos ν (Ψ (i + 1)) YB)
    (f : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (h : ∀ d s, ‖f d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D)
    (hF : Lib.Majorant.FN pos ν Φ ≠ ⊤) (C1 C2 : Fin (j + 1) → ℝ≥0∞)
    (h1 : ∀ i : Fin (j + 1), Lib.Majorant.FN (pos ∘ Sum.inr) ν' (eavg G Ge S SJ Ψ (j - i)
      (dMG G Ge (Er pos κ δ) S (Ψ (i + 1)) Φ)) ≤ C1 i * Lib.Majorant.FN pos ν' (dMG G Ge (Er pos κ δ) S (Ψ (i + 1)) Φ))
    (h2 : ∀ i : Fin (j + 1), Lib.Majorant.FN (pos ∘ Sum.inr) ν' (dA Γ Γp J Y (j - i) (mgPer Γ Γ J (Y (i + 1)) f)) ≤
      C2 i * (δ * Lib.Majorant.FN pos ν (eMG G Ge S (Ψ (i + 1)) Φ))) :
    Lib.Majorant.FN (pos ∘ Sum.inr) ν' (dA Γ Γp J Y (j + 1) f) ≤
      (∑ i : Fin (j + 1), (C1 i * dMC D i g mG M YB + C2 i * eMC D i g mG M YB)) * (δ * Lib.Majorant.FN pos ν Φ) := by
  have h0ν : 0 ≤ ν := by linarith
  have e1 : ∀ d s, dA Γ Γp J Y (j + 1) f d s ≤ ∑ i : Fin (j + 1),
      (eavg G Ge S SJ Ψ (j - i) (dMG G Ge (Er pos κ δ) S (Ψ (i + 1)) Φ) +
        dA Γ Γp J Y (j - i) (mgPer Γ Γ J (Y (i + 1)) f)) d s := fun d s => by
    unfold dA
    rw [avgPer_succ, avgPer_succ, ← neg_add_eq_sub, neg_neg, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Lib.Majorant.enorm_sum_le_of _ fun i => ?_
    rw [enorm_sub_rev]
    exact dA_split hκ hν' hr hT hYB Y Ψ hYΨ j i (by omega) hΨ f Φ h hΦ hF d s
  refine (Lib.Majorant.FN_mono _ ν' e1).trans ?_
  rw [FN_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hΨ i (by omega)
  rw [Lib.Majorant.FN_add, add_mul]
  refine add_le_add ((h1 i).trans ?_) ((h2 i).trans ?_)
  · rw [mul_assoc]
    exact mul_le_mul_right (FN_dMG_le pos hν' hκ hr G Ge hT.hp.hg (RowBound_rate (by linarith) hT.hG) δ S
      hT.hp.hM (RowBound_rate (by linarith) hT.hS) _ Φ (YBound_rate (by linarith) hi.2) D i hΦ hi.1) _
  · rw [mul_assoc, mul_left_comm (eMC D i g mG M YB) δ]
    exact mul_le_mul_right (mul_le_mul_right
      (FN_eMG_le pos h0ν G Ge hT.hp.hg hT.hG S hT.hp.hM hT.hS _ Φ hi.2 D i hΦ hi.1) _) _

/-- **The change of the formal average** with the covariance of the expectations: the constant depends only on the
constants of the majorants, the weight and the degree. -/
theorem dA_le (N : ℕ) (pos : Fi ⊕ Co → Pt ℤ) (hκ : 0 ≤ κ) (hν' : 0 ≤ ν') (hr : ν' + 2 * κ ≤ ν) (hg : g ≠ ⊤)
    (hmG : mG ≠ ⊤) (hM : 1 ≤ M) (hM' : M ≠ ⊤) (hMJ : 1 ≤ MJ) (hMJ' : MJ ≠ ⊤) (hYB : YB ≠ ⊤) :
    ∀ j D : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (δ : ℝ≥0∞) (Γ Γp : Fi → Fi → ℝ) (J : Fi → Co → ℝ)
      (G Ge : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (SJ : Fi ⊕ Co → Co → ℝ≥0∞)
      (Y : ℕ → MFam Fi Co N) (Ψ : ℕ → Lib.Majorant.EF Fi Co N) (f : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N),
      Two pos ν κ δ Γ Γp J G Ge S SJ g smax sJ M mG MJ → (∀ i d s, ‖Y i d s‖ₑ ≤ Ψ i d s) →
      (∀ i, i + 1 ≤ j → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos ν (Ψ (i + 1)) YB) →
      (∀ d s, ‖f d s‖ₑ ≤ Φ d s) → Φ.DegLE D → Lib.Majorant.FN pos ν Φ ≠ ⊤ →
      Lib.Majorant.FN (pos ∘ Sum.inr) ν' (dA Γ Γp J Y j f) ≤ C * (δ * Lib.Majorant.FN pos ν Φ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro D
  have hg1 : g + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hg, ENNReal.one_ne_top⟩
  rcases j with _ | j
  · refine ⟨MJ ^ D * (D * Lib.Majorant.heatC D (g + 1)), ENNReal.mul_ne_top (ENNReal.pow_ne_top hMJ')
      (ENNReal.mul_ne_top (by simp) (Lib.Majorant.heatC_ne_top D hg1)), ?_⟩
    intro δ Γ Γp J G Ge S SJ Y Ψ f Φ hT _ _ h hΦ hF
    exact dA_zero hν' hκ hr hT hMJ Y f Φ h hΦ hF
  · choose C1 hC1 hb1 using fun i : Fin (j + 1) =>
      FN_eavg_le (N := N) pos hν' hg hmG hM hM' hMJ hMJ' hYB (j - i) (D + i + 1)
    choose C2 hC2 hb2 using fun i : Fin (j + 1) => ih (j - i) (by omega) (D + i + 1)
    refine ⟨∑ i, (C1 i * dMC D i g mG M YB + C2 i * eMC D i g mG M YB), ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (hC1 i) (dMC_ne_top D i hg hmG hM' hYB),
        ENNReal.mul_ne_top (hC2 i) (eMC_ne_top D i hg hmG hM' hYB)⟩, ?_⟩
    intro δ Γ Γp J G Ge S SJ Y Ψ f Φ hT hYΨ hΨ h hΦ hF
    have hle : ν' ≤ ν := by linarith
    refine dA_step hκ hν' hr hT hYB Y Ψ hYΨ j hΨ f Φ h hΦ hF C1 C2 (fun i => ?_) fun i => ?_
    · exact hb1 i G Ge S SJ Ψ _ hT.hp.hg (RowBound_rate hle hT.hG) (RowBound_rate hle hT.hS)
        (RowBound_rate hle hT.hJ) (fun i' hi' => ⟨(hΨ i' (by omega)).1, YBound_rate hle (hΨ i' (by omega)).2⟩)
        (dMG_deg G Ge _ S _ Φ D i hΦ (hΨ i (by omega)).1)
    · have hi := hΨ i (by omega)
      refine hb2 i δ Γ Γp J G Ge S SJ Y Ψ _ _ hT hYΨ (fun i' hi' => hΨ i' (by omega))
        (fun d s => MG_le Γ Γ G Ge hT.h0.hG hT.h0.hGe J S hT.h0.hS _ f _ Φ (hYΨ _) h d s)
        (eMG_deg G Ge S _ Φ D i hΦ hi.1) (ne_top_of_le_ne_top ?_
          (FN_eMG_le pos (by linarith) G Ge hT.hp.hg hT.hG S hT.hp.hM hT.hS _ Φ hi.2 D i hΦ hi.1))
      exact ENNReal.mul_ne_top (eMC_ne_top D i hg hmG hM' hYB) hF

end YMFlow.M2.Proofs.FormalTorus.ES
