module

public import YMFlow.M2.Proofs.FormalTorus.ES.Heat
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc14

/-!
# x.formaltorus, helper: the change of `f_{[x]}` and of `𝓜_Y f` with the covariance of the expectations
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory

namespace YMFlow.M2.Proofs.FormalTorus.ES

open YMFlow YMFlow.M2 FZ

variable {N : ℕ} {Fi Co : Type}

/-- The majorant of the change of `f_{[x]}`. -/
def dBr (Ge E : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (P : Lib.Majorant.EF Fi Co N) (x : Fi) (α : LieIdx N) :
    Lib.Majorant.EF Fi Co N := fun d => Lib.Majorant.esubst S (dheat Ge E (Lib.Majorant.edfine P x α) d)

/-- The majorant of the change of `𝓜_Y f`. -/
def dMG (G Ge E : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (Y P : Lib.Majorant.EF Fi Co N) : Lib.Majorant.EF Fi Co N := fun d =>
  Lib.Majorant.esym (Lib.Majorant.ejoin G (dBr Ge E S P) Y d)

theorem dMG_deg (G Ge E : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (Y P : Lib.Majorant.EF Fi Co N) (D i : ℕ)
    (hP : P.DegLE D) (hY : Y.DegLE (i + 3)) : (dMG G Ge E S Y P).DegLE (D + i + 1) := by
  intro d hd
  have h0 : Lib.Majorant.ejoin G (dBr Ge E S P) Y d = 0 := by
    funext s
    refine Finset.sum_eq_zero fun a _ => ENNReal.tsum_eq_zero.2 fun t => ?_
    by_cases ha : D ≤ (a : ℕ)
    · have h1 : dBr Ge E S P t.1 t.2.2 a = 0 := by
        show Lib.Majorant.esubst S (dheat Ge E (Lib.Majorant.edfine P t.1 t.2.2) a) = 0
        rw [dheat_zero_of Ge E _ a (fun e he => Lib.Majorant.edfine_zero_of P _ _ e (hP _ (by omega))), Lib.Majorant.esubst_zero]
      simp [h1]
    · have h1 : Lib.Majorant.edfine Y t.2.1 t.2.2 (d - a) = 0 := Lib.Majorant.edfine_zero_of Y _ _ _ (hY _ (by omega))
      simp [h1]
  show Lib.Majorant.esym _ = 0
  rw [h0, Lib.Majorant.esym_zero]

/-! ## Norms -/

theorem dBN_le (pos : Fi ⊕ Co → Pt ℤ) {ν ν' κ : ℝ} (hν' : 0 ≤ ν') (hκ : 0 ≤ κ) (h : ν' + 2 * κ ≤ ν)
    (Ge : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞} (hG : ∀ x y, Ge x y ≤ g) (δ : ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞)
    {M : ℝ≥0∞} (hS : Lib.Majorant.RowBound pos pos ν' S M) (D : ℕ) (Φ : Lib.Majorant.EF Fi Co N) (hΦ : Φ.DegLE D) (a : ℕ) :
    ∑' q : Fi × LieIdx N, Lib.Majorant.AN pos ν' (pdist (pos (Sum.inl q.1)) 0) (dBr Ge (Er pos κ δ) S Φ q.1 q.2 a) ≤
      M ^ a * (δ * D * (Lib.Majorant.heatC D (g + 1) * ((D : ℝ≥0∞) * Lib.Majorant.FN pos ν Φ))) := by
  unfold dBr Lib.Majorant.heatC
  calc ∑' q : Fi × LieIdx N, Lib.Majorant.AN pos ν' (pdist (pos (Sum.inl q.1)) 0)
        (Lib.Majorant.esubst S (dheat Ge (Er pos κ δ) (Lib.Majorant.edfine Φ q.1 q.2) a))
      ≤ ∑' q : Fi × LieIdx N, M ^ a * (δ * D * ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * (g + 1)) ^ k *
          Lib.Majorant.AN pos ν (pdist (pos (Sum.inl q.1)) 0) (Lib.Majorant.edfine Φ q.1 q.2 (a + 2 * k))) :=
        ENNReal.tsum_le_tsum fun q => (Lib.Majorant.AN_esubst_le pos pos hν' _ S hS _).trans
          (mul_le_mul_right (AN_dheat_le pos hν' hκ h _ Ge hG δ D _ (Lib.Majorant.edfine_deg Φ D hΦ q.1 q.2) a) _)
    _ = M ^ a * (δ * D * ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * (g + 1)) ^ k *
          ∑' q : Fi × LieIdx N, Lib.Majorant.AN pos ν (pdist (pos (Sum.inl q.1)) 0) (Lib.Majorant.edfine Φ q.1 q.2 (a + 2 * k))) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        congr 2
        exact Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left
    _ ≤ M ^ a * (δ * D * ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * (g + 1)) ^ k *
          ((D : ℝ≥0∞) * Lib.Majorant.FN pos ν Φ)) := by
        refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun k _ => mul_le_mul_right ?_ _) _) _
        refine (Lib.Majorant.AN_edfine_le pos ν Φ (a + 2 * k)).trans ?_
        have h := Lib.Majorant.natmul_AN_le_FN pos ν D Φ hΦ (a + 2 * k + 1)
        push_cast at h ⊢
        exact h
    _ = _ := by rw [Finset.sum_mul]

/-- The constant of `FN_dMG_le`. -/
def dMC (D i : ℕ) (g mG M YB : ℝ≥0∞) : ℝ≥0∞ :=
  ((D + i + 2 : ℕ) : ℝ≥0∞) ^ 2 * (M ^ (D + i + 1) * (D * (Lib.Majorant.heatC D (g + 1) * (D : ℝ≥0∞))) * mG * YB)

theorem dMC_ne_top (D i : ℕ) {g mG M YB : ℝ≥0∞} (hg : g ≠ ⊤) (hmG : mG ≠ ⊤) (hM : M ≠ ⊤) (hYB : YB ≠ ⊤) :
    dMC D i g mG M YB ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top hM) (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
      (Lib.Majorant.heatC_ne_top D (ENNReal.add_ne_top.2 ⟨hg, ENNReal.one_ne_top⟩)) (by simp)))) hmG) hYB)

theorem FN_dMG_le (pos : Fi ⊕ Co → Pt ℤ) {ν ν' κ : ℝ} (hν' : 0 ≤ ν') (hκ : 0 ≤ κ) (h : ν' + 2 * κ ≤ ν)
    (G Ge : Fi → Fi → ℝ≥0∞) {g mG : ℝ≥0∞} (hG : ∀ x y, Ge x y ≤ g)
    (hGr : Lib.Majorant.RowBound (pos ∘ Sum.inl) (pos ∘ Sum.inl) ν' G mG) (δ : ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞)
    {M : ℝ≥0∞} (hM : 1 ≤ M) (hS : Lib.Majorant.RowBound pos pos ν' S M) (Ψ Φ : Lib.Majorant.EF Fi Co N) {YB : ℝ≥0∞}
    (hY : Lib.Majorant.YBound pos ν' Ψ YB) (D i : ℕ) (hΦ : Φ.DegLE D) (hΨ : Ψ.DegLE (i + 3)) :
    Lib.Majorant.FN pos ν' (dMG G Ge (Er pos κ δ) S Ψ Φ) ≤ dMC D i g mG M YB * (δ * Lib.Majorant.FN pos ν Φ) := by
  set D' := D + i + 1
  set K := M ^ D' * (δ * D * (Lib.Majorant.heatC D (g + 1) * ((D : ℝ≥0∞) * Lib.Majorant.FN pos ν Φ))) * mG * YB
  have h1 : ∀ d, d ≤ D' → Lib.Majorant.AN pos ν' 0 (dMG G Ge (Er pos κ δ) S Ψ Φ d) ≤ ((D' + 1 : ℕ) : ℝ≥0∞) * K := by
    intro d hd
    refine ((Lib.Majorant.AN_esym_le pos ν' 0 _).trans
      (Lib.Majorant.AN_ejoin_le pos hν' G hGr (dBr Ge (Er pos κ δ) S Φ) Ψ hY d)).trans ?_
    calc ∑ a : Fin (d + 1), (∑' q : Fi × LieIdx N,
          Lib.Majorant.AN pos ν' (pdist (pos (Sum.inl q.1)) 0) (dBr Ge (Er pos κ δ) S Φ q.1 q.2 a)) * mG * YB
        ≤ ∑ _a : Fin (d + 1), K := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_left (mul_le_mul_left ?_ _) _
          refine (dBN_le pos hν' hκ h Ge hG δ S hS D Φ hΦ a).trans (mul_le_mul_left ?_ _)
          exact pow_le_pow_right₀ hM (by omega)
      _ = ((d + 1 : ℕ) : ℝ≥0∞) * K := by simp
      _ ≤ ((D' + 1 : ℕ) : ℝ≥0∞) * K := mul_le_mul_left (by exact_mod_cast (by omega : d + 1 ≤ D' + 1)) _
  rw [Lib.Majorant.FN_eq_sum pos ν' D' _ (dMG_deg G Ge _ S Ψ Φ D i hΦ hΨ)]
  calc ∑ d ∈ Finset.range (D' + 1), Lib.Majorant.AN pos ν' 0 (dMG G Ge (Er pos κ δ) S Ψ Φ d)
      ≤ ∑ _d ∈ Finset.range (D' + 1), ((D' + 1 : ℕ) : ℝ≥0∞) * K :=
        Finset.sum_le_sum fun d hd => h1 d (by simp at hd; omega)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, K, D', dMC]
        push_cast
        ring

/-! ## Domination -/

theorem subst_diff {X : Type} (σ : Fi ⊕ Co → X → ℝ) (S : Fi ⊕ Co → X → ℝ≥0∞) (hS : ∀ u v, ‖σ u v‖ₑ ≤ S u v)
    {d : ℕ} (F F' : MKern Fi Co N d) (Ψ : Lib.Majorant.EK (Fi ⊕ Co) N d) (h : ∀ s, ‖F s - F' s‖ₑ ≤ Ψ s)
    (s : Fin d → X × LieIdx N)
    (h1 : Summable fun e : Fin d → Fi ⊕ Co => (∏ i, σ (e i) (s i).1) * F (fun i => (e i, (s i).2)))
    (h2 : Summable fun e : Fin d → Fi ⊕ Co => (∏ i, σ (e i) (s i).1) * F' (fun i => (e i, (s i).2))) :
    ‖(∑' e : Fin d → Fi ⊕ Co, (∏ i, σ (e i) (s i).1) * F (fun i => (e i, (s i).2))) -
      ∑' e : Fin d → Fi ⊕ Co, (∏ i, σ (e i) (s i).1) * F' (fun i => (e i, (s i).2))‖ₑ ≤ Lib.Majorant.esubst S Ψ s := by
  rw [← Summable.tsum_sub h1 h2]
  refine Lib.Majorant.enorm_tsum_le_of fun e => ?_
  rw [← mul_sub]
  exact Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_prod_le_of _ fun _ => hS _ _) (h _)

variable [DecidableEq Fi] [DecidableEq Co]
variable {pos : Fi ⊕ Co → Pt ℤ} {Γ Γp : Fi → Fi → ℝ} {J : Fi → Co → ℝ} {G Ge E : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

theorem bracket_diff (hp : Dom pos Γ Γp J G Ge S SJ g smax sJ M mG) (h0 : Dom pos Γ Γ J G Ge S SJ g smax sJ M mG)
    (hE : ∀ x y, ‖Γp x y - Γ x y‖ₑ ≤ E x y) (P : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s)
    {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (x : Fi) (α : LieIdx N) (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    ‖MFam.bracket Γp J P x α d s - MFam.bracket Γ J P x α d s‖ₑ ≤ dBr Ge E S Φ x α d s := by
  have hx := Lib.Majorant.dfine_le P Φ h x α
  have hxd := Lib.Majorant.edfine_deg Φ D hΦ x α
  have hxF := Lib.Majorant.FN_edfine_ne_top pos hΦ hF x α
  have c1 := bracket_conds hp _ _ hx hxd hxF d s
  have c2 := bracket_conds h0 _ _ hx hxd hxF d s
  set B := dBr Ge E S Φ x α d s
  by_cases hB : B = ⊤
  · rw [hB]; exact le_top
  unfold MFam.bracket
  rw [← intervalIntegral.integral_sub c1.1 c2.1]
  have hpt : ∀ ϑ ∈ Set.uIoc (0 : ℝ) 1, ‖MKern.substSlots (slotTheta J ϑ)
      (MFam.heat Γp (1 - ϑ ^ 2) (MFam.dfine P x α) d) s - MKern.substSlots (slotTheta J ϑ)
      (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine P x α) d) s‖ ≤ B.toReal := by
    intro ϑ hϑ
    rw [Set.uIoc_of_le zero_le_one] at hϑ
    have hϑ' : ϑ ∈ Set.Icc (0 : ℝ) 1 := ⟨hϑ.1.le, hϑ.2⟩
    refine (Lib.Majorant.enorm_le_iff_norm_le_toReal hB).1 ?_
    exact subst_diff (slotTheta J ϑ) S (hp.hS ϑ hϑ') _ _ _
      (heat_diff pos Γp Γ Ge E hp.hGe h0.hGe hE hp.hg hp.hg' _ _ hx hxd hxF (Lib.Misc.one_sub_sq_abs hϑ') d) s
      (c1.2 ϑ hϑ').of_abs (c2.2 ϑ hϑ').of_abs
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_one, mul_one] at h2
  exact (Lib.Majorant.enorm_le_iff_norm_le_toReal hB).2 h2

theorem MG_diff (hp : Dom pos Γ Γp J G Ge S SJ g smax sJ M mG) (h0 : Dom pos Γ Γ J G Ge S SJ g smax sJ M mG)
    (hE : ∀ x y, ‖Γp x y - Γ x y‖ₑ ≤ E x y) (Y : MFam Fi Co N) (Ψ : Lib.Majorant.EF Fi Co N) (hY : ∀ d s, ‖Y d s‖ₑ ≤ Ψ d s)
    {YB : ℝ≥0∞} (hYB : Lib.Majorant.YBound pos 0 Ψ YB) (hYB' : YB ≠ ⊤) (P : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N)
    (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (d : ℕ)
    (s : Fin d → MSlot Fi Co N) :
    ‖(mgPer Γ Γp J Y P - mgPer Γ Γ J Y P) d s‖ₑ ≤ dMG G Ge E S Ψ Φ d s := by
  unfold mgPer
  simp only [Pi.sub_apply]
  rw [← Pi.sub_apply, ← sym_sub]
  refine Lib.Majorant.msym_le _ _ (fun s => ?_) s
  simp only [Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Lib.Majorant.enorm_sum_le_of _ fun a => ?_
  rw [← Summable.tsum_sub (mg_summable hp Y Ψ hY hYB hYB' P Φ h hΦ hF d a s).of_abs
    (mg_summable h0 Y Ψ hY hYB hYB' P Φ h hΦ hF d a s).of_abs]
  refine Lib.Majorant.enorm_tsum_le_of fun t => ?_
  rw [← sub_mul, ← mul_sub]
  exact Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_mul_le_of (hp.hG _ _) (bracket_diff hp h0 hE P Φ h hΦ hF _ _ _ _))
    (Lib.Majorant.dfine_le Y Ψ hY _ _ _ _)

theorem gauss_diff (hp : Dom pos Γ Γp J G Ge S SJ g smax sJ M mG) (h0 : Dom pos Γ Γ J G Ge S SJ g smax sJ M mG)
    (hE : ∀ x y, ‖Γp x y - Γ x y‖ₑ ≤ E x y) (P : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s)
    {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (d : ℕ) (s : Fin d → Co × LieIdx N) :
    ‖MFam.gaussAvg Γp J P d s - MFam.gaussAvg Γ J P d s‖ₑ ≤ Lib.Majorant.esubst SJ (dheat Ge E Φ d) s :=
  subst_diff (slotS J) SJ hp.hSJ _ _ _
    (heat_diff pos Γp Γ Ge E hp.hGe h0.hGe hE hp.hg hp.hg' P Φ h hΦ hF (by norm_num) d) s
    (subst_summable hp P Φ h hΦ hF d s) (subst_summable h0 P Φ h hΦ hF d s)

end YMFlow.M2.Proofs.FormalTorus.ES
