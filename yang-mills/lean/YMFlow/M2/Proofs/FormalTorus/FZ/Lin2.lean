module
public import YMFlow.M2.Proofs.FormalTorus.FZ.Fin3
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04

/-!
# x.formaltorus, helper (copied from x.formalz): `FormalZ.PartLin`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalTorus.FZ

open YMFlow YMFlow.M2

section Generic

variable {N : ℕ} {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co]
variable {pos : Fi ⊕ Co → Pt ℤ} {Γ Γe : Fi → Fi → ℝ} {J : Fi → Co → ℝ} {G Ge : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

theorem bracket_add (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (P Q : MFam Fi Co N) (Φ Ψ : Lib.Majorant.EF Fi Co N)
    (hP : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (hQ : ∀ d s, ‖Q d s‖ₑ ≤ Ψ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hΨ : Ψ.DegLE D)
    (hFΦ : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (hFΨ : Lib.Majorant.FN pos 0 Ψ ≠ ⊤) :
    MFam.bracket Γe J (P + Q) = fun x α => MFam.bracket Γe J P x α + MFam.bracket Γe J Q x α := by
  funext x α d s
  have hx1 := Lib.Majorant.dfine_le P Φ hP x α
  have hx2 := Lib.Majorant.dfine_le Q Ψ hQ x α
  have c1 := bracket_conds hd _ _ hx1 (Lib.Majorant.edfine_deg Φ D hΦ x α) (Lib.Majorant.FN_edfine_ne_top pos hΦ hFΦ x α) d s
  have c2 := bracket_conds hd _ _ hx2 (Lib.Majorant.edfine_deg Ψ D hΨ x α) (Lib.Majorant.FN_edfine_ne_top pos hΨ hFΨ x α) d s
  simp only [MFam.bracket, Pi.add_apply]
  rw [← intervalIntegral.integral_add c1.1 c2.1]
  refine intervalIntegral.integral_congr fun ϑ hϑ => ?_
  rw [Set.uIcc_of_le zero_le_one] at hϑ
  simp only [Lib.Majorant.dfine_add, Lib.Majorant.heat_add pos Γe Ge hd.hGe hd.hg hd.hg' _ _ _ _ hx1 hx2 (Lib.Majorant.edfine_deg Φ D hΦ x α)
    (Lib.Majorant.edfine_deg Ψ D hΨ x α) (Lib.Majorant.FN_edfine_ne_top pos hΦ hFΦ x α) (Lib.Majorant.FN_edfine_ne_top pos hΨ hFΨ x α), Pi.add_apply]
  exact Lib.Majorant.substSlots_add _ _ _ s (c1.2 ϑ hϑ).of_abs (c2.2 ϑ hϑ).of_abs

theorem MG_add (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (Y : MFam Fi Co N) (Ψ : Lib.Majorant.EF Fi Co N)
    (hY : ∀ d s, ‖Y d s‖ₑ ≤ Ψ d s) {YB : ℝ≥0∞} (hYB : Lib.Majorant.YBound pos 0 Ψ YB) (hYB' : YB ≠ ⊤)
    (P Q : MFam Fi Co N) (Φ Φ' : Lib.Majorant.EF Fi Co N) (hP : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (hQ : ∀ d s, ‖Q d s‖ₑ ≤ Φ' d s)
    {D : ℕ} (hΦ : Φ.DegLE D) (hΦ' : Φ'.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (hF' : Lib.Majorant.FN pos 0 Φ' ≠ ⊤) :
    mgPer Γ Γe J Y (P + Q) = mgPer Γ Γe J Y P + mgPer Γ Γe J Y Q := by
  funext d
  simp only [mgPer, Pi.add_apply]
  rw [← Lib.Majorant.sym_add]
  congr 1
  funext s
  simp only [Pi.add_apply, bracket_add hd P Q Φ Φ' hP hQ hΦ hΦ' hF hF']
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Summable.tsum_add (mg_summable hd Y Ψ hY hYB hYB' P Φ hP hΦ hF d a s).of_abs
    (mg_summable hd Y Ψ hY hYB hYB' Q Φ' hQ hΦ' hF' d a s).of_abs]
  exact tsum_congr fun t => by ring

theorem subst_summable (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (P : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N)
    (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (d : ℕ)
    (s : Fin d → Co × LieIdx N) : Summable fun e => substTerm J (MFam.heat Γe 1 P d) s e :=
  (Lib.Majorant.summable_abs_of_enorm (fun e : Fin d → Fi ⊕ Co => substTerm J (MFam.heat Γe 1 P d) s e) (fun e => (∏ i, SJ (e i) (s i).1) * Lib.Majorant.eheat Ge Φ d (fun i => (e i, (s i).2)))
    (fun e => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_prod_le_of _ fun i => hd.hSJ _ _)
      (Lib.Majorant.heat_le Γe Ge hd.hGe (by norm_num) P Φ h d _))
    (Lib.Majorant.esubst_ne_top SJ hd.hsJ' hd.hsJ _ (Lib.Majorant.TS_eheat_ne_top pos Ge hd.hg hd.hg' hΦ hF d) s)).of_abs

theorem avg_add (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (Y : ℕ → MFam Fi Co N) (Ψ : ℕ → Lib.Majorant.EF Fi Co N)
    (hYΨ : ∀ i d s, ‖Y i d s‖ₑ ≤ Ψ i d s) {YB : ℝ≥0∞} (hYB : YB ≠ ⊤) :
    ∀ j, (∀ i, i + 1 ≤ j → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos 0 (Ψ (i + 1)) YB) →
      ∀ (P Q : MFam Fi Co N) (Φ Φ' : Lib.Majorant.EF Fi Co N) (D : ℕ), (∀ d s, ‖P d s‖ₑ ≤ Φ d s) →
        (∀ d s, ‖Q d s‖ₑ ≤ Φ' d s) → Φ.DegLE D → Φ'.DegLE D → Lib.Majorant.FN pos 0 Φ ≠ ⊤ → Lib.Majorant.FN pos 0 Φ' ≠ ⊤ →
        formalAvgZPer Γ Γe J Y j (P + Q) = formalAvgZPer Γ Γe J Y j P + formalAvgZPer Γ Γe J Y j Q := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hΨ P Q Φ Φ' D hP hQ hΦ hΦ' hF hF'
  funext d s
  rcases j with _ | j
  · simp only [avgPer_zero, MFam.gaussAvg, Pi.add_apply,
      Lib.Majorant.heat_add pos Γe Ge hd.hGe hd.hg hd.hg' P Q Φ Φ' hP hQ hΦ hΦ' hF hF']
    exact Lib.Majorant.substJ_add J _ _ s (subst_summable hd P Φ hP hΦ hF d s) (subst_summable hd Q Φ' hQ hΦ' hF' d s)
  · simp only [Pi.add_apply]
    rw [avgPer_succ, avgPer_succ, avgPer_succ, ← neg_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    obtain ⟨hΨd, hΨY⟩ := hΨ i (by omega)
    rw [MG_add hd (Y (i + 1)) (Ψ (i + 1)) (hYΨ _) hΨY hYB P Q Φ Φ' hP hQ hΦ hΦ' hF hF',
      ih (j - i) (by omega) (fun i' hi' => hΨ i' (by omega)) _ _ (eMG G Ge S (Ψ (i + 1)) Φ)
        (eMG G Ge S (Ψ (i + 1)) Φ') (D + i + 1)
        (fun d s => MG_le Γ Γe G Ge hd.hG hd.hGe J S hd.hS (Y (i + 1)) P (Ψ (i + 1)) Φ (hYΨ _) hP d s)
        (fun d s => MG_le Γ Γe G Ge hd.hG hd.hGe J S hd.hS (Y (i + 1)) Q (Ψ (i + 1)) Φ' (hYΨ _) hQ d s)
        (eMG_deg G Ge S _ Φ D i hΦ hΨd) (eMG_deg G Ge S _ Φ' D i hΦ' hΨd)
        (eMG_FN_ne_top hd hΨY hYB hΦ hΨd hF) (eMG_FN_ne_top hd hΨY hYB hΦ' hΨd hF')]
    rfl

end Generic

variable {N : ℕ} {ε : ℝ}

end YMFlow.M2.Proofs.FormalTorus.FZ
