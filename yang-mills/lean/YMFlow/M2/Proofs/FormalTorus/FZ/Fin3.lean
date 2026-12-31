module

public import YMFlow.M2.Proofs.FormalTorus.FZ.Fin2
public import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Majorant.Majorant04

/-!
# x.formaltorus, helper (copied from x.formalz): `FormalZ.PartConv`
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

theorem eMG_FN_ne_top (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) {Ψ Φ : Lib.Majorant.EF Fi Co N} {YB : ℝ≥0∞}
    (hY : Lib.Majorant.YBound pos 0 Ψ YB) (hYB : YB ≠ ⊤) {D i : ℕ} (hΦ : Φ.DegLE D) (hΨ : Ψ.DegLE (i + 3))
    (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) : Lib.Majorant.FN pos 0 (eMG G Ge S Ψ Φ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (FN_eMG_le pos le_rfl G Ge hd.hg hd.hGr S hd.hM hd.hSr Ψ Φ hY D i hΦ hΨ)
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ?_) hF
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hd.hM')
    (ENNReal.mul_ne_top (Lib.Majorant.heatC_ne_top D hd.hg') (by simp))) hd.hmG') hYB

theorem conv_ind (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (Y : ℕ → MFam Fi Co N) (Ψ : ℕ → Lib.Majorant.EF Fi Co N)
    (hYΨ : ∀ i d s, ‖Y i d s‖ₑ ≤ Ψ i d s) {YB : ℝ≥0∞} (hYB : YB ≠ ⊤) :
    ∀ j, (∀ i, i + 1 ≤ j → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos 0 (Ψ (i + 1)) YB) →
      ∀ (f : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (D : ℕ), (∀ d s, ‖f d s‖ₑ ≤ Φ d s) → Φ.DegLE D →
        Lib.Majorant.FN pos 0 Φ ≠ ⊤ → FormalConv Γ Γe J Y j f := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hΨ f Φ D h hΦ hF
  rcases j with _ | j
  · rw [FormalConv]
    refine ⟨Lib.Majorant.heatSumm_of pos Γe Ge hd.hGe hd.hg hd.hg' f Φ h hΦ hF, fun d s => ?_⟩
    exact Lib.Majorant.summable_abs_of_enorm _ (fun e => (∏ i, SJ (e i) (s i).1) * Lib.Majorant.eheat Ge Φ d (fun i => (e i, (s i).2)))
      (fun e => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_prod_le_of _ fun i => hd.hSJ _ _)
        (Lib.Majorant.heat_le Γe Ge hd.hGe (by norm_num) f Φ h d _))
      (Lib.Majorant.esubst_ne_top SJ hd.hsJ' hd.hsJ _ (Lib.Majorant.TS_eheat_ne_top pos Ge hd.hg hd.hg' hΦ hF d) s)
  · rw [FormalConv]
    intro i
    obtain ⟨hΨd, hΨY⟩ := hΨ i (by omega)
    refine ⟨fun x α => ?_, fun d a s => mg_summable hd (Y (i + 1)) (Ψ (i + 1)) (hYΨ _) hΨY hYB f Φ h hΦ hF d a s,
      ?_⟩
    · have hx := Lib.Majorant.dfine_le f Φ h x α
      have hxd := Lib.Majorant.edfine_deg Φ D hΦ x α
      have hxF := Lib.Majorant.FN_edfine_ne_top pos hΦ hF x α
      exact ⟨Lib.Majorant.heatSumm_of pos Γe Ge hd.hGe hd.hg hd.hg' _ _ hx hxd hxF,
        fun d s => (bracket_conds hd _ _ hx hxd hxF d s).1,
        fun ϑ hϑ d s => (bracket_conds hd _ _ hx hxd hxF d s).2 ϑ hϑ⟩
    · exact ih (j - i) (by omega) (fun i' hi' => hΨ i' (by omega)) _ (eMG G Ge S (Ψ (i + 1)) Φ) (D + i + 1)
        (fun d s => MG_le Γ Γe G Ge hd.hG hd.hGe J S hd.hS (Y (i + 1)) f (Ψ (i + 1)) Φ (hYΨ _) h d s)
        (eMG_deg G Ge S _ Φ D i hΦ hΨd) (eMG_FN_ne_top hd hΨY hYB hΦ hΨd hF)

end Generic

variable {N : ℕ} {ε : ℝ}

theorem dom_K (K : Construction N ε) (Kq : Kern) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hΓ : ∀ e e', |Kq.gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e')))
    (hJ : ∀ e f, |Kq.jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1))))
    (Γe : FineZ K.b → FineZ K.b → ℝ) {Ce : ℝ} (hΓe : ∀ x y, |Γe x y| ≤ Ce) :
    Dom (posZ K.b) (gammaZ K Kq) Γe (jZ K Kq) (Lib.Majorant.Gm K.b c C) (fun _ _ => ENNReal.ofReal Ce) (Lib.Majorant.Sm K.b c C)
      (Lib.Majorant.SJm K.b c C) (ENNReal.ofReal Ce)
      (1 + ENNReal.ofReal C) (1 + ENNReal.ofReal C) (1 + Lib.Majorant.mGc c C) (Lib.Majorant.mGc c C) where
  hG := Lib.Majorant.gam_dom K Kq hΓ
  hGe x y := by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hΓe x y)
  hg _ _ := le_rfl
  hg' := ENNReal.ofReal_ne_top
  hS := Lib.Majorant.slot_dom K Kq hJ
  hsmax := Lib.Majorant.Sm_le hc.le hC
  hsmax' := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  hSJ := Lib.Majorant.slotS_dom K Kq hJ
  hsJ := Lib.Majorant.SJm_le hc.le hC
  hsJ' := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  hSr := Lib.Majorant.rowS K.b_pos.ne' hc hC (by linarith)
  hM := le_self_add
  hM' := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, Lib.Majorant.mGc_ne_top c C⟩
  hGr := Lib.Majorant.rowG hc hC (by linarith)
  hmG' := Lib.Majorant.mGc_ne_top c C

end YMFlow.M2.Proofs.FormalTorus.FZ
