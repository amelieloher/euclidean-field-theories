module

public import YMFlow.M2.Proofs.FormalZ.Fin2
public import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.formalz, helper: `FormalZ.PartConv`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

section Generic

variable {N : ℕ} {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co]
variable {pos : Fi ⊕ Co → Pt ℤ} {Γ : Fi → Fi → ℝ} {J : Fi → Co → ℝ} {G : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

theorem eMG_FN_ne_top (hd : Dom pos Γ J G S SJ g smax sJ M mG) {Ψ Φ : Lib.Majorant.EF Fi Co N} {YB : ℝ≥0∞}
    (hY : Lib.Majorant.YBound pos 0 Ψ YB) (hYB : YB ≠ ⊤) {D i : ℕ} (hΦ : Φ.DegLE D) (hΨ : Ψ.DegLE (i + 3))
    (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) : Lib.Majorant.FN pos 0 (eMG G S Ψ Φ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (FN_eMG_le pos le_rfl G hd.hg hd.hGr S hd.hM hd.hSr Ψ Φ hY D i hΦ hΨ)
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ?_) hF
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hd.hM')
    (ENNReal.mul_ne_top (Lib.Majorant.heatC_ne_top D hd.hg') (by simp))) hd.hmG') hYB

theorem conv_ind (hd : Dom pos Γ J G S SJ g smax sJ M mG) (Y : ℕ → MFam Fi Co N) (Ψ : ℕ → Lib.Majorant.EF Fi Co N)
    (hYΨ : ∀ i d s, ‖Y i d s‖ₑ ≤ Ψ i d s) {YB : ℝ≥0∞} (hYB : YB ≠ ⊤) :
    ∀ j, (∀ i, i + 1 ≤ j → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos 0 (Ψ (i + 1)) YB) →
      ∀ (f : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (D : ℕ), (∀ d s, ‖f d s‖ₑ ≤ Φ d s) → Φ.DegLE D →
        Lib.Majorant.FN pos 0 Φ ≠ ⊤ → FormalConv Γ Γ J Y j f := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hΨ f Φ D h hΦ hF
  rcases j with _ | j
  · rw [FormalConv]
    refine ⟨Lib.Majorant.heatSumm_of pos Γ G hd.hG hd.hg hd.hg' f Φ h hΦ hF, fun d s => ?_⟩
    exact Lib.Majorant.summable_abs_of_enorm _ (fun e => (∏ i, SJ (e i) (s i).1) * Lib.Majorant.eheat G Φ d (fun i => (e i, (s i).2)))
      (fun e => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_prod_le_of _ fun i => hd.hSJ _ _)
        (Lib.Majorant.heat_le Γ G hd.hG (by norm_num) f Φ h d _))
      (Lib.Majorant.esubst_ne_top SJ hd.hsJ' hd.hsJ _ (Lib.Majorant.TS_eheat_ne_top pos G hd.hg hd.hg' hΦ hF d) s)
  · rw [FormalConv]
    intro i
    obtain ⟨hΨd, hΨY⟩ := hΨ i (by omega)
    refine ⟨fun x α => ?_, fun d a s => mg_summable hd (Y (i + 1)) (Ψ (i + 1)) (hYΨ _) hΨY hYB f Φ h hΦ hF d a s,
      ?_⟩
    · have hx := Lib.Majorant.dfine_le f Φ h x α
      have hxd := Lib.Majorant.edfine_deg Φ D hΦ x α
      have hxF := Lib.Majorant.FN_edfine_ne_top pos hΦ hF x α
      exact ⟨Lib.Majorant.heatSumm_of pos Γ G hd.hG hd.hg hd.hg' _ _ hx hxd hxF,
        fun d s => (bracket_conds hd _ _ hx hxd hxF d s).1,
        fun ϑ hϑ d s => (bracket_conds hd _ _ hx hxd hxF d s).2 ϑ hϑ⟩
    · exact ih (j - i) (by omega) (fun i' hi' => hΨ i' (by omega)) _ (eMG G S (Ψ (i + 1)) Φ) (D + i + 1)
        (fun d s => MG_le Γ G hd.hG J S hd.hS (Y (i + 1)) f (Ψ (i + 1)) Φ (hYΨ _) h d s)
        (eMG_deg G S _ Φ D i hΦ hΨd) (eMG_FN_ne_top hd hΨY hYB hΦ hΨd hF)

end Generic

variable {N : ℕ} {ε : ℝ}

theorem dom_K (K : Construction N ε) (Kq : Kern) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hΓ : ∀ e e', |Kq.gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e')))
    (hJ : ∀ e f, |Kq.jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1)))) :
    Dom (posZ K.b) (gammaZ K Kq) (jZ K Kq) (Lib.Majorant.Gm K.b c C) (Lib.Majorant.Sm K.b c C) (Lib.Majorant.SJm K.b c C) (ENNReal.ofReal C)
      (1 + ENNReal.ofReal C) (1 + ENNReal.ofReal C) (1 + Lib.Majorant.mGc c C) (Lib.Majorant.mGc c C) where
  hG := Lib.Majorant.gam_dom K Kq hΓ
  hg := Lib.Majorant.Gm_le hc.le hC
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

theorem partConv (K : Construction N ε) (hdeg : ∀ H q G, HeatSeedDeg (seedZ K H q G))
    (hKm : KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) (hFS : FlowSeries.Stmt N ε K) :
    FormalZ.PartConv K := by
  intro n Fd H m' f d j ν hν hf hfin
  obtain ⟨c, C, hc, hC, hdec⟩ := Lib.Misc.decay_Km K hKm hFl
  obtain ⟨hII, -, -⟩ := hFS n Fd.isFlow.1 Fd
  choose! νs Cs hνs hCs using hII
  set CY := ∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (Cs k)
  have hCY : CY ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  have hYB : ((j + 3 : ℕ) : ℝ≥0∞) * CY ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hCY
  set Y := fun i => seedZ K H n (actionForms (Fd.W m')) i
  refine conv_ind (dom_K K _ hc hC (hdec m').1 (hdec m').2) Y (fun i d s => ‖Y i d s‖ₑ) (fun _ _ _ => le_rfl)
    hYB j (fun i hi => ?_) _ _ d (fun _ _ => le_rfl) (Lib.Majorant.toFine_degLE K.b hf) ?_
  · have hY0 : ∀ d', i + 3 < d' → Y (i + 1) d' = 0 := fun d' hd' =>
      hdeg H n (actionForms (Fd.W m')) (i + 1) (by omega) d' (Or.inl (by omega))
    refine ⟨fun d' hd' => funext fun s => by simp [hY0 d' hd'], fun e y α => ?_⟩
    refine (Lib.Majorant.ybound K.b le_rfl (Y (i + 1)) i hY0 (CY := CY) (fun d' => ?_) e y α).trans
      (mul_le_mul' (by exact_mod_cast (by omega : i + 3 ≤ j + 3)) le_rfl)
    refine (Lib.Resolvent.kernANorm_mono_FormalZ _ (hνs (i + 1) (by omega)).le _).trans ?_
    exact (((hCs (i + 1) (by omega) H).1 m').2.1 d').trans (le_sum_range Cs (by omega))
  · refine ne_top_of_le_ne_top ?_ (Lib.Majorant.FN_toFine_le K.b f d hf)
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _,
      ENNReal.one_ne_top⟩)) (ne_top_of_le_ne_top hfin (Lib.Majorant.wnorm_mono hν.le f))

end YMFlow.M2.Proofs.FormalZ
