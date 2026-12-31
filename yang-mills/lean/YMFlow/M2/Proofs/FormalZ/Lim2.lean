module

public import YMFlow.M2.Proofs.FormalZ.Lim1
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Series.Series06

/-!
# x.formalz, helper: the formal averages converge pointwise when `Γ`, `J` and the vertices do
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Function Filter MeasureTheory

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co]

/-- A convergent sequence of covariances and substitutions with common majorants. -/
structure LimDom (pos : Fi ⊕ Co → Pt ℤ) (Γs : ℕ → Fi → Fi → ℝ) (Γ' : Fi → Fi → ℝ) (Js : ℕ → Fi → Co → ℝ)
    (J' : Fi → Co → ℝ) (G : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (SJ : Fi ⊕ Co → Co → ℝ≥0∞)
    (g smax sJ M mG : ℝ≥0∞) : Prop where
  dom : ∀ m, Dom pos (Γs m) (Js m) G S SJ g smax sJ M mG
  dom' : Dom pos Γ' J' G S SJ g smax sJ M mG
  hΓ : ∀ x y, Tendsto (fun m => Γs m x y) atTop (𝓝 (Γ' x y))
  hJ : ∀ x c, Tendsto (fun m => Js m x c) atTop (𝓝 (J' x c))

variable {pos : Fi ⊕ Co → Pt ℤ} {Γs : ℕ → Fi → Fi → ℝ} {Γ' : Fi → Fi → ℝ} {Js : ℕ → Fi → Co → ℝ}
  {J' : Fi → Co → ℝ} {G : Fi → Fi → ℝ≥0∞} {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞}
  {g smax sJ M mG : ℝ≥0∞}

theorem mem_Icc_of_uIoc {ϑ : ℝ} (h : ϑ ∈ Set.uIoc (0 : ℝ) 1) : ϑ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.uIoc_of_le zero_le_one] at h
  exact ⟨h.1.le, h.2⟩

theorem tendsto_bracket (hl : LimDom pos Γs Γ' Js J' G S SJ g smax sJ M mG) (P : ℕ → MFam Fi Co N)
    (P' : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (hP : ∀ m d s, ‖P m d s‖ₑ ≤ Φ d s) (hP' : ∀ d s, ‖P' d s‖ₑ ≤ Φ d s)
    {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (hlim : ∀ d s, Tendsto (fun m => P m d s) atTop (𝓝 (P' d s)))
    (x : Fi) (α : LieIdx N) (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    Tendsto (fun m => MFam.bracket (Γs m) (Js m) (P m) x α d s) atTop (𝓝 (MFam.bracket Γ' J' P' x α d s)) := by
  have hd' := hl.dom'
  have hx : ∀ m, ∀ d s, ‖MFam.dfine (P m) x α d s‖ₑ ≤ Lib.Majorant.edfine Φ x α d s := fun m => Lib.Majorant.dfine_le (P m) Φ (hP m) x α
  have hx' := Lib.Majorant.dfine_le P' Φ hP' x α
  have hxd := Lib.Majorant.edfine_deg Φ D hΦ x α
  have hxF := Lib.Majorant.FN_edfine_ne_top pos hΦ hF x α
  have hT : Lib.Majorant.TS (Lib.Majorant.eheat G (Lib.Majorant.edfine Φ x α) d) ≠ ⊤ := Lib.Majorant.TS_eheat_ne_top pos G hd'.hg hd'.hg' hxd hxF d
  have hB0 : Lib.Majorant.esubst S (Lib.Majorant.eheat G (Lib.Majorant.edfine Φ x α) d) s ≠ ⊤ := Lib.Majorant.esubst_ne_top S hd'.hsmax' hd'.hsmax _ hT s
  unfold MFam.bracket
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (Lib.Majorant.esubst S (Lib.Majorant.eheat G (Lib.Majorant.edfine Φ x α) d) s).toReal) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun m =>
      (intervalIntegrable_iff.1 (bracket_conds (hl.dom m) _ _ (hx m) hxd hxF d s).1).aestronglyMeasurable
  · refine Eventually.of_forall fun m => Eventually.of_forall fun ϑ hϑ => ?_
    have hϑ' := mem_Icc_of_uIoc hϑ
    exact (Lib.Majorant.enorm_le_iff_norm_le_toReal hB0).1 (Lib.Majorant.subst_le (slotTheta (Js m) ϑ) S (fun u v => (hl.dom m).hS ϑ hϑ' u v)
      _ _ (fun s' => Lib.Majorant.heat_le (Γs m) G (hl.dom m).hG (Lib.Misc.one_sub_sq_abs hϑ') _ _ (hx m) d s') s)
  · refine Eventually.of_forall fun ϑ hϑ => ?_
    have hϑ' := mem_Icc_of_uIoc hϑ
    exact tendsto_substSlots Js J' hl.hJ S hϑ' (fun m => (hl.dom m).hS) hd'.hsmax hd'.hsmax'
      (fun m => MFam.heat (Γs m) (1 - ϑ ^ 2) (MFam.dfine (P m) x α) d) _ (Lib.Majorant.eheat G (Lib.Majorant.edfine Φ x α) d)
      (fun m s' => Lib.Majorant.heat_le (Γs m) G (hl.dom m).hG (Lib.Misc.one_sub_sq_abs hϑ') _ _ (hx m) d s') hT
      (fun s' => tendsto_heat pos Γs Γ' G (fun m => (hl.dom m).hG) hd'.hG hd'.hg hd'.hg' hl.hΓ _ _ _ hx hx' hxd hxF
        (tendsto_dfine P P' hlim x α) (1 - ϑ ^ 2) d s') s

theorem tendsto_MG (hl : LimDom pos Γs Γ' Js J' G S SJ g smax sJ M mG) (Q : ℕ → MFam Fi Co N)
    (Q' : MFam Fi Co N) (Ψ : Lib.Majorant.EF Fi Co N) (hQ : ∀ m d s, ‖Q m d s‖ₑ ≤ Ψ d s)
    (hQlim : ∀ d s, Tendsto (fun m => Q m d s) atTop (𝓝 (Q' d s))) {YB : ℝ≥0∞} (hY : Lib.Majorant.YBound pos 0 Ψ YB)
    (hYB : YB ≠ ⊤) (P : ℕ → MFam Fi Co N) (P' : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N)
    (hP : ∀ m d s, ‖P m d s‖ₑ ≤ Φ d s) (hP' : ∀ d s, ‖P' d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D)
    (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (hlim : ∀ d s, Tendsto (fun m => P m d s) atTop (𝓝 (P' d s))) (d : ℕ)
    (s : Fin d → MSlot Fi Co N) :
    Tendsto (fun m => MFam.MG (Γs m) (Js m) (Q m) (P m) d s) atTop (𝓝 (MFam.MG Γ' J' Q' P' d s)) := by
  have hd' := hl.dom'
  unfold MFam.MG
  refine tendsto_sym _ _ (fun s => tendsto_finsetSum _ fun a _ => ?_) s
  set sL := splitL (p := a) (p' := d - a) (by omega) s
  have hGr : ∀ x, ∑' y, G x y ≤ mG := fun x => le_trans (le_of_eq (by simp)) (hd'.hGr x)
  refine tendsto_tsum_of_maj _ _ (fun t => G t.1 t.2.1 * Lib.Majorant.ebracket G S Φ t.1 t.2.2 a sL * YB) ?_
    (fun t => ((hl.hΓ _ _).mul (tendsto_bracket hl P P' Φ hP hP' hΦ hF hlim _ _ _ _)).mul
      (tendsto_dfine Q Q' hQlim _ _ _ _))
    (fun m t => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_mul_le_of ((hl.dom m).hG _ _)
      (Lib.Majorant.bracket_le (Γs m) G (hl.dom m).hG (Js m) S (hl.dom m).hS (P m) Φ (hP m) _ _ _ _))
      ((Lib.Majorant.dfine_le (Q m) Ψ (hQ m) _ _ _ _).trans (Lib.Majorant.edfine_le_YB hY _ _ _ _)))
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hd'.hmG' (bsum_ne_top hd' Φ hΦ hF a sL)) hYB)
    (Lib.Series.tsum_triple_le G hGr (fun x α => Lib.Majorant.ebracket G S Φ x α a sL) YB)

theorem tendsto_avg (hl : LimDom pos Γs Γ' Js J' G S SJ g smax sJ M mG) (Ys : ℕ → ℕ → MFam Fi Co N)
    (Y' : ℕ → MFam Fi Co N) (Ψ : ℕ → Lib.Majorant.EF Fi Co N) (hYΨ : ∀ m i d s, ‖Ys m i d s‖ₑ ≤ Ψ i d s)
    (hYΨ' : ∀ i d s, ‖Y' i d s‖ₑ ≤ Ψ i d s)
    (hYlim : ∀ i d s, Tendsto (fun m => Ys m i d s) atTop (𝓝 (Y' i d s))) {YB : ℝ≥0∞} (hYB : YB ≠ ⊤) :
    ∀ j, (∀ i, i + 1 ≤ j → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos 0 (Ψ (i + 1)) YB) →
      ∀ (P : ℕ → MFam Fi Co N) (P' : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (D : ℕ),
        (∀ m d s, ‖P m d s‖ₑ ≤ Φ d s) → (∀ d s, ‖P' d s‖ₑ ≤ Φ d s) → Φ.DegLE D → Lib.Majorant.FN pos 0 Φ ≠ ⊤ →
        (∀ d s, Tendsto (fun m => P m d s) atTop (𝓝 (P' d s))) →
        ∀ d s, Tendsto (fun m => formalAvgZ (Γs m) (Js m) (Ys m) j (P m) d s) atTop
          (𝓝 (formalAvgZ Γ' J' Y' j P' d s)) := by
  have hd' := hl.dom'
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hΨ P P' Φ D hP hP' hΦ hF hlim d s
  rcases j with _ | j
  · simp only [formalAvgZ_zero, MFam.gaussAvg]
    exact tendsto_substJ Js J' hl.hJ SJ (fun m => (hl.dom m).hSJ) hd'.hsJ hd'.hsJ'
      (fun m => MFam.heat (Γs m) 1 (P m) d) _ (Lib.Majorant.eheat G Φ d)
      (fun m s' => Lib.Majorant.heat_le (Γs m) G (hl.dom m).hG (by norm_num) _ _ (hP m) d s')
      (Lib.Majorant.TS_eheat_ne_top pos G hd'.hg hd'.hg' hΦ hF d)
      (fun s' => tendsto_heat pos Γs Γ' G (fun m => (hl.dom m).hG) hd'.hG hd'.hg hd'.hg' hl.hΓ P P' Φ hP hP' hΦ hF
        hlim 1 d s') s
  · simp only [formalAvgZ_succ]
    refine Tendsto.neg (tendsto_finsetSum _ fun i _ => ?_)
    obtain ⟨hΨd, hΨY⟩ := hΨ i (by omega)
    exact ih (j - i) (by omega) (fun i' hi' => hΨ i' (by omega))
      (fun m => MFam.MG (Γs m) (Js m) (Ys m (i + 1)) (P m)) (MFam.MG Γ' J' (Y' (i + 1)) P')
      (eMG G S (Ψ (i + 1)) Φ) (D + i + 1)
      (fun m d s => MG_le (Γs m) G (hl.dom m).hG (Js m) S (hl.dom m).hS _ _ _ _ (hYΨ m (i + 1)) (hP m) d s)
      (fun d s => MG_le Γ' G hd'.hG J' S hd'.hS _ _ _ _ (hYΨ' (i + 1)) hP' d s)
      (eMG_deg G S _ Φ D i hΦ hΨd) (eMG_FN_ne_top hd' hΨY hYB hΦ hΨd hF)
      (fun d s => tendsto_MG hl (fun m => Ys m (i + 1)) (Y' (i + 1)) (Ψ (i + 1)) (fun m => hYΨ m (i + 1))
        (hYlim (i + 1)) hΨY hYB P P' Φ hP hP' hΦ hF hlim d s) d s

end YMFlow.M2.Proofs.FormalZ
