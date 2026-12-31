module
public import YMFlow.M2.Proofs.FormalZ.Fin3
public import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.formalz, helper: `FormalZ.PartLin`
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

theorem bracket_add (hd : Dom pos Γ J G S SJ g smax sJ M mG) (P Q : MFam Fi Co N) (Φ Ψ : Lib.Majorant.EF Fi Co N)
    (hP : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (hQ : ∀ d s, ‖Q d s‖ₑ ≤ Ψ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hΨ : Ψ.DegLE D)
    (hFΦ : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (hFΨ : Lib.Majorant.FN pos 0 Ψ ≠ ⊤) :
    MFam.bracket Γ J (P + Q) = fun x α => MFam.bracket Γ J P x α + MFam.bracket Γ J Q x α := by
  funext x α d s
  have hx1 := Lib.Majorant.dfine_le P Φ hP x α
  have hx2 := Lib.Majorant.dfine_le Q Ψ hQ x α
  have c1 := bracket_conds hd _ _ hx1 (Lib.Majorant.edfine_deg Φ D hΦ x α) (Lib.Majorant.FN_edfine_ne_top pos hΦ hFΦ x α) d s
  have c2 := bracket_conds hd _ _ hx2 (Lib.Majorant.edfine_deg Ψ D hΨ x α) (Lib.Majorant.FN_edfine_ne_top pos hΨ hFΨ x α) d s
  simp only [MFam.bracket, Pi.add_apply]
  rw [← intervalIntegral.integral_add c1.1 c2.1]
  refine intervalIntegral.integral_congr fun ϑ hϑ => ?_
  rw [Set.uIcc_of_le zero_le_one] at hϑ
  simp only [Lib.Majorant.dfine_add, Lib.Majorant.heat_add pos Γ G hd.hG hd.hg hd.hg' _ _ _ _ hx1 hx2 (Lib.Majorant.edfine_deg Φ D hΦ x α)
    (Lib.Majorant.edfine_deg Ψ D hΨ x α) (Lib.Majorant.FN_edfine_ne_top pos hΦ hFΦ x α) (Lib.Majorant.FN_edfine_ne_top pos hΨ hFΨ x α), Pi.add_apply]
  exact Lib.Majorant.substSlots_add _ _ _ s (c1.2 ϑ hϑ).of_abs (c2.2 ϑ hϑ).of_abs

theorem MG_add (hd : Dom pos Γ J G S SJ g smax sJ M mG) (Y : MFam Fi Co N) (Ψ : Lib.Majorant.EF Fi Co N)
    (hY : ∀ d s, ‖Y d s‖ₑ ≤ Ψ d s) {YB : ℝ≥0∞} (hYB : Lib.Majorant.YBound pos 0 Ψ YB) (hYB' : YB ≠ ⊤)
    (P Q : MFam Fi Co N) (Φ Φ' : Lib.Majorant.EF Fi Co N) (hP : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (hQ : ∀ d s, ‖Q d s‖ₑ ≤ Φ' d s)
    {D : ℕ} (hΦ : Φ.DegLE D) (hΦ' : Φ'.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (hF' : Lib.Majorant.FN pos 0 Φ' ≠ ⊤) :
    MFam.MG Γ J Y (P + Q) = MFam.MG Γ J Y P + MFam.MG Γ J Y Q := by
  funext d
  simp only [MFam.MG, Pi.add_apply]
  rw [← Lib.Majorant.sym_add]
  congr 1
  funext s
  simp only [Pi.add_apply, bracket_add hd P Q Φ Φ' hP hQ hΦ hΦ' hF hF']
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Summable.tsum_add (mg_summable hd Y Ψ hY hYB hYB' P Φ hP hΦ hF d a s).of_abs
    (mg_summable hd Y Ψ hY hYB hYB' Q Φ' hQ hΦ' hF' d a s).of_abs]
  exact tsum_congr fun t => by ring

theorem subst_summable (hd : Dom pos Γ J G S SJ g smax sJ M mG) (P : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N)
    (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (d : ℕ)
    (s : Fin d → Co × LieIdx N) : Summable fun e => substTerm J (MFam.heat Γ 1 P d) s e :=
  (Lib.Majorant.summable_abs_of_enorm (fun e : Fin d → Fi ⊕ Co => substTerm J (MFam.heat Γ 1 P d) s e) (fun e => (∏ i, SJ (e i) (s i).1) * Lib.Majorant.eheat G Φ d (fun i => (e i, (s i).2)))
    (fun e => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_prod_le_of _ fun i => hd.hSJ _ _)
      (Lib.Majorant.heat_le Γ G hd.hG (by norm_num) P Φ h d _))
    (Lib.Majorant.esubst_ne_top SJ hd.hsJ' hd.hsJ _ (Lib.Majorant.TS_eheat_ne_top pos G hd.hg hd.hg' hΦ hF d) s)).of_abs

theorem avg_add (hd : Dom pos Γ J G S SJ g smax sJ M mG) (Y : ℕ → MFam Fi Co N) (Ψ : ℕ → Lib.Majorant.EF Fi Co N)
    (hYΨ : ∀ i d s, ‖Y i d s‖ₑ ≤ Ψ i d s) {YB : ℝ≥0∞} (hYB : YB ≠ ⊤) :
    ∀ j, (∀ i, i + 1 ≤ j → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos 0 (Ψ (i + 1)) YB) →
      ∀ (P Q : MFam Fi Co N) (Φ Φ' : Lib.Majorant.EF Fi Co N) (D : ℕ), (∀ d s, ‖P d s‖ₑ ≤ Φ d s) →
        (∀ d s, ‖Q d s‖ₑ ≤ Φ' d s) → Φ.DegLE D → Φ'.DegLE D → Lib.Majorant.FN pos 0 Φ ≠ ⊤ → Lib.Majorant.FN pos 0 Φ' ≠ ⊤ →
        formalAvgZ Γ J Y j (P + Q) = formalAvgZ Γ J Y j P + formalAvgZ Γ J Y j Q := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hΨ P Q Φ Φ' D hP hQ hΦ hΦ' hF hF'
  funext d s
  rcases j with _ | j
  · simp only [formalAvgZ_zero, MFam.gaussAvg, Pi.add_apply,
      Lib.Majorant.heat_add pos Γ G hd.hG hd.hg hd.hg' P Q Φ Φ' hP hQ hΦ hΦ' hF hF']
    exact Lib.Majorant.substJ_add J _ _ s (subst_summable hd P Φ hP hΦ hF d s) (subst_summable hd Q Φ' hQ hΦ' hF' d s)
  · simp only [Pi.add_apply]
    rw [formalAvgZ_succ, formalAvgZ_succ, formalAvgZ_succ, ← neg_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    obtain ⟨hΨd, hΨY⟩ := hΨ i (by omega)
    rw [MG_add hd (Y (i + 1)) (Ψ (i + 1)) (hYΨ _) hΨY hYB P Q Φ Φ' hP hQ hΦ hΦ' hF hF',
      ih (j - i) (by omega) (fun i' hi' => hΨ i' (by omega)) _ _ (eMG G S (Ψ (i + 1)) Φ)
        (eMG G S (Ψ (i + 1)) Φ') (D + i + 1)
        (fun d s => MG_le Γ G hd.hG J S hd.hS (Y (i + 1)) P (Ψ (i + 1)) Φ (hYΨ _) hP d s)
        (fun d s => MG_le Γ G hd.hG J S hd.hS (Y (i + 1)) Q (Ψ (i + 1)) Φ' (hYΨ _) hQ d s)
        (eMG_deg G S _ Φ D i hΦ hΨd) (eMG_deg G S _ Φ' D i hΦ' hΨd)
        (eMG_FN_ne_top hd hΨY hYB hΦ hΨd hF) (eMG_FN_ne_top hd hΨY hYB hΦ' hΨd hF')]
    rfl

end Generic

variable {N : ℕ} {ε : ℝ}

/-- The data of the flow at the rate `0`: the domination and the vertices. -/
theorem flow_setup (K : Construction N ε) (hdeg : ∀ H q G, HeatSeedDeg (seedZ K H q G))
    (hKm : KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) (hFS : FlowSeries.Stmt N ε K)
    (n : ℕ) (Fd : PertFlow K n) (j : ℕ) :
    ∃ (c C : ℝ) (YB : ℝ≥0∞), YB ≠ ⊤ ∧ ∀ (H : HaarChart N) (m' : ℕ),
      Dom (posZ K.b) (gammaZ K (Kseq K.params m')) (jZ K (Kseq K.params m')) (Lib.Majorant.Gm K.b c C) (Lib.Majorant.Sm K.b c C)
        (Lib.Majorant.SJm K.b c C) (ENNReal.ofReal C) (1 + ENNReal.ofReal C) (1 + ENNReal.ofReal C) (1 + Lib.Majorant.mGc c C) (Lib.Majorant.mGc c C) ∧
      ∀ i, i + 1 ≤ j →
        Lib.Majorant.EF.DegLE (fun d s => ‖seedZ K H n (actionForms (Fd.W m')) (i + 1) d s‖ₑ) (i + 3) ∧
        Lib.Majorant.YBound (posZ K.b) 0 (fun d s => ‖seedZ K H n (actionForms (Fd.W m')) (i + 1) d s‖ₑ) YB := by
  obtain ⟨c, C, hc, hC, hdec⟩ := Lib.Misc.decay_Km K hKm hFl
  obtain ⟨hII, -, -⟩ := hFS n Fd.isFlow.1 Fd
  choose! νs Cs hνs hCs using hII
  set CY := ∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (Cs k)
  have hCY : CY ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  refine ⟨c, C, ((j + 3 : ℕ) : ℝ≥0∞) * CY, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hCY,
    fun H m' => ⟨dom_K K _ hc hC (hdec m').1 (hdec m').2, fun i hi => ?_⟩⟩
  have hY0 : ∀ d', i + 3 < d' → seedZ K H n (actionForms (Fd.W m')) (i + 1) d' = 0 := fun d' hd' =>
    hdeg H n (actionForms (Fd.W m')) (i + 1) (by omega) d' (Or.inl (by omega))
  refine ⟨fun d' hd' => funext fun s => by simp [hY0 d' hd'], fun e y α => ?_⟩
  refine (Lib.Majorant.ybound K.b le_rfl (seedZ K H n (actionForms (Fd.W m')) (i + 1)) i hY0 (CY := CY) (fun d' => ?_) e y α).trans
    (mul_le_mul' (by exact_mod_cast (by omega : i + 3 ≤ j + 3)) le_rfl)
  refine (Lib.Resolvent.kernANorm_mono_FormalZ _ (hνs (i + 1) (by omega)).le _).trans ?_
  exact (((hCs (i + 1) (by omega) H).1 m').2.1 d').trans (le_sum_range Cs (by omega))

theorem partLin (K : Construction N ε) (hdeg : ∀ H q G, HeatSeedDeg (seedZ K H q G))
    (hKm : KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) (hFS : FlowSeries.Stmt N ε K) :
    FormalZ.PartLin K := by
  intro n Fd H m' f g d j ν hν hf hg hfin hgin
  obtain ⟨c, C, YB, hYB, hset⟩ := flow_setup K hdeg hKm hFl hFS n Fd j
  obtain ⟨hd, hΨ⟩ := hset H m'
  unfold avgLevel
  rw [Lib.Misc.toFine_add]
  exact avg_add hd _ _ (fun _ _ _ => le_rfl) hYB j hΨ _ _ _ _ d (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (Lib.Majorant.toFine_degLE K.b hf) (Lib.Majorant.toFine_degLE K.b hg) (Lib.Majorant.input_FN K.b hν.le f hf hfin) (Lib.Majorant.input_FN K.b hν.le g hg hgin)

end YMFlow.M2.Proofs.FormalZ
