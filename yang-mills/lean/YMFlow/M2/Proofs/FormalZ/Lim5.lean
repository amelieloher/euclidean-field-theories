module

public import YMFlow.M2.Proofs.FormalZ.Lim4
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04

/-!
# x.formalz, helper: `FormalZ.PartLim`, assembly
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Function Filter

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-- The majorants of the vertices `Y_i`, `1 ≤ i ≤ j`, uniform in the level and at the limit. -/
def PsiOf (b : ℕ) (νs Cs : ℕ → ℝ) (j : ℕ) : ℕ → Lib.Majorant.EF (FineZ b) (Link ℤ) N := fun i =>
  if 1 ≤ i ∧ i ≤ j then Yr b (max (Cs i) 0) (νs i) (i + 2) else fun _ _ => ⊤

theorem le_PsiOf (b : ℕ) (νs Cs : ℕ → ℝ) (j : ℕ) (Y : ℕ → MFam (FineZ b) (Link ℤ) N)
    (hdeg : ∀ i, 1 ≤ i → ∀ d, i + 2 < d → Y i d = 0)
    (hK : ∀ i, 1 ≤ i → i ≤ j → ∀ d, kernANorm (posZ b) (νs i) (Y i d) ≤ ENNReal.ofReal (Cs i)) :
    ∀ i d s, ‖Y i d s‖ₑ ≤ PsiOf b νs Cs j i d s := by
  intro i d s
  by_cases hi : 1 ≤ i ∧ i ≤ j
  · simp only [PsiOf, if_pos hi]
    exact le_Yr b (Y i) (hdeg i hi.1) (fun d => (hK i hi.1 hi.2 d).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))) d s
  · simp [PsiOf, hi]

theorem PsiOf_bound {b : ℕ} (hb : b ≠ 0) {νs Cs : ℕ → ℝ} (hνs : ∀ i, 1 ≤ i → 0 < νs i) {j : ℕ} {r : ℝ}
    (hr : ∀ i, 1 ≤ i → i ≤ j → r ≤ νs i / 2) :
    ∀ i, i + 1 ≤ j → (PsiOf (N := N) b νs Cs j (i + 1)).DegLE (i + 3) ∧
      Lib.Majorant.YBound (posZ b) r (PsiOf (N := N) b νs Cs j (i + 1))
        (∑ k ∈ Finset.range (j + 1), YBr N (max (Cs k) 0) (νs k) (k + 2)) := by
  intro i hi
  simp only [PsiOf, if_pos (⟨by omega, hi⟩ : 1 ≤ i + 1 ∧ i + 1 ≤ j)]
  refine ⟨fun d hd => Yr_deg (N := N) b _ _ (i + 1 + 2) d (by omega), ?_⟩
  refine YBound_le_of (YBound_mono (posZ b) (hr (i + 1) (by omega) hi)
    (ybound_Yr hb (le_max_right _ _) (hνs (i + 1) (by omega)) (by omega))) ?_
  exact Finset.single_le_sum (f := fun k => YBr N (max (Cs k) 0) (νs k) (k + 2)) (fun _ _ => zero_le)
    (Finset.mem_range.2 (by omega))

theorem partLim (K : Construction N ε) (hdeg : ∀ H q G, HeatSeedDeg (seedZ K H q G))
    (hKm : KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) (hFS : FlowSeries.Stmt N ε K) :
    FormalZ.PartLim K := by
  intro n Fd d j ν hν
  have hb : K.b ≠ 0 := K.b_pos.ne'
  obtain ⟨Kinf, c, C, hKinf, hc, hC, hdec, hΓlim, hJlim⟩ := lim_setup K hKm hFl
  obtain ⟨hII, -, -⟩ := hFS n Fd.isFlow.1 Fd
  choose! νs Cs hνs hCs using hII
  set ν' := rateOf ν c (fun i => νs i / 2) j
  have hν' : 0 < ν' := rateOf_pos hν hc (fun i hi => half_pos (hνs i hi)) j
  refine ⟨ν', hν', fun H f hf hfin => ?_⟩
  set Ψ := PsiOf (N := N) K.b νs Cs j
  set YB := ∑ k ∈ Finset.range (j + 1), YBr N (max (Cs k) 0) (νs k) (k + 2)
  have hYB : YB ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => YBr_ne_top _ _ _ _
  have hr : ∀ i, 1 ≤ i → i ≤ j → ν' ≤ νs i / 2 := fun i hi hij => rateOf_le hi hij ν c _
  have hΨν := PsiOf_bound (N := N) (Cs := Cs) hb hνs hr
  have hΨ0 := PsiOf_bound (N := N) (Cs := Cs) (j := j) hb hνs (r := 0) (fun i hi _ => (half_pos (hνs i hi)).le)
  have hdg : ∀ (G : ℕ → (l : ℕ) → Form N l) i, 1 ≤ i → ∀ d, i + 2 < d → seedZ K H n G i d = 0 :=
    fun G i hi d hd => hdeg H n G i hi d (Or.inl hd)
  have hYΨ : ∀ m i d s, ‖seedZ K H n (actionForms (Fd.W m)) i d s‖ₑ ≤ Ψ i d s := fun m =>
    le_PsiOf K.b νs Cs j _ (hdg _) (fun i hi hij d => ((hCs i hi H).1 m).2.1 d)
  have hYΨ' : ∀ i d s, ‖seedZ K H n (actionForms Fd.Winf) i d s‖ₑ ≤ Ψ i d s :=
    le_PsiOf K.b νs Cs j _ (hdg _)
      (fun i hi hij d => ((hCs i hi H).2 Fd.Winf Fd.ainf Fd.isLimit Kinf hKinf).2.1 d)
  have hdm : ∀ m, Dom (posZ K.b) (gammaZ K (Kseq K.params m)) (jZ K (Kseq K.params m)) (Lib.Majorant.Gm K.b c C) (Lib.Majorant.Sm K.b c C)
      (Lib.Majorant.SJm K.b c C) (ENNReal.ofReal C) (1 + ENNReal.ofReal C) (1 + ENNReal.ofReal C) (1 + Lib.Majorant.mGc c C) (Lib.Majorant.mGc c C) :=
    fun m => dom_K K _ hc hC (hdec _ (Or.inr ⟨m, rfl⟩)).1 (hdec _ (Or.inr ⟨m, rfl⟩)).2
  have hdi := dom_K K Kinf hc hC (hdec _ (Or.inl rfl)).1 (hdec _ (Or.inl rfl)).2
  have hl : LimDom (posZ K.b) (fun m => gammaZ K (Kseq K.params m)) (gammaZ K Kinf)
      (fun m => jZ K (Kseq K.params m)) (jZ K Kinf) (Lib.Majorant.Gm K.b c C) (Lib.Majorant.Sm K.b c C) (Lib.Majorant.SJm K.b c C) (ENNReal.ofReal C)
      (1 + ENNReal.ofReal C) (1 + ENNReal.ofReal C) (1 + Lib.Majorant.mGc c C) (Lib.Majorant.mGc c C) :=
    ⟨hdm, hdi, fun x y => hΓlim x.1 y.1, fun x f => hJlim x.1 f⟩
  set Φ : Lib.Majorant.EF (FineZ K.b) (Link ℤ) N := fun d s => ‖ZPoly.toFine K.b f d s‖ₑ
  have hpt := tendsto_avg hl (fun m i => seedZ K H n (actionForms (Fd.W m)) i)
    (fun i => seedZ K H n (actionForms Fd.Winf) i) Ψ hYΨ hYΨ' (fun i d s => tendsto_seed K H Fd i d s) hYB j hΨ0
    (fun _ => f.toFine K.b) (f.toFine K.b) Φ d (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) (Lib.Majorant.toFine_degLE K.b hf)
    (Lib.Majorant.input_FN K.b hν.le f hf hfin) (fun _ _ => tendsto_const_nhds)
  set g := formalAvgZ (gammaZ K Kinf) (jZ K Kinf) (fun i => seedZ K H n (actionForms Fd.Winf) i) j (f.toFine K.b)
  refine ⟨g, ?_⟩
  have hM : (1 : ℝ≥0∞) + Lib.Majorant.mGc c C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, Lib.Majorant.mGc_ne_top c C⟩
  obtain ⟨Cst, hCst, hmain⟩ := FN_eavg_le (N := N) (posZ K.b) hν'.le (g := ENNReal.ofReal C)
    ENNReal.ofReal_ne_top (Lib.Majorant.mGc_ne_top c C) le_self_add hM le_self_add hM hYB j d
  set E := eavg (Lib.Majorant.Gm K.b c C) (Lib.Majorant.Sm K.b c C) (Lib.Majorant.SJm K.b c C) Ψ j Φ
  have hνc := rateOf_le_c ν c (fun i => νs i / 2) j
  have hE : Lib.Majorant.FN (posZ K.b ∘ Sum.inr) ν' E ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hCst ?_) (hmain _ _ _ _ _ (Lib.Majorant.Gm_le hc.le hC) (Lib.Majorant.rowG hc hC hνc)
      (Lib.Majorant.rowS hb hc hC hνc) (Lib.Majorant.rowSJ hb hc hC hνc) hΨν (Lib.Majorant.toFine_degLE K.b hf))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)) (ne_top_of_le_ne_top hfin
        (Lib.Majorant.wnorm_mono (rateOf_le_nu ν c _ j) f))) (Lib.Majorant.FN_toFine_le K.b f d hf)
  have hE2 : Lib.Majorant.FN (posZ K.b ∘ Sum.inr) ν' (E + E) ≠ ⊤ := by
    rw [Lib.Majorant.FN_add]; exact ENNReal.add_ne_top.2 ⟨hE, hE⟩
  have hAm : ∀ m d s, ‖avgLevel K H n Fd.W m f j d s‖ₑ ≤ E d s := fun m =>
    avg_le _ _ (hdm m).hG _ _ (hdm m).hS _ (hdm m).hSJ (fun i => seedZ K H n (actionForms (Fd.W m)) i) Ψ
      (hYΨ m) j _ Φ (fun _ _ => le_rfl)
  have hg : ∀ d s, ‖g d s‖ₑ ≤ E d s :=
    avg_le _ _ hdi.hG _ _ hdi.hS _ hdi.hSJ _ Ψ hYΨ' j _ Φ (fun _ _ => le_rfl)
  have hFN := FN_tendsto_zero (posZ K.b ∘ Sum.inr) ν' (fun m d s => avgLevel K H n Fd.W m f j d s - g d s)
    (E + E) hE2 (fun m d s => (enorm_sub_le).trans (add_le_add (hAm m d s) (hg d s)))
    (fun d s => by simpa [avgLevel] using (hpt d s).sub_const (g d s))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFN (fun _ => zero_le)
    (fun m => Lib.Majorant.wnorm_le_FN hb hν'.le _)

end YMFlow.M2.Proofs.FormalZ
