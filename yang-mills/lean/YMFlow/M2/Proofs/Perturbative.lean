module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M1.Statements.Facts

/-!
# p.perturbative (03:74-88, proof 08:302-398): the perturbative flow

Existence: the sequence of levels of x.pertstep (Step 2) starting from Wilson's action, replaced by the
actions with common bounds of x.pertlimits (Step 7); part (iii) passes to them by x.pertstep (Step 1),
since it reads only the determined derivatives. Uniqueness: induction on the level with x.pertstep (Step 3).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Perturbative

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- Local actions with (ii) at the level `m`, with their own bounds. -/
private structure Lev (K : Construction N ε) (q m : ℕ) where
  c : ℝ
  Cj : ℕ → ℝ
  W : Fin (q + 1) → LocalAction N c Cj
  level : M2.PertLevel K q m W

/-- Steps 1 and 2 of the proof, iterated: levels with (ii) and (iii) from a given initial level. -/
private theorem exists_seq {K : Construction N ε} (hS : M2.PertStep.PartStep N ε K) {q : ℕ} (hq : 1 ≤ q)
    (L₀ : Lev K q 0) :
    ∃ (L : (m : ℕ) → Lev K q m) (a : ℕ → ℕ → ℝ), L 0 = L₀ ∧
      ∀ m, M2.Reproduces K q (L m).W (a m) (L (m + 1)).W := by
  have step : ∀ m (L : Lev K q m), ∃ (L' : Lev K q (m + 1)) (a : ℕ → ℝ),
      M2.Reproduces K q L.W a L'.W := fun m L => by
    obtain ⟨a, c', Cj', W', hL', hR⟩ := hS q m hq L.c L.Cj L.W L.level
    exact ⟨⟨c', Cj', W', hL'⟩, a, hR⟩
  choose next a ha using step
  let L : (m : ℕ) → Lev K q m := fun m => Nat.rec L₀ next m
  exact ⟨L, fun m => a m (L m), rfl, fun m => ha m (L m)⟩

/-- (e.change) reads the next forms only in the weights `≤ 2q+1`. -/
private theorem jetChange_congr {K : Construction N ε} {H : HaarChart N} {q : ℕ} {Kq : Kern}
    {G G₁ G₂ : ℕ → (l : ℕ) → Form N l} {a : ℕ → ℝ}
    (h : ∀ h l, 1 ≤ l → l + 2 * h ≤ 2 * q + 3 → G₂ h l = G₁ h l) (hJ : M2.IsJetChange K H q Kq G a G₁) :
    M2.IsJetChange K H q Kq G a G₂ := by
  intro i l hl hw
  rw [hJ i l hl hw]
  exact Finset.sum_congr rfl fun j _ => by rw [h (i - j) l (by omega) (by omega)]

/-- Part (iii) depends only on the derivatives in the weights `≤ 2q+1` (Step 1). -/
private theorem reproduces_congr {K : Construction N ε} (hC : M2.PertStep.PartChange N ε K) (H : HaarChart N)
    {q m : ℕ} {c₁ c₂ c₃ c₄ : ℝ} {C₁ C₂ C₃ C₄ : ℕ → ℝ} {W : Fin (q + 1) → LocalAction N c₁ C₁}
    {W₁ : Fin (q + 1) → LocalAction N c₂ C₂} {V : Fin (q + 1) → LocalAction N c₃ C₃}
    {V₁ : Fin (q + 1) → LocalAction N c₄ C₄} {a : ℕ → ℝ} (hW : M2.PertLevel K q m W)
    (hV : M2.PertLevel K q m V)
    (h : ∀ h l, 1 ≤ l → l + 2 * h ≤ 2 * q + 3 → actionForms V h l = actionForms W h l)
    (h₁ : ∀ h l, 1 ≤ l → l + 2 * h ≤ 2 * q + 3 → actionForms V₁ h l = actionForms W₁ h l)
    (hR : M2.Reproduces K q W a W₁) : M2.Reproduces K q V a V₁ :=
  (hC q c₃ C₃ V (Kseq K.params m) hV.1 hV.2.2.2 (actionForms W)
    (fun i l hl hw => (h i l (by omega) hw).symm) a c₄ C₄ V₁ H).2
    (jetChange_congr h₁ ((hC q c₁ C₁ W (Kseq K.params m) hW.1 hW.2.2.2 (actionForms W)
      (fun _ _ _ _ => rfl) a c₂ C₂ W₁ H).1 hR))

/-- Existence of the flow with its limits. -/
private theorem exists_flow {K : Construction N ε} (hPS : M2.PertStep.Stmt N ε K)
    (hPL : M2.PertLimits.Stmt N ε K) (H : HaarChart N) {q : ℕ} (hq : 1 ≤ q) :
    Nonempty (M2.PertFlow K q) := by
  obtain ⟨hI, hC, hS, -, -⟩ := hPS
  obtain ⟨c₀, C₀, W₀, hw, hz, hL₀⟩ := hI.1 q
  obtain ⟨L, a, h0, hR⟩ := exists_seq hS hq ⟨c₀, C₀, W₀, hL₀⟩
  obtain ⟨c', Cj', W', Winf, ainf, hd, hj, hL', hB, hlim⟩ :=
    hPL q hq (fun m => (L m).c) (fun m => (L m).Cj) (fun m => (L m).W) a (fun m => (L m).level) hR
  rw [h0] at hd
  exact ⟨{ c := c', Cj := Cj', a := a, W := W', Winf := Winf, ainf := ainf, isLimit := hlim
           isFlow := ⟨hq, fun U V h => (hd 0 U V h).trans (hw U V h),
            fun i hi U V h => (hd i U V h).trans (hz i hi U V h),
            fun m => ⟨(hL' m).1, (hL' m).2.1, (hL' m).2.2.1⟩,
            fun m => reproduces_congr hC H (L m).level (hL' m) (hj m) (hj (m + 1)) (hR m),
            hB, Winf, ainf, hlim⟩ }⟩

/-- (ii) at every level of a flow, with the domain of the block average. -/
private theorem pertLevel_of_flow {K : Construction N ε} {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    {W : ℕ → Fin (q + 1) → LocalAction N c Cj} (h : IsPerturbativeFlow K q a W) (m : ℕ) :
    M2.PertLevel K q m (W m) := by
  obtain ⟨-, -, -, h2, -, ⟨C, hC⟩, -⟩ := h
  exact ⟨(h2 m).1, (h2 m).2.1, (h2 m).2.2, C, hC m⟩

/-- The forms of an action of the family. -/
private theorem actionForms_eq {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj)
    {h l : ℕ} (hh : h < q + 1) (hl : 1 ≤ l) : actionForms W h l = coverForm (W ⟨h, hh⟩).a l hl := by
  rw [actionForms, dif_pos hl, dif_pos hh]

/-- Step 3: the determined derivatives of two flows agree at every level. -/
private theorem forms_eq {K : Construction N ε} (hPS : M2.PertStep.Stmt N ε K) {q q' : ℕ} {c c' : ℝ}
    {Cj Cj' : ℕ → ℝ} {a a' : ℕ → ℕ → ℝ} {W : ℕ → Fin (q + 1) → LocalAction N c Cj}
    {W' : ℕ → Fin (q' + 1) → LocalAction N c' Cj'} (hF : IsPerturbativeFlow K q a W)
    (hF' : IsPerturbativeFlow K q' a' W') (m : ℕ) :
    ∀ h l, 1 ≤ l → h ≤ min q q' → l + 2 * h ≤ 2 * min q q' + 3 →
      actionForms (W m) h l = actionForms (W' m) h l := by
  induction m with
  | zero =>
    intro h l hl hh _
    rw [actionForms_eq (W 0) (by omega) hl, actionForms_eq (W' 0) (by omega) hl]
    refine hPS.1.2 _ _ _ _ _ _ (fun U V hUV => ?_) l hl
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · exact (hF.2.1 U V hUV).trans (hF'.2.1 U V hUV).symm
    · exact (hF.2.2.1 ⟨h, by omega⟩ hpos.ne' U V hUV).trans
        (hF'.2.2.1 ⟨h, by omega⟩ hpos.ne' U V hUV).symm
  | succ m ih =>
    exact (hPS.2.2.2.1 q q' m hF.1 hF'.1 _ _ _ _ _ _ _ _ (W m) (W' m) (W (m + 1)) (W' (m + 1)) (a m) (a' m)
      (pertLevel_of_flow hF m) (pertLevel_of_flow hF' m) ih (pertLevel_of_flow hF (m + 1))
      (pertLevel_of_flow hF' (m + 1)) (hF.2.2.2.2.1 m) (hF'.2.2.2.2.1 m)).2

/-- Uniqueness of the numbers and of the determined derivatives. -/
private theorem unique {K : Construction N ε} (hPS : M2.PertStep.Stmt N ε K) : M2.FlowUnique K := by
  intro q q' c c' Cj Cj' a a' W W' hF hF'
  refine ⟨fun m => ?_, fun m h hh hh' l hl hw => ?_⟩
  · exact (hPS.2.2.2.1 q q' m hF.1 hF'.1 _ _ _ _ _ _ _ _ (W m) (W' m) (W (m + 1)) (W' (m + 1)) (a m) (a' m)
      (pertLevel_of_flow hF m) (pertLevel_of_flow hF' m) (forms_eq hPS hF hF' m)
      (pertLevel_of_flow hF (m + 1)) (pertLevel_of_flow hF' (m + 1)) (hF.2.2.2.2.1 m)
      (hF'.2.2.2.2.1 m)).1
  · rw [← actionForms_eq (W m) hh hl, ← actionForms_eq (W' m) hh' hl]
    exact forms_eq hPS hF hF' m h l hl (by omega) hw

/-- **Proposition p.perturbative** (03:74-88). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.PertStep.Stmt N ε K) → (_root_.YMFlow.M2.PertConv.Stmt N ε K) → (_root_.YMFlow.M2.PertLimits.Stmt N ε K) → (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧ _root_.YMFlow.Facts.Haar.ChartStmt N) → _root_.YMFlow.M2.Perturbative.Stmt N ε K := by
  intro N ε K hPS _ hPL hH
  obtain ⟨H⟩ := hH.2.2.2
  exact ⟨fun q hq => exists_flow hPS hPL H hq, unique hPS⟩

end YMFlow.M2.Proofs.Perturbative
