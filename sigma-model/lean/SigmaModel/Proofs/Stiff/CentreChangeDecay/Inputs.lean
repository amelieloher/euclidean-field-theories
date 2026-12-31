module

public import SigmaModel.Proofs.Stiff.DiskExtension.Inputs

/-!
# Agreement of the remainder and of the history at one site (P2:L2842–2846)

Helpers for `CentreChangeDecay.Stmt`: the agreement clauses of `StepRegular` and of
`HistoryControl` at first order, as bounds for differences of `fderiv`.
-/

public section

namespace SigmaModel.CentreChangeDecay

open Compact CentreDiskExtension CompactQuartic CompactMinimumComparison Stiff Finset

private theorem jet_single {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (U : Config X n → ℝ) (q : Config X n) (x : X) (v : Amb n) :
    jet U q ![x] ![v] =
      fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb n)) (Pi.single x v) := by
  unfold jet
  rw [iteratedFDeriv_one_apply]
  rfl

private theorem half_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E}
    (hw : ‖w‖ ≤ 2) : ‖(2 : ℝ)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Real.norm_ofNat]
  linarith

private theorem abs_sub_of_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : E →L[ℝ] ℝ) {c : ℝ} {w : E} (h : |f ((2 : ℝ)⁻¹ • w) - f' ((2 : ℝ)⁻¹ • w)| ≤ c) :
    |f w - f' w| ≤ 2 * c := by
  have he : w = (2 : ℝ) • (2 : ℝ)⁻¹ • w := by
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  generalize (2 : ℝ)⁻¹ • w = v at h he
  subst he
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, Nat.abs_ofNat]
  exact mul_le_mul_of_nonneg_left h zero_le_two

/-- The incoming remainder, for two fields which agree closer than `l` to the site. -/
theorem abs_fderiv_remainder_sub_le {R n : ℕ} [NeZero R] {τ csp b M' p : ℝ} {M : ℕ → ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : Pred.StepRegular τ csp b M M' p U K) {q q' : Config (Site R R) n}
    (hq : q ∈ chart τ) (hq' : q' ∈ chart τ) (x : Site R R) {w : Amb n} (hw : ‖w‖ ≤ 2)
    (l : ℕ) (hl : 1 ≤ l) (hag : ∀ y, siteDist y x < l → q y = q' y) :
    |fderiv ℝ (normalizedExtension (remainder K U)) (fun y => (q y : Amb n)) (Pi.single x w) -
      fderiv ℝ (normalizedExtension (remainder K U)) (fun y => (q' y : Amb n))
        (Pi.single x w)| ≤ 2 * (M' * Real.exp csp * Real.exp (-csp * l)) := by
  obtain ⟨_, _, _, hj⟩ := h
  have hv : ∀ j : Fin 1, ‖![(2 : ℝ)⁻¹ • w] j‖ ≤ 1 := fun j => by
    fin_cases j
    simpa using half_norm_le hw
  have h1 := (hj 1 le_rfl (by norm_num) ![x] ![(2 : ℝ)⁻¹ • w] hv q hq).2 q' hq' 0 (l - 1)
    (fun y hy => hag y (by
      simp only [Matrix.cons_val_zero] at hy
      omega))
  rw [jet_single, jet_single, ite_eq_left (by norm_num : (1 : ℕ) < 8)] at h1
  have he : Real.exp (-csp * ((l - 1 : ℕ) : ℝ)) * M' =
      M' * Real.exp csp * Real.exp (-csp * l) := by
    rw [mul_comm, mul_assoc, ← Real.exp_add, Nat.cast_sub hl, Nat.cast_one]
    congr 2
    ring
  rw [he] at h1
  have hs : (Pi.single x ((2 : ℝ)⁻¹ • w) : Site R R → Amb n) =
      (2 : ℝ)⁻¹ • Pi.single x w := Pi.single_smul' x _ _
  rw [hs] at h1
  exact abs_sub_of_half _ _ h1

variable {g : Grid} {d : ℕ}

/-- The first derivative of `log Z` in the fine field is a joint jet. -/
theorem fderiv_historyLog (D : ConditionalData g d) {Ch ch vh : ℝ}
    (h : D.HistoryControl Ch ch vh) (V : Config g.Y (d+1)) (hV : V ∈ chart (4 * D.tests.τ))
    (q : Config g.X (d+1)) (hq : q ∈ chart D.tests.τ) (x : g.X) (v : Amb (d+1)) :
    fderiv ℝ (historyLog D V) (fun x => (q x : Amb (d+1))) (Pi.single x v) =
      Hist.jointJet (fun r => Real.log (D.Z r)) (q, V) ![Sum.inl x] ![v] := by
  obtain ⟨_, hsm, hpos, _, _⟩ := h
  set f : (g.X ⊕ g.Y → Amb (d+1)) → ℝ :=
    normalizedExtension ((fun r => Real.log (D.Z r)) ∘ splitState) with hf
  set L : (g.X → Amb (d+1)) →L[ℝ] (g.X ⊕ g.Y → Amb (d+1)) :=
    ContinuousLinearMap.pi (Sum.elim (fun x => ContinuousLinearMap.proj x) fun _ => 0) with hL
  set c : g.X ⊕ g.Y → Amb (d+1) := Sum.elim (fun _ => 0) (fun Y => (V Y : Amb (d+1))) with hc
  have haff (w : g.X → Amb (d+1)) : Sum.elim w (fun Y => (V Y : Amb (d+1))) = L w + c := by
    funext z
    rcases z with x | Y <;> simp [hL, hc]
  have hsingle : L (Pi.single x v) = Pi.single (Sum.inl x) v := by
    funext z
    rcases z with y | Y
    · by_cases h : y = x
      · subst y
        simp [hL]
      · simp [hL, h]
    · simp [hL]
  have hflog : f = fun w => Real.log (normalizedExtension (D.Z ∘ splitState) w) := by
    funext w
    rw [hf]
    unfold normalizedExtension
    split_ifs
    · rfl
    · rw [Real.log_zero]
  have hlog : historyLog D V = fun w => f (L w + c) := by
    funext w
    rw [hflog, ← haff]
    rfl
  have hr : (q, V) ∈ D.HistoryDomain := ⟨hq, hV⟩
  have hpt : (fun z => (joinState (q, V) z : Amb (d+1))) =
      L (fun x => (q x : Amb (d+1))) + c := by
    rw [← haff]
    funext z
    rcases z with x | Y <;> rfl
  have hopen : IsOpen (ambientChart (splitState ⁻¹' D.HistoryDomain :
      Set (Config (g.X ⊕ g.Y) (d+1)))) := by
    refine CompactLocalCentres.isOpen_ambientChart _ ?_
    have h1 : Continuous (splitState (X := g.X) (Y := g.Y) (n := d+1)) := by
      unfold splitState
      fun_prop
    refine IsOpen.preimage h1 (IsOpen.prod ?_ ?_)
    all_goals
      unfold chart
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun e => isOpen_lt ?_ continuous_const
      unfold chord
      fun_prop
  have hmem : (L (fun x => (q x : Amb (d+1))) + c) ∈
      ambientChart (splitState ⁻¹' D.HistoryDomain) := by
    rw [← hpt]
    refine ⟨fun z => spin_ne_zero _, ?_⟩
    have he : (fun z => unitSpin (joinState (q, V) z : Amb (d+1)) (spin_ne_zero _)) =
        joinState (q, V) := funext fun z => unitSpin_coe _
    rw [he]
    exact hr
  have hZ : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (D.Z ∘ splitState))
      (L (fun x => (q x : Amb (d+1))) + c) := hsm.contDiffAt (hopen.mem_nhds hmem)
  have hZ0 : normalizedExtension (D.Z ∘ splitState) (L (fun x => (q x : Amb (d+1))) + c) ≠
      0 := by
    rw [← hpt, CompactMinimumComparison.normalizedExtension_coe]
    exact (hpos _ hr).ne'
  have hfs : DifferentiableAt ℝ f (L (fun x => (q x : Amb (d+1))) + c) := by
    rw [hflog]
    exact (hZ.log hZ0).differentiableAt (by simp)
  unfold Hist.jointJet
  rw [jet_single, hpt, ← hf, hlog, fderiv_comp_affine L c hfs, hsingle]

/-- `-log Z` for two pairs of fields which agree near the block of the site. -/
theorem abs_fderiv_historyLog_sub_le (D : ConditionalData g d) {Ch ch vh : ℝ}
    (h : D.HistoryControl Ch ch vh) (hvh : 0 ≤ vh) (hsmall : Ch * Real.exp (-ch * D.b) ≤ 1)
    {V V' : Config g.Y (d+1)} (hV : V ∈ chart (4 * D.tests.τ))
    (hV' : V' ∈ chart (4 * D.tests.τ)) {q q' : Config g.X (d+1)} (hq : q ∈ chart D.tests.τ)
    (hq' : q' ∈ chart D.tests.τ) (x : g.X) {w : Amb (d+1)} (hw : ‖w‖ ≤ 2) (l : ℕ)
    (hag : ∀ k : ℕ, (g.L + 1) * (k + 4) < l →
      (∀ Y, siteDist Y (g.index x) ≤ k → V Y = V' Y) ∧
      ∀ y, siteDist (g.index y) (g.index x) ≤ k → q y = q' y) :
    |fderiv ℝ (historyLog D V) (fun y => (q y : Amb (d+1))) (Pi.single x w) -
      fderiv ℝ (historyLog D V') (fun y => (q' y : Amb (d+1))) (Pi.single x w)| ≤
      4 * Real.exp (5 * vh) * Real.exp (-vh * ((l : ℝ) / (g.L + 1))) := by
  have hv : ∀ j : Fin 1, ‖![(2 : ℝ)⁻¹ • w] j‖ ≤ 1 := fun j => by
    fin_cases j
    simpa using half_norm_le hw
  have hadm : Hist.admissibleJet (![Sum.inl x] : Fin 1 → g.X ⊕ g.Y) :=
    ⟨le_rfl, Or.inl (by norm_num)⟩
  have hjet := h.2.2.2.2
  have hsize (r : Config g.X (d+1) × Config g.Y (d+1)) (hr : r ∈ D.HistoryDomain) :
      |Hist.jointJet (fun r => Real.log (D.Z r)) r ![Sum.inl x] ![(2 : ℝ)⁻¹ • w]| ≤ 1 := by
    have h0 := (hjet r hr 1 _ _ hadm hv).1
    refine h0.trans (le_trans ?_ hsmall)
    have hC : 0 ≤ Ch := by
      by_contra hneg
      exact absurd ((abs_nonneg _).trans h0)
        (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hneg) (Real.exp_pos _)))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have := mul_nonneg hvh (Nat.cast_nonneg (α := ℝ)
      (diameter (Stiff.blockLabel g ∘ (![Sum.inl x] : Fin 1 → g.X ⊕ g.Y))))
    linarith
  have hL : (0 : ℝ) < (g.L : ℝ) + 1 := by positivity
  have key : |Hist.jointJet (fun r => Real.log (D.Z r)) (q, V) ![Sum.inl x]
        ![(2 : ℝ)⁻¹ • w] -
      Hist.jointJet (fun r => Real.log (D.Z r)) (q', V') ![Sum.inl x] ![(2 : ℝ)⁻¹ • w]| ≤
      2 * Real.exp (5 * vh) * Real.exp (-vh * ((l : ℝ) / (g.L + 1))) := by
    rw [mul_assoc, ← Real.exp_add]
    by_cases hfar : (g.L + 1) * 4 < l
    · set m := (l - 1) / (g.L + 1) with hm
      have h4 : 4 ≤ m := by
        rw [hm, Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
        exact Nat.le_sub_one_of_lt hfar
      have hmk : m - 4 + 4 = m := Nat.sub_add_cancel h4
      have hlt : (g.L + 1) * (m - 4 + 4) < l := by
        rw [hmk]
        have := Nat.mul_div_le (l - 1) (g.L + 1)
        rw [← hm] at this
        omega
      have hle : l ≤ (g.L + 1) * (m - 4 + 5) := by
        rw [show m - 4 + 5 = m + 1 by omega]
        have := Nat.lt_mul_div_succ (l - 1) (Nat.succ_pos g.L)
        rw [Nat.succ_eq_add_one, ← hm] at this
        omega
      have hkr : (l : ℝ) / (g.L + 1) ≤ ((m - 4 : ℕ) : ℝ) + 5 := by
        rw [div_le_iff₀ hL, mul_comm]
        exact_mod_cast hle
      obtain ⟨hVa, hqa⟩ := hag _ hlt
      have h1 := (hjet (q, V) ⟨hq, hV⟩ 1 _ _ hadm hv).2 (q', V') ⟨hq', hV'⟩ 0 (m - 4)
        (fun j hj => by
          rcases j with y | Y
          · exact hqa y hj
          · exact hVa Y hj)
      refine h1.trans ?_
      have he : Ch * Real.exp (-ch * D.b - vh * ((m - 4 : ℕ) : ℝ)) =
          Ch * Real.exp (-ch * D.b) * Real.exp (-vh * ((m - 4 : ℕ) : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [he]
      refine (mul_le_of_le_one_left (Real.exp_nonneg _) hsmall).trans ?_
      refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_nonneg _)
        one_le_two)
      have := mul_le_mul_of_nonneg_left hkr hvh
      linarith
    · have hl : (l : ℝ) / (g.L + 1) ≤ 5 := by
        rw [div_le_iff₀ hL]
        have h1 : (l : ℝ) ≤ ((g.L : ℝ) + 1) * 4 := by exact_mod_cast not_lt.mp hfar
        linarith
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (hsize (q, V) ⟨hq, hV⟩) (hsize (q', V') ⟨hq', hV'⟩)).trans ?_
      rw [one_add_one_eq_two]
      refine le_mul_of_one_le_right zero_le_two (Real.one_le_exp ?_)
      have := mul_le_mul_of_nonneg_left hl hvh
      linarith
  have hs : (Pi.single x ((2 : ℝ)⁻¹ • w) : g.X → Amb (d+1)) =
      (2 : ℝ)⁻¹ • Pi.single x w := Pi.single_smul' x _ _
  rw [← fderiv_historyLog D h V hV q hq, ← fderiv_historyLog D h V' hV' q' hq', hs] at key
  refine (abs_sub_of_half _ _ key).trans_eq ?_
  ring

end SigmaModel.CentreChangeDecay
