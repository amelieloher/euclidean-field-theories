module

public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Ward.Ward01

/-!
# x.formalz, helper: the algebraic part (`PartAlg`)

Degree, parity, constants and symmetry of `formalAvgZ`, by induction on the order; no convergence is used.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type}

variable [DecidableEq Fi] [DecidableEq Co]

theorem MG_zero_of (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (G f : MFam Fi Co N) (d : ℕ)
    (h : ∀ a : Fin (d + 1), (∀ x α, MFam.bracket Γ J f x α a = 0) ∨ ∀ y α, MFam.dfine G y α (d - a) = 0) :
    MFam.MG Γ J G f d = 0 := by
  have h0 : (fun s : Fin d → MSlot Fi Co N => ∑ a : Fin (d + 1), ∑' t : Fi × Fi × LieIdx N,
      Γ t.1 t.2.1 * MFam.bracket Γ J f t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
        MFam.dfine G t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)) = 0 := by
    funext s
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases h a with h1 | h1
    · simp [h1]
    · simp [h1]
  show MKern.sym _ = 0
  rw [h0, Lib.Misc.sym_zero]

theorem formalAvgZ_zero (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) (f : MFam Fi Co N) :
    formalAvgZ Γ J Y 0 f = MFam.gaussAvg Γ J f := by
  rw [formalAvgZ]

theorem formalAvgZ_succ (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) (j : ℕ) (f : MFam Fi Co N)
    (d : ℕ) (s : Fin d → Co × LieIdx N) :
    formalAvgZ Γ J Y (j + 1) f d s =
      -∑ i : Fin (j + 1), formalAvgZ Γ J Y (j - i) (MFam.MG Γ J (Y (i + 1)) f) d s := by
  rw [formalAvgZ]

/-! ## Degree -/

theorem avg_deg (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N)
    (hY : ∀ (i : ℕ) d, i + 3 < d → Y (i + 1) d = 0) :
    ∀ j (f : MFam Fi Co N) (D : ℕ), f.DegLE D → ∀ d, D + j < d → formalAvgZ Γ J Y j f d = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro f D hf d hd
  rcases j with _ | j
  · rw [formalAvgZ_zero]
    exact Lib.Ward.gaussAvg_zero_of Γ J f (fun d => D < d) (fun d h => by omega) hf d hd
  · funext s
    rw [formalAvgZ_succ]
    simp only [Pi.zero_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hMG : (MFam.MG Γ J (Y (i + 1)) f).DegLE (D + i + 1) := by
      intro e he
      refine MG_zero_of Γ J _ f e fun a => ?_
      by_cases ha : D ≤ (a : ℕ)
      · left
        intro x α
        refine Lib.Ward.bracket_zero_of Γ J f x α (fun d => D ≤ d) (fun d h => by omega) ?_ a ha
        intro d' hd'
        exact Lib.Ward.dfine_zero_of f x α d' (hf _ (by omega))
      · right
        intro y α
        exact Lib.Ward.dfine_zero_of _ y α _ (hY i _ (by omega))
    have h := ih (j - i) (by omega) _ (D + i + 1) hMG d (by omega)
    rw [h]
    rfl

/-! ## Parity -/

theorem odd_iff_mod (n : ℕ) : Odd n ↔ n % 2 = 1 := Nat.odd_iff

theorem avg_par (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N)
    (hY : ∀ (i : ℕ), Lib.Ward.MPar (Y (i + 1)) (i + 1)) :
    ∀ j (f : MFam Fi Co N) (p : ℕ), Lib.Ward.MPar f p → Lib.Ward.MPar (formalAvgZ Γ J Y j f) (p + j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro f p hf l hl
  rw [odd_iff_mod] at hl
  rcases j with _ | j
  · show formalAvgZ Γ J Y 0 f l = 0
    rw [formalAvgZ_zero]
    exact Lib.Ward.gaussAvg_zero_of Γ J f (fun d => (d + p) % 2 = 1) (fun d h => by omega)
      (fun d h => hf d ((odd_iff_mod _).2 h)) l (by omega)
  · funext s
    show formalAvgZ Γ J Y (j + 1) f l s = 0
    rw [formalAvgZ_succ, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hMG : Lib.Ward.MPar (MFam.MG Γ J (Y (i + 1)) f) (p + i + 1) := by
      intro e he
      rw [odd_iff_mod] at he
      refine MG_zero_of Γ J _ f e fun a => ?_
      by_cases ha : ((a : ℕ) + p + 1) % 2 = 1
      · left
        intro x α
        refine Lib.Ward.bracket_zero_of Γ J f x α (fun d => (d + p + 1) % 2 = 1) (fun d h => by omega) ?_ a ha
        intro d' hd'
        exact Lib.Ward.dfine_zero_of f x α d' (hf _ ((odd_iff_mod _).2 (by omega)))
      · right
        intro y α
        have ha' : (a : ℕ) ≤ e := by omega
        exact Lib.Ward.dfine_zero_of _ y α _ (hY i _ ((odd_iff_mod _).2 (by omega)))
    have h := ih (j - i) (by omega) _ (p + i + 1) hMG l ((odd_iff_mod _).2 (by omega))
    exact congrFun h s

/-! ## Constants -/

theorem avg_of_zero (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) :
    ∀ j, formalAvgZ Γ J Y j (0 : MFam Fi Co N) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases j with _ | j
  · rw [formalAvgZ_zero]
    funext d
    exact Lib.Ward.gaussAvg_zero_of Γ J 0 (fun _ => True) (fun _ _ => trivial) (fun _ _ => rfl) d trivial
  · funext d s
    rw [formalAvgZ_succ, Pi.zero_apply, Pi.zero_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : MFam.MG Γ J (Y (i + 1)) (0 : MFam Fi Co N) = 0 := by
      funext e
      refine MG_zero_of Γ J _ _ e fun a => Or.inl fun x α => ?_
      exact Lib.Ward.bracket_zero_of Γ J 0 x α (fun _ => True) (fun _ _ => trivial)
        (fun d _ => Lib.Ward.dfine_zero_of 0 x α d rfl) a trivial
    rw [h0, ih (j - i) (by omega)]
    rfl

theorem avg_const (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) (f : MFam Fi Co N)
    (hf : f.DegLE 0) (j : ℕ) (hj : 1 ≤ j) : formalAvgZ Γ J Y j f = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  funext d s
  rw [formalAvgZ_succ, Pi.zero_apply, Pi.zero_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : MFam.MG Γ J (Y (i + 1)) f = 0 := by
    funext e
    refine MG_zero_of Γ J _ _ e fun a => Or.inl fun x α => ?_
    exact Lib.Ward.bracket_zero_of Γ J f x α (fun _ => True) (fun _ _ => trivial)
      (fun d _ => Lib.Ward.dfine_zero_of f x α d (hf _ (by omega))) a trivial
  rw [h0, avg_of_zero]
  rfl

/-! ## Symmetry -/

omit [DecidableEq Fi] [DecidableEq Co] in
theorem sym_symm {d : ℕ} (F : MKern Fi Co N d) : Lib.Gaussian.IsSymK (MKern.sym F) := by
  intro σ s
  unfold MKern.sym
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => rfl

omit [DecidableEq Fi] [DecidableEq Co] in
theorem lap_symm (Γ : Fi → Fi → ℝ) {d : ℕ} (F : MKern Fi Co N (d + 2)) (hF : Lib.Gaussian.IsSymK F) :
    Lib.Gaussian.IsSymK (MKern.lap Γ F) := by
  intro σ s
  unfold MKern.lap MKern.trace
  congr 1
  refine tsum_congr fun t => ?_
  unfold traceArg
  rw [show F (Fin.cons (Sum.inl t.1, t.2.2) (Fin.cons (Sum.inl t.2.1, t.2.2) (s ∘ ⇑σ))) =
    F (Fin.cons (Sum.inl t.1, t.2.2) (Fin.cons (Sum.inl t.2.1, t.2.2) s)) from ((Lib.Gaussian.symm_cons ((Lib.Gaussian.symm_cons hF) _)) _) σ s]

omit [DecidableEq Fi] [DecidableEq Co] in
theorem iterate_lapF_symm (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N) :
    ∀ k d, Lib.Gaussian.IsSymK (((MFam.lapF Γ)^[k] P.symF) d)
  | 0, d => sym_symm (P d)
  | k + 1, d => by
    rw [Function.iterate_succ_apply']
    exact lap_symm Γ _ (sym_symm _)

omit [DecidableEq Fi] [DecidableEq Co] in
theorem heat_symm (Γ : Fi → Fi → ℝ) (t : ℝ) (P : MFam Fi Co N) (d : ℕ) : Lib.Gaussian.IsSymK (MFam.heat Γ t P d) := by
  intro σ s
  unfold MFam.heat
  refine tsum_congr fun k => ?_
  rw [iterate_lapF_symm Γ P k d σ s]

omit [DecidableEq Fi] in
theorem substJ_symm (J : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) (hF : Lib.Gaussian.IsSymK F) :
    Lib.Gaussian.IsSymK (MKern.substJ J F) := by
  intro σ s
  unfold MKern.substJ
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl (Fi ⊕ Co))).tsum_eq]
  refine tsum_congr fun e => ?_
  simp only [substTerm, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.id_comp]
  congr 1
  · exact Equiv.prod_comp σ (fun i => slotS J (e i) (s i).1)
  · exact hF σ (fun i => (e i, (s i).2))

theorem avg_symm (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) :
    ∀ j (f : MFam Fi Co N) d, Lib.Gaussian.IsSymK (formalAvgZ Γ J Y j f d) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro f d
  rcases j with _ | j
  · rw [formalAvgZ_zero]
    exact substJ_symm J _ (heat_symm Γ 1 f d)
  · intro σ s
    rw [formalAvgZ_succ, formalAvgZ_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ih (j - i) (by omega) _ d σ s

/-! ## `PartAlg` -/

omit [DecidableEq Fi] [DecidableEq Co] in
theorem seed_par {Y : ℕ → MFam Fi Co N} (hY : HeatSeedDeg Y) (i : ℕ) : Lib.Ward.MPar (Y (i + 1)) (i + 1) := by
  intro l hl
  rw [odd_iff_mod] at hl
  refine hY (i + 1) (by omega) l ?_
  by_cases h : i + 1 + 2 < l
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem partAlg {ε : ℝ} (K : Construction N ε) (hdeg : ∀ H q G, HeatSeedDeg (seedZ K H q G)) :
    FormalZ.PartAlg K := by
  intro c Cj n W H m' f d j
  have hY := hdeg H n (actionForms (W m'))
  refine ⟨fun hf => ?_, fun i hi => ?_, fun hf hj => ?_, fun e s σ => ?_⟩
  · exact avg_deg _ _ _ (Lib.Ward.seed_deg hY) j _ d (fun e he => Lib.Ward.toFine_zero_of f e (hf e he))
  · exact avg_par _ _ _ (seed_par hY) j _ i (fun l hl => Lib.Ward.toFine_zero_of f l (hi l hl))
  · exact avg_const _ _ _ _ (fun e he => Lib.Ward.toFine_zero_of f e (hf e he)) j hj
  · exact avg_symm _ _ _ j _ e σ s

end YMFlow.M2.Proofs.FormalZ
