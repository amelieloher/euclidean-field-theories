module

public import SigmaModel.Proofs.Lift.ErrorApprox.Tail
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Cost.AngleTensor.History
public import SigmaModel.Defs.Spin.Divergence

/-!
# Chord tails on the two-level law

L3360–L3371. Restrict the admitted extension to the two original levels,
so spatial and parent chord tests use the same true joint law.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.SpinDivergence

open Bg

/-- Uniform chord bounds after restriction to a two-level marginal. -/
theorem joint_tails_of_history {n J i : ℕ} (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ)
    (hn : 3 ≤ n) (hi : i+1 < J) (hc : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (E : ℕ → ℝ≥0∞)
    (h : ∀ k : Fin J, k.val ≤ i+1 → ∀ e : LocChord X k,
      X.locHistoryLaw (n := n) g b β J
        {q | Real.log (b k) / 3 < |locChord g b k e q|} ≤ E k) :
    let μ := X.spinJoint (n := n) g b β i
    (∀ e : EdgeOf (X.Grp i), μ {p | Real.log (b i)/3 <
      Real.sqrt (b i) * ‖(X.per i).diff p.1 e‖} ≤ E i) ∧
    (∀ e : EdgeOf (X.Grp (i+1)), μ {p | Real.log (b (i+1))/3 <
      Real.sqrt (b (i+1)) * ‖(X.per (i+1)).diff p.2 e‖} ≤ E (i+1)) ∧
    (∀ x : X.Grp i, μ {p | Real.log (b i)/3 < Real.sqrt (b i) *
      ‖(p.1 x : Amb n) - p.2 ((X.per i).blockOf (g i) (X.per (i+1)) x)‖} ≤ E i) := by
  intro μ
  let ν := X.locHistoryLaw (n := n) g b β J
  let read : X.LocHistory J n → Config (X.Grp i) n × Config (X.Grp (i+1)) n :=
    fun q => (q ⟨i, by omega⟩, q ⟨i+1, by omega⟩)
  have hm : Measurable read := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hmap : ν.map read = μ := by
    have H := LocHistoryRestriction.proof n hn g A b β J X hc hr (i+1) (by omega)
    unfold μ TorusChain.spinJoint
    rw [← H, Measure.map_map]
    · rfl
    · exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    · exact measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  refine ⟨fun e => ?_, fun e => ?_, fun x => ?_⟩
  · have hmeas : MeasurableSet {p : Config (X.Grp i) n × Config (X.Grp (i+1)) n |
        Real.log (b i)/3 < Real.sqrt (b i) * ‖(X.per i).diff p.1 e‖} := by
      apply measurableSet_lt measurable_const
      unfold Periods.diff
      fun_prop
    rw [← hmap, Measure.map_apply hm hmeas]
    have H := h ⟨i, by omega⟩ (Nat.le_succ i) (.inl e)
    simpa only [locChord, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      Fin.castSucc_mk, read, Set.preimage_ofPred_eq] using H
  · have hmeas : MeasurableSet {p : Config (X.Grp i) n × Config (X.Grp (i+1)) n |
        Real.log (b (i+1))/3 < Real.sqrt (b (i+1)) * ‖(X.per (i+1)).diff p.2 e‖} := by
      apply measurableSet_lt measurable_const
      unfold Periods.diff
      fun_prop
    rw [← hmap, Measure.map_apply hm hmeas]
    have H := h ⟨i+1, by omega⟩ le_rfl (.inl e)
    simpa only [locChord, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      Fin.castSucc_mk, read, Set.preimage_ofPred_eq] using H
  · have hmeas : MeasurableSet {p : Config (X.Grp i) n × Config (X.Grp (i+1)) n |
        Real.log (b i)/3 < Real.sqrt (b i) *
        ‖(p.1 x : Amb n) - p.2 ((X.per i).blockOf (g i) (X.per (i+1)) x)‖} := by
      apply measurableSet_lt measurable_const
      fun_prop
    rw [← hmap, Measure.map_apply hm hmeas]
    have H := h ⟨i, by omega⟩ (Nat.le_succ i) (.inr x)
    simpa only [locChord, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      Fin.castSucc_mk, Fin.succ_mk, read, Set.preimage_ofPred_eq] using H

/-- The three chord bounds are invariant under changing sides past the
specified two-level marginal. -/
theorem joint_tail_prefix_congr {n i : ℕ}
    (t w t' w' : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)]
    [∀ k, NeZero (t' k)] [∀ k, NeZero (w' k)]
    (hs : ∀ k ≤ i+1, t k = t' k ∧ w k = w' k)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (E : ℕ → ℝ≥0∞)
    (h : let X := rectChain t w
      let μ := X.spinJoint (n := n) g b β i
      (∀ e : EdgeOf (X.Grp i), μ {p | Real.log (b i)/3 <
        Real.sqrt (b i) * ‖(X.per i).diff p.1 e‖} ≤ E i) ∧
      (∀ e : EdgeOf (X.Grp (i+1)), μ {p | Real.log (b (i+1))/3 <
        Real.sqrt (b (i+1)) * ‖(X.per (i+1)).diff p.2 e‖} ≤ E (i+1)) ∧
      (∀ x : X.Grp i, μ {p | Real.log (b i)/3 < Real.sqrt (b i) *
        ‖(p.1 x : Amb n) - p.2 ((X.per i).blockOf (g i) (X.per (i+1)) x)‖} ≤ E i)) :
    let X := rectChain t' w'
    let μ := X.spinJoint (n := n) g b β i
    (∀ e : EdgeOf (X.Grp i), μ {p | Real.log (b i)/3 <
      Real.sqrt (b i) * ‖(X.per i).diff p.1 e‖} ≤ E i) ∧
    (∀ e : EdgeOf (X.Grp (i+1)), μ {p | Real.log (b (i+1))/3 <
      Real.sqrt (b (i+1)) * ‖(X.per (i+1)).diff p.2 e‖} ≤ E (i+1)) ∧
    (∀ x : X.Grp i, μ {p | Real.log (b i)/3 < Real.sqrt (b i) *
      ‖(p.1 x : Amb n) - p.2 ((X.per i).blockOf (g i) (X.per (i+1)) x)‖} ≤ E i) := by
  let k : Fin (i+1+1) := ⟨i, by omega⟩
  let l : Fin (i+1+1) := ⟨i+1, by omega⟩
  let P (a c : Fin (i+1+1) → ℕ) [∀ j, NeZero (a j)] [∀ j, NeZero (c j)]
      (ν : Measure (∀ j : Fin (i+1+1), Config (Site (a j) (c j)) n)) : Prop :=
    let T := Periods.square (a k) (c k)
    let U := Periods.square (a l) (c l)
    let μ := ν.map (fun q => (q k,q l))
    (∀ e : EdgeOf (Site (a k) (c k)), μ {p | Real.log (b i)/3 <
      Real.sqrt (b i) * ‖T.diff p.1 e‖} ≤ E i) ∧
    (∀ e : EdgeOf (Site (a l) (c l)), μ {p | Real.log (b (i+1))/3 <
      Real.sqrt (b (i+1)) * ‖U.diff p.2 e‖} ≤ E (i+1)) ∧
    (∀ x : Site (a k) (c k), μ {p | Real.log (b i)/3 < Real.sqrt (b i) *
      ‖(p.1 x : Amb n) - (p.2 (T.blockOf (g i) U x) : Amb n)‖} ≤ E i)
  exact CostAngleTensor.history_prefix_congr t w t' w' hs g b β P h

/-- Compatible ordinary-grid rectangles with the same microscopic sides have
equal sides throughout their common prefix. -/
theorem rect_prefix_sides (φ : ℝ → ℝ) (L j J : ℕ) (hL : 0 < L) (hj : j ≤ J)
    (t w T W : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)]
    [∀ k, NeZero (T k)] [∀ k, NeZero (W k)]
    (h : (rectChain t w).IsCompatible (fun _ => ordinaryGrid φ L) j)
    (h' : (rectChain T W).IsCompatible (fun _ => ordinaryGrid φ L) J)
    (ht : t 0 = T 0) (hw : w 0 = W 0) :
    ∀ k ≤ j, t k = T k ∧ w k = W k := by
  have hside := rectChain_sides φ L t w j h
  have hside' := rectChain_sides φ L T W J h'
  intro k hk
  induction k with
  | zero => exact ⟨ht,hw⟩
  | succ k ih =>
    obtain ⟨he₁,he₂⟩ := ih (by omega)
    obtain ⟨h₁,h₂⟩ := hside k (by omega)
    obtain ⟨h₃,h₄⟩ := hside' k (by omega)
    rw [h₁,h₃] at he₁
    rw [h₂,h₄] at he₂
    exact ⟨Nat.eq_of_mul_eq_mul_left hL he₁, Nat.eq_of_mul_eq_mul_left hL he₂⟩

/-- Uniform bond and parent tails at the two levels of the transfer. -/
theorem true_joint_chord_tails (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ)
    (Ag : ℕ → ℝ) (F : FormClass) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ),
      LocRegularRules K φ L Ag A σpoly →
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ →
      (∃ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
        (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cf) →
    ∃ c C P₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ),
      SpinActionInput K s F κ σpoly A β b Y →
      LocChordScales s L P Dlog H M₀ β b B →
      ∀ (i : ℕ) (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
        (rectChain t w).IsAdmitted K.grid s A (i+1) →
        LocMargin L s.N (i+1) (t 0) (w 0) (B (i+1)) Pper →
        B₀ ≤ B (i+1) →
      let X := rectChain t w
      let μ := X.spinJoint (n := n) K.grid b β i
      let E := fun k => ENNReal.ofReal (C * Real.exp (-c * Real.log (b k)^(3/2:ℝ)))
      (∀ e : EdgeOf (X.Grp i), μ {p | Real.log (b i)/3 <
        Real.sqrt (b i) * ‖(X.per i).diff p.1 e‖} ≤ E i) ∧
      (∀ e : EdgeOf (X.Grp (i+1)), μ {p | Real.log (b (i+1))/3 <
        Real.sqrt (b (i+1)) * ‖(X.per (i+1)).diff p.2 e‖} ≤ E (i+1)) ∧
      (∀ x : X.Grp i, μ {p | Real.log (b i)/3 < Real.sqrt (b i) *
        ‖(p.1 x : Amb n) - p.2 ((X.per i).blockOf (K.grid i) (X.per (i+1)) x)‖} ≤ E i) ∧
      ∀ k ≤ i+1, b k ≤ (t k : ℝ) ∧ b k ≤ (w k : ℝ) := by
  obtain ⟨N,hN,htail⟩ := LiftErrorApproxProof.history_chord_tails n hn φ Ag F
  refine ⟨N,hN,?_⟩
  intro L _ hL hdy K A σpoly hr P Dlog H M₀ hP hH hM hf
  obtain ⟨c,C,P₀,hc,hC,hP₀,htail⟩ := htail L hL hdy K A σpoly hr P Dlog H M₀ hP hH hM hf
  refine ⟨c,C,max P₀ 5,hc,hC,lt_max_of_lt_left hP₀,?_⟩
  intro Pper hPper
  obtain ⟨B₁,hB₁,htail⟩ := htail Pper ((le_max_left _ _).trans hPper)
  have hL₃ : 3 ≤ L := hN.trans hL
  have h4 : 4 ∣ L := by
    obtain ⟨v, rfl⟩ := hdy
    have hv : 2 ≤ v := by by_contra! h; interval_cases v <;> omega
    exact pow_dvd_pow 2 hv
  obtain ⟨B₂,hB₂,hext⟩ := SpinActionInput.extend LocPrefixExtension.proof hn L hL₃ h4
    A P Dlog M₀ H hM.le hH 1 1 (by norm_num) (by norm_num) Pper
    (by linarith [(le_max_right P₀ 5).trans hPper])
  refine ⟨max B₁ B₂,hB₁.trans_le (le_max_left _ _),?_⟩
  intro s β b B Y κ hin hsc i t w _ _ had hmar hB X μ E
  obtain ⟨J,t',w',it,iw,hJN,hst,hsw,hlag,had',_,hsize,_⟩ :=
    hext K F κ σpoly β b B Y s hr.2.1 hin hsc (i+1) (t 0) (w 0)
      ((le_max_right _ _).trans hB) hmar
  let T := towerSide L t' J
  let W := towerSide L w' J
  have hJ : i+2 ≤ J := by omega
  have hT₀ : t 0 = T 0 := by simpa [T,towerSide] using hst
  have hW₀ : w 0 = W 0 := by simpa [W,towerSide] using hsw
  obtain ⟨j,hj⟩ := hmar
  have hT : 3 ≤ T 0 := by
    rw [← hT₀]
    exact (hL₃.trans (Nat.le_self_pow (by have := hj.1; omega) L)).trans
      (Nat.le_of_dvd (NeZero.pos _) hj.2.2.1)
  have hW : 3 ≤ W 0 := by
    rw [← hW₀]
    exact (hL₃.trans (Nat.le_self_pow (by have := hj.1; omega) L)).trans
      (Nat.le_of_dvd (NeZero.pos _) hj.2.2.2.1)
  have hhist : LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b B Y T W
      (i+2) (i+1) := by
    refine ⟨hsc,had'.mono hJ,hT,hW,by omega,⟨j,by have := hj.1; omega,?_⟩,hin.1⟩
    simpa only [← hT₀,← hW₀] using hj
  have hsteps (k : ℕ) (hk : k < i+2) : (K.grid k).IsRegular Ag ∧ 0 < b k := by
    refine ⟨by rw [hr.2.1]; exact hr.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (by simpa only [congrArg StepScales.L hsc.1] using
        Tools.stiffGamma_nonneg hn (show 1 ≤ L by omega))
      (by simpa only [congrArg StepScales.H hsc.1] using hH)
      (hsc.2.2.2 k (by omega : k ≤ s.N)).1)
  have hh := htail s β b B Y (i+2) (i+1) T W hhist ((le_max_left _ _).trans hB)
  have ht := joint_tails_of_history (n := n) (J := i+2) (i := i)
    (rectChain T W) K.grid b β Ag hn (by omega)
    (had'.mono hJ).compatible hsteps E (fun k hk e => (hh k hk).2.2 e)
  have hsides := rect_prefix_sides φ L (i+1) J (by omega) (by omega) t w T W
    (by rw [← hr.2.1]; exact had.compatible)
    (by rw [← hr.2.1]; exact had'.compatible) hT₀ hW₀
  obtain ⟨h₁,h₂,h₃⟩ := joint_tail_prefix_congr T W t w
    (fun k hk => ⟨(hsides k hk).1.symm,(hsides k hk).2.symm⟩) K.grid b β E ht
  refine ⟨h₁,h₂,h₃,?_⟩
  intro k hk
  rw [(hsides k hk).1,(hsides k hk).2]
  simpa only [Real.rpow_one] using hsize k (by omega)

end SigmaModel.SpinDivergence
