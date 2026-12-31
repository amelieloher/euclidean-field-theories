module

public import SigmaModel.Proofs.Spin.ErrorFields.JointMoments
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# Uniform parent moments for the prediction errors (L3572, L3582).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory SpinPredictionBounds
open scoped ENNReal NNReal

theorem parent_chords (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (Ag : ℕ → ℝ) (F : FormClass) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ),
    LocRegularRules K φ L Ag A σpoly →
    ∀ (P Dlog M₀ H : ℝ), 1000 ≤ P → 0 < M₀ → 2 ≤ H →
    ∀ q : ℕ, Even q → 2 ≤ q →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧
    ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (N : ℕ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ),
      let s := (⟨L,H,P,Dlog,N⟩ : StepScales n)
      SpinActionInput K s F κ σpoly A β b Y → LocChordScales s L P Dlog H M₀ β b B →
      (∀ k, IsForm F (κ k)) → IsFreeTower K.grid κ Cfree →
      ∀ (i : ℕ) (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
        let X := rectChain t w
        X.IsAdmitted K.grid s A (i+1) → LocMargin L N i (t 0) (w 0) (B i) Pper →
        Bmin ≤ B i → ∀ o : Lattice,
        SpinLpLe (X.spinJoint (n := n) K.grid b β i) (q : ℝ≥0)
          (fun v => (v.1 ((X.per i).proj o) : Amb n) -
            v.2 ((X.per (i+1)).proj ((K.grid i).index o))) (C / Real.sqrt (B i)) := by
  obtain ⟨L₀,hL₀,hch⟩ := CostFixedPrediction.chord_bounds n hn φ Ag F
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL hdy K A σpoly hr P Dlog M₀ H hP hM hH q hq hq₂
  by_cases ht : ∃ κ C, κ 0 = laplaceForm ∧ (∀ i, IsForm F (κ i)) ∧ IsFreeTower K.grid κ C
  · obtain ⟨κ₀,C₀,hbase,hform,htower⟩ := ht
    obtain ⟨C,Pmin,hC,hPmin,hch⟩ := hch L hL hdy K A σpoly κ₀ C₀ hr hform hbase
      htower P Dlog M₀ H hP hM hH q hq hq₂
    refine ⟨C,Pmin,hC,hPmin,?_⟩
    intro Pper hPper
    obtain ⟨Bmin,hBmin,hch⟩ := hch Pper hPper
    refine ⟨Bmin,hBmin,?_⟩
    intro β N b B Y κ Cfree s hinput hsc hf ht i t w _ _ X had hmargin hBi o
    obtain ⟨rfl,rfl⟩ := free_tower_unique (A := Ag) (fun i => by rw [hr.2.1]; exact hr.1)
      hform htower ht (hbase.trans hinput.2.1.symm)
    obtain ⟨j,hj⟩ := hmargin
    have hij := hj.1
    have hpow : L ≤ L^j := le_self_pow (by omega : 1 ≤ L) (by omega : j ≠ 0)
    have hL₃ : 3 ≤ L := hL₀.trans hL
    have ht₃ : 3 ≤ t 0 := by
      have h := Nat.le_of_dvd (NeZero.pos (t 0)) hj.2.2.1
      exact hL₃.trans (hpow.trans h)
    have hw₃ : 3 ≤ w 0 := by
      have h := Nat.le_of_dvd (NeZero.pos (w 0)) hj.2.2.2.1
      exact hL₃.trans (hpow.trans h)
    have hh : LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b B Y t w (i+1) i :=
      ⟨hsc,had,ht₃,hw₃,by omega,⟨j,by omega,hj⟩,hinput.1⟩
    have hreg (k : ℕ) (hk : k < i+1) : (K.grid k).IsRegular Ag ∧ 0 < b k := by
      refine ⟨by rw [hr.2.1]; exact hr.1,?_⟩
      exact zero_lt_one.trans_le (Tools.one_le_strength
        (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH
        (hsc.2.2.2 k (by have := had.le; omega)).1)
    apply parent_joint_moment hn had.compatible hreg ⟨i,by omega⟩ q _ _ o
    intro x
    simpa only [ENNReal.coe_natCast,ENNReal.ofReal_natCast] using
      hch s β b B Y (i+1) i t w hh hBi i le_rfl ⟨i,by omega⟩ le_rfl (.inr x)
  · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro β N b B Y κ Cfree s hinput hsc hf htower
    exact (ht ⟨κ,Cfree,hinput.2.1,hf,htower⟩).elim

end SigmaModel.SpinErrorFieldsBounds

