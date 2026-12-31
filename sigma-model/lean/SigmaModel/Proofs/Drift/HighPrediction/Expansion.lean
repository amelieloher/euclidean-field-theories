module

public import SigmaModel.Statements.Drift.Ward
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Prediction product expansion for `DriftHighPrediction`

L2364 and L2373. Keep the first fine site as anchor and expand each other
prediction into its value at the anchor and the corresponding difference.
-/

public section

namespace SigmaModel.DriftHighPrediction

noncomputable section

@[expose] def expandedWeight {X Y : Type} (p : X → Y → ℝ) {k : ℕ}
    (I : Fin (k + 1) → Y) (S : Finset (Fin k)) (J : Fin (k + 1) → X) : ℝ :=
  p (J 0) (I 0) * ∏ i, if i ∈ S then p (J i.succ) (I i.succ) - p (J 0) (I i.succ)
    else p (J 0) (I i.succ)

theorem prediction_product_expansion {X Y : Type} (p : X → Y → ℝ) {k : ℕ}
    (I : Fin (k + 1) → Y) (J : Fin (k + 1) → X) :
    (∏ i, p (J i) (I i)) = ∑ S : Finset (Fin k), expandedWeight p I S J := by
  classical
  rw [Fin.prod_univ_succ]
  have he (i : Fin k) : p (J i.succ) (I i.succ) =
      (p (J i.succ) (I i.succ) - p (J 0) (I i.succ)) + p (J 0) (I i.succ) := by ring
  rw [show (∏ i : Fin k, p (J i.succ) (I i.succ)) =
      ∏ i : Fin k, ((p (J i.succ) (I i.succ) - p (J 0) (I i.succ)) + p (J 0) (I i.succ))
      from Finset.prod_congr rfl (fun i _ => he i)]
  rw [Finset.prod_add, Finset.mul_sum]
  rw [← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold expandedWeight
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
  rw [show (Finset.univ.filter fun i => i ∈ S) = S by ext i; simp,
    show (Finset.univ.filter fun i => i ∉ S) = Finset.univ \ S by ext i; simp]
  rw [Finset.prod_congr rfl (fun i hi => ite_eq_left hi),
    Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2)]

def bringSlotFirst {k : ℕ} (j : Fin k) : Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv' 0).trans (finSuccEquiv' j.succ).symm

theorem bringSlotFirst_anchor {k : ℕ} [NeZero k] (j : Fin k) :
    bringSlotFirst j ((0 : Fin k).succ) = 0 := by
  change (finSuccEquiv' j.succ).symm (finSuccEquiv' 0 ((0 : Fin k).succ)) = 0
  have h₁ : finSuccEquiv' 0 ((0 : Fin k).succ) = some 0 := finSuccEquiv'_succAbove 0 0
  have h₂ : finSuccEquiv' j.succ 0 = some 0 :=
    (congrArg (finSuccEquiv' j.succ) (Fin.succ_succAbove_zero j).symm).trans
      (finSuccEquiv'_succAbove j.succ 0)
  rw [h₁, ← h₂, Equiv.symm_apply_apply]

theorem bringSlotFirst_zero {k : ℕ} (j : Fin k) : bringSlotFirst j 0 = j.succ := by
  simp [bringSlotFirst]

def reinsertSlot {X : Type} {k : ℕ} (j : Fin k) (x : X) (J : Fin k → X) :
    Fin (k + 1) → X :=
  Fin.cons x J ∘ (bringSlotFirst j).symm

theorem reinsertSlot_anchor {X : Type} {k : ℕ} [NeZero k]
    (j : Fin k) (x : X) (J : Fin k → X) : reinsertSlot j x J 0 = J 0 := by
  unfold reinsertSlot
  rw [Function.comp_apply, ← bringSlotFirst_anchor j, Equiv.symm_apply_apply]
  rfl

theorem reinsertSlot_mem_range {X : Type} {k : ℕ}
    (j : Fin k) (J : Fin k → X) (a : Fin (k + 1)) :
    ∃ i, reinsertSlot j (J j) J a = J i := by
  unfold reinsertSlot
  rw [Function.comp_apply]
  exact Fin.cases ⟨j, rfl⟩ (fun i => ⟨i, rfl⟩) ((bringSlotFirst j).symm a)

private theorem reinsertSlot_independent {X : Type} {k : ℕ}
    (j : Fin k) (x y : X) (J : Fin k → X) (a : Fin (k + 1)) (ha : a ≠ j.succ) :
    reinsertSlot j x J a = reinsertSlot j y J a := by
  unfold reinsertSlot
  rw [Function.comp_apply, Function.comp_apply]
  generalize he : (bringSlotFirst j).symm a = i
  refine Fin.cases ?_ (fun _ _ => rfl) i he
  intro hz
  have h := congrArg (bringSlotFirst j) hz
  rw [Equiv.apply_symm_apply, bringSlotFirst_zero] at h
  exact (ha h).elim

private theorem expandedWeight_independent {X Y : Type} (p : X → Y → ℝ) {k : ℕ}
    (I : Fin (k + 1) → Y) (S : Finset (Fin k)) (j : Fin k) (hj : j ∉ S)
    (x y : X) (J : Fin k → X) :
    expandedWeight p I S (reinsertSlot j x J) = expandedWeight p I S (reinsertSlot j y J) := by
  unfold expandedWeight
  rw [reinsertSlot_independent j x y J 0 (Fin.succ_ne_zero j).symm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  split
  · rename_i hi
    rw [reinsertSlot_independent j x y J i.succ (fun he => hj ((Fin.succ_injective _ he) ▸ hi))]
  · rfl

theorem ward_sum_slot {d k : ℕ} {X Y : Type} [DecidableEq X] (p : X → Y → ℝ)
    (I : Fin (k + 1) → Y) (S : Finset (Fin k)) (j : Fin k) (hj : j ∉ S)
    (T : DriftTensors d X) (hW : HasDriftWardAt T k)
    (hS : ∀ J w (σ : Equiv.Perm (Fin (k + 1))),
      T.entry (k + 1) (J ∘ σ) (w ∘ σ) = T.entry (k + 1) J w)
    (w : Fin (k + 1) → Amb d)
    (hs : Summable (fun J => expandedWeight p I S J * T.entry (k + 1) J w)) :
    (∑' J, expandedWeight p I S J * T.entry (k + 1) J w) =
      ∑' J : Fin k → X, expandedWeight p I S (reinsertSlot j (J j) J) *
        (-driftWardRemainder T J (Fin.tail (w ∘ bringSlotFirst j)) (w (j.succ))) := by
  let σ := bringSlotFirst j
  let e : (Fin k → X) × X ≃ (Fin (k + 1) → X) :=
    (Equiv.prodComm _ _).trans
      ((Fin.consEquiv (fun _ => X)).trans (Equiv.piCongrLeft (fun _ => X) σ))
  let f (J : Fin (k + 1) → X) := expandedWeight p I S J * T.entry (k + 1) J w
  have he (b : (Fin k → X) × X) : e b = reinsertSlot j b.2 b.1 := by
    funext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.piCongrLeft_apply_apply,
      Fin.consEquiv_apply, reinsertSlot, Function.comp_apply, σ, Equiv.symm_apply_apply]
    rfl
  change (∑' J, f J) = _
  rw [← e.tsum_eq f]
  have hs' := e.summable_iff.mpr hs
  change Summable (fun b => f (e b)) at hs'
  rw [hs'.tsum_prod]
  refine tsum_congr fun J => ?_
  have hterm (x : X) : f (e (J, x)) =
      expandedWeight p I S (reinsertSlot j (J j) J) *
        T.entry (k + 1) (Fin.cons x J) (w ∘ σ) := by
    have harg : e (J, x) ∘ σ = Fin.cons x J := by
      rw [he]
      funext i
      simp [reinsertSlot, σ]
    have hval := hS (e (J, x)) w σ
    rw [harg] at hval
    unfold f
    rw [← hval, he, expandedWeight_independent p I S j hj x (J j) J]
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hw₀ : (w ∘ σ) 0 = w j.succ := congrArg w (bringSlotFirst_zero j)
  have hw : w ∘ σ = Fin.cons (w j.succ) (Fin.tail (w ∘ σ)) :=
    (Fin.cons_self_tail _).symm.trans (congrArg (fun v => Fin.cons v (Fin.tail (w ∘ σ))) hw₀)
  calc
    _ = ∑' x, T.entry (k + 1) (Fin.cons x J)
        (Fin.cons (w j.succ) (Fin.tail (w ∘ σ))) :=
      tsum_congr fun x => congrArg (T.entry (k + 1) (Fin.cons x J)) hw
    _ = _ := (hW J (Fin.tail (w ∘ σ)) (w j.succ)).tsum_eq

end

end SigmaModel.DriftHighPrediction
