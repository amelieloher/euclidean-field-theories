module

public import SigmaModel.Proofs.Pin.Inputs.Setup
public import SigmaModel.Proofs.Lift.ProductError.Columns

/-! Identification of each recentering score with the unit-column defect of
LiftProductError, L4696 and L4705. -/

public section

namespace SigmaModel.PinInputs

open scoped Matrix ENNReal
open MeasureTheory Classical

variable {n L J : ℕ} [NeZero L] {X : TorusChain}

private theorem cast_single (l j : ℕ) (h : l = j) (a : LiftLabel (X.Grp l) n) :
    cast (congrArg (fun v => LiftLabel (X.Grp v) n → ℝ) h) (Pi.single a 1) =
      pinBasis (cast (congrArg (fun v => LiftLabel (X.Grp v) n) h) a) := by
  subst j
  simp only [cast_eq, pinBasis]
  congr 1
  exact Subsingleton.elim _ _

theorem pinProduct_column (D : ℕ → LiftStepData n L) (i j : ℕ)
    (hij : i ≤ j) (q : X.LocHistory J n) (a : LiftLabel (X.Grp j) n) :
    X.pinProduct D i j q *ᵥ pinBasis a = LiftProductError.column D a i q := by
  classical
  by_cases he : i = j
  · subst j
    rw [LiftProductError.column_terminal]
    have hz : X.pinProduct D i i q =
        (1 : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ) := by
      simp [TorusChain.pinProduct]
      rfl
    rw [hz, Matrix.one_mulVec]
    exact (cast_single i i rfl a).symm
  · unfold LiftProductError.column
    simp only [TorusChain.pinProduct, dite_eq_right he, dite_eq_left hij]
    rw [cast_single _ _ (Nat.add_sub_of_le hij).symm]
    ext b
    simp only [pinBasis, Matrix.mulVec_single_one]
    rfl

theorem pinScore_column (R : PinRun n L) (i : Fin J) (j : ℕ)
    (hij : i.val < j) (a : LiftLabel (X.Grp j) n) :
    (fun q : X.LocHistory J n => X.pinScore R.lift R.grid R.strength R.beta i j q a) =
      X.liftHistoryError R.lift R.grid R.strength R.beta i
        (LiftProductError.column R.lift a (i.val+1)) := by
  funext q
  unfold TorusChain.pinScore
  congr 1
  funext z
  exact pinProduct_column R.lift (i.val+1) j (by omega) z a

open LiftCopyProof

private theorem historyProduct_congr (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    (V : ∀ j, Matrix (LiftLabel (X.Grp j) n) (LiftLabel (X.Grp (j+1)) n) ℝ)
    (i m : ℕ) (he : ∀ j ∈ Finset.Ico i (i+m), X.liftHistoryStep D q j = V j) :
    X.liftHistoryProduct D i m q = X.liftProduct V i m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := ih (fun j hj => he j (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩))
    have h2 := he (i+m) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    simp only [TorusChain.liftHistoryProduct, TorusChain.liftProduct] at h1 ⊢
    rw [h1,h2]

theorem product_majorant {R : PinRun n L} {k : Fin (J+1)} {φ : ℝ → ℝ} {ρ H₀ : ℝ}
    (H : KernelData R X k φ ρ H₀) (hL : 0 < L)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH₀ : 0 ≤ H₀)
    (i j : ℕ) (hij : i < j) (hj : j ≤ k.val) :
    let C := (Fintype.card (Bg.RotPlane n) + 1 : ℝ)*(1+2*H₀/(1-ρ))
    ∃ W : LiftLabel (X.Grp i) n → LiftLabel (X.Grp j) n → ℝ,
      (∀ a b, 0 ≤ W a b) ∧ (∀ a, ∑ b, W a b ≤ C) ∧
      ∀ q : X.LocHistory J n, ∀ a b, |X.pinProduct R.lift i j q a b| ≤ W a b := by
  classical
  have he : ∃ m, j = i+(m+1) := ⟨j-i-1, by omega⟩
  obtain ⟨m,rfl⟩ := he
  have hcomp : X.IsCompatible (fun _ => ordinaryGrid φ L) (i+(m+1)) := by
    rw [← H.grid_eq]
    exact fun l hl => H.compatible l (by have := k.isLt; omega)
  let e : Sph n := ⟨EuclideanSpace.single ⟨0, by have := H.dimension; omega⟩ 1,
    by simp⟩
  let qAt (l : ℕ) (q : X.LocHistory J n) : Config (X.Grp l) n :=
    if h : l ≤ J then q ⟨l,by omega⟩ else fun _ => e
  obtain ⟨W,_,hW,_,hentry⟩ := entry_bounds hL hρ hρ' hH₀ hcomp
    (fun l => (R.lift l).kernel X l) (fun l hl => H.major l (by
      have := (Finset.mem_Ico.mp hl).2
      omega)) qAt
  refine ⟨W,hW.nonneg,hW.row,?_⟩
  intro q a b
  let V := fun l => (R.lift l).kernel X l (qAt l q) (qAt (l+1) q)
  have hprod : X.liftHistoryProduct R.lift i (m+1) q = X.liftProduct V i (m+1) :=
    historyProduct_congr R.lift q V i (m+1) (fun l hl => by
      have hlJ : l < J := by
        have := (Finset.mem_Ico.mp hl).2
        have := k.isLt
        omega
      simp only [TorusChain.liftHistoryStep, dite_eq_left hlJ, V, qAt,
        dite_eq_left hlJ.le, dite_eq_left (by omega : l+1≤J)]
      rfl)
  have hp : X.pinProduct R.lift i (i+(m+1)) q = X.liftHistoryProduct R.lift i (m+1) q := by
    have hne : i ≠ i+(m+1) := by omega
    have hle : i ≤ i+(m+1) := by omega
    simp only [TorusChain.pinProduct, dite_eq_right hne, dite_eq_left hle]
    have hc (d t : ℕ) (h : d = t) :
        (X.liftHistoryProduct R.lift i d q).submatrix id
          (cast (congrArg (fun l => LiftLabel (X.Grp (i+l)) n) h.symm)) =
          X.liftHistoryProduct R.lift i t q := by
      subst t
      rfl
    exact hc _ _ (by omega)
  rw [hp,hprod]
  exact (hentry q a b).1

end SigmaModel.PinInputs
