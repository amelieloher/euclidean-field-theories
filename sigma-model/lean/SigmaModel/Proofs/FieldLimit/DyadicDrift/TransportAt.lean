module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Restriction
public import SigmaModel.Proofs.FieldLimit.ScoreTransport.Proof

/-! The stopped transport-error budget of L8051–L8055. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

theorem single_eq_classical {I : Type} (d : DecidableEq I) (i : I) (v : ℝ) :
    @Pi.single I (fun _ => ℝ) _ d i v =
      @Pi.single I (fun _ => ℝ) _ (Classical.decEq I) i v := by
  rw [Subsingleton.elim d (Classical.decEq I)]

open Classical in
theorem transport_at {n L k J : ℕ} [NeZero L] {T : ℕ → ℕ} [∀ i, NeZero (T i)]
    (hn : 3 ≤ n) (ht : 3 ≤ T 0) (hkJ : k ≤ J) {β p : ℝ}
    (hβ : 0 < β) (hp : 2 < p)
    (g : ℕ → StepGrid) (Ag : ℕ → ℝ) (b S : ℕ → ℝ)
    (hcomp : (rectChain T T).IsCompatible g J)
    (hreg : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j)
    (hS : ∀ i ≤ k, 0 < S i)
    (D : ℕ → LiftStepData n L)
    (hsmooth : ∀ i < k, LiftSmoothKernel ((D i).kernel (rectChain T T) i))
    (o : Lattice) (w : Lattice →₀ ℝ) {Cmain W Ce Jb : ℝ}
    (hCmain : 0 ≤ Cmain) (_hCe : 0 ≤ Ce)
    (hwB : ∑ z ∈ w.support, |w z| ≤ W*Jb)
    (hErr : ∀ (i : Fin k) (α : LiftLabel ((rectChain T T).Grp k) n),
      letI : DecidableEq ((rectChain T T).Grp k) := Classical.decEq _
      let e := (rectChain T T).liftHistoryError D g b β (Fin.castLE hkJ i)
        (fun q => (rectChain T T).pointLiftedArray D q (i.val+1) k (by omega) (Pi.single α 1))
      let ν := (rectChain T T).locHistoryLaw g b β J
      MemLp e (ENNReal.ofReal p) ν ∧
        eLpNorm e (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (Cmain*(S i)^(-4 : ℝ)))
    (herrsum : (∑ i : Fin k, (S i)^(-4 : ℝ)) ≤ Ce) :
    let X := rectChain T T
    ∀ i : Fin n,
      let A := X.fieldRotation (Fin.last k) o w (EuclideanSpace.single i 1)
      let E := X.pointLiftErrors g b β D k le_rfl A
      let ν := X.locHistoryLaw (n := n) g b β k
      MemLp E (ENNReal.ofReal p) ν ∧ eLpNorm E (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal ((2*(n : ℝ)^2*Cmain*W*Ce)*Jb) := by
  intro X i A E ν
  have hcol := stopped_columns (X := rectChain T T) hn g Ag b β hcomp hreg hkJ D p
    (fun i => Cmain * (S i) ^ (-4 : ℝ)) hsmooth hErr
  have hinv (j : Fin k) : (S j)^(-4 : ℝ) = (S j)⁻¹^4 := by
    rw [Real.rpow_neg (hS j j.isLt.le).le,
      show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, inv_pow]
  have hE := FieldScoreTransport.proof n L (T 0) k hn ht T rfl
    g b S β p Cmain hβ hp hCmain hS D hsmooth
    (fun j α => by simpa only [hinv j, single_eq_classical] using hcol j α)
    o w (EuclideanSpace.single i 1) (by simp)
  refine ⟨hE.1, hE.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hsum : (∑ j : Fin k, (S j)⁻¹^4) ≤ Ce := by
    simpa only [hinv] using herrsum
  have hnW : 0 ≤ W*Jb := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hwB
  calc
    _ ≤ 2*(n : ℝ)^2*Cmain*(W*Jb)*Ce := by gcongr
    _ = _ := by ring

end SigmaModel.FieldDyadicDrift

