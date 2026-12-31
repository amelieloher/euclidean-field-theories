module

public import SigmaModel.Proofs.Cost.AngleTensor.History
public import SigmaModel.Proofs.Cost.AngleTensor.Projection
public import SigmaModel.Proofs.Lift.BandFine.Geometry

/-!
# Transferring the angle estimate between compatible prefixes

Restriction of the observation history and reindexing the rectangular chains
in the statement at L4995–L5000.
-/

public section

open MeasureTheory Classical
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace SigmaModel.CostAngleTensor

noncomputable section

/-- The admitted tower over the terminal rectangle has the original sides
at every level of the prefix. -/
theorem tower_prefix {n : ℕ} {s : StepScales n} {A : ℝ} {L J j : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (hX : (rectChain t w).IsAdmitted (fun _ => ordinaryGrid φ L) s A J)
    (hj : j ≤ J) :
    let t' := towerSide L (t j) j
    let w' := towerSide L (w j) j
    (∀ i ≤ j, t' i = t i ∧ w' i = w i) ∧
      (rectChain t' w').IsAdmitted (fun _ => ordinaryGrid φ L) s A j := by
  intro t' w'
  have hs := rectChain_sides φ L t w j (hX.mono hj).compatible
  have hs' i (hi : i ≤ j) : t' i = t i ∧ w' i = w i :=
    ⟨towerSide_of_chain L t j (fun k hk => (hs k hk).1) i hi,
      towerSide_of_chain L w j (fun k hk => (hs k hk).2) i hi⟩
  refine ⟨hs', ⟨hj.trans hX.le, rectChain_isCompatible φ L t' w' j
    (fun _ hi => towerSide_eq_mul L (t j) hi) (fun _ hi => towerSide_eq_mul L (w j) hi),
    fun i hi => ?_⟩⟩
  have key (v z v' z' : ℕ) [NeZero v] [NeZero z] [NeZero v'] [NeZero z']
      (hv : v = v') (hz : z = z') (a : ℝ) :
      (Periods.square v z).Long a → (Periods.square v' z').Long a := by
    subst v' z'; exact id
  exact key (t i) (w i) (t' i) (w' i) (hs' i hi).1.symm (hs' i hi).2.symm _
    (hX.long i (hi.trans hj))

/-- The angle test depends only on two levels of a finite history. -/
@[expose] def tensorTest {n l h J : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (hk : l + h ≤ J) (a : ℝ) (y : X.Grp (l + h))
    (q : X.LocHistory J n) : Matrix (Fin n) (Fin n) ℝ :=
  let S := Finset.univ.filter (fun x => X.liftAncestor g l h x = y)
  let e := q ⟨l + h, Nat.lt_succ_of_le hk⟩ y
  let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
    let v : Amb n := q ⟨l, by omega⟩ x
    Matrix.vecMulVec v v
  tangentMatrix e * M * tangentMatrix e - a • tangentMatrix e

theorem tensorTest_measurable {n l h J : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (hk : l + h ≤ J) (a : ℝ) (y : X.Grp (l + h)) :
    StronglyMeasurable (tensorTest (n := n) (l := l) (h := h) X g hk a y) := by
  apply Continuous.stronglyMeasurable
  unfold tensorTest tangentMatrix
  fun_prop

private def finiteTensorTest {n l h : ℕ} (t w : Fin (l + h + 1) → ℕ)
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] (g : ℕ → StepGrid) (a : ℝ)
    (y : Site (t (Fin.last (l + h))) (w (Fin.last (l + h))))
    (q : ∀ i : Fin (l + h + 1), Config (Site (t i) (w i)) n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let k : Fin (l + h + 1) := ⟨l, by omega⟩
  let j := Fin.last (l + h)
  let S := Finset.univ.filter (fun x =>
    (Periods.square (t j) (w j)).proj
      (ancestor g l ((Periods.square (t k) (w k)).lift x) h) = y)
  let e := q j y
  let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
    let v : Amb n := q k x
    Matrix.vecMulVec v v
  tangentMatrix e * M * tangentMatrix e - a • tangentMatrix e

private theorem finiteTensorTest_eq {n l h : ℕ} (t w : ℕ → ℕ)
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] (g : ℕ → StepGrid) (a : ℝ)
    (y : (rectChain t w).Grp (l + h)) :
    finiteTensorTest (n := n) (l := l) (h := h) (fun i => t i) (fun i => w i) g a y =
      tensorTest (n := n) (l := l) (h := h) (rectChain t w) g le_rfl a y := by
  funext q
  unfold finiteTensorTest tensorTest
  dsimp only [TorusChain.liftAncestor, Fin.last, rectChain]
  congr

/-- A tensor-test estimate is unaffected by changing the sides after its
endpoint, or by adding later observations to the same chain. -/
theorem tensorTest_transport {n l h J : ℕ} {g : ℕ → StepGrid} {β : ℝ} {b : ℕ → ℝ}
    {t w t' w' : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    [∀ i, NeZero (t' i)] [∀ i, NeZero (w' i)]
    (hk : l + h ≤ J) (hs : ∀ i ≤ l + h, t' i = t i ∧ w' i = w i)
    (hn : 3 ≤ n) (hX : (rectChain t w).IsCompatible g J)
    {Ag : ℕ → ℝ} (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (a : ℝ) (p : ℝ≥0∞) (R : ℝ≥0∞)
    (hbound : ∀ y : (rectChain t' w').Grp (l + h),
      eLpNorm (tensorTest (n := n) (l := l) (h := h) (rectChain t' w') g le_rfl a y) p
        ((rectChain t' w').locHistoryLaw g b β (l + h)) ≤ R) :
    ∀ y : (rectChain t w).Grp (l + h),
      eLpNorm (tensorTest (n := n) (l := l) (h := h) (rectChain t w) g hk a y) p
        ((rectChain t w).locHistoryLaw g b β J) ≤ R := by
  let P := fun (s u : Fin (l + h + 1) → ℕ) [∀ i, NeZero (s i)] [∀ i, NeZero (u i)]
    (μ : Measure (∀ i : Fin (l + h + 1), Config (Site (s i) (u i)) n)) =>
    ∀ y, eLpNorm (finiteTensorTest (n := n) (l := l) (h := h) s u g a y) p μ ≤ R
  have hbound' : P (fun i => t' i) (fun i => w' i)
      ((rectChain t' w').locHistoryLaw g b β (l + h)) := by
    intro y
    rw [finiteTensorTest_eq]
    exact hbound y
  have hp := history_prefix_congr t' w' t w hs g b β P hbound'
  intro y
  have hpre := hp y
  rw [finiteTensorTest_eq] at hpre
  have hnorm := prefix_eLpNorm (β := β) hn hX hr hk
    (tensorTest (n := n) (l := l) (h := h) (rectChain t w) g le_rfl a y)
    ((tensorTest_measurable (l := l) (h := h) _ _ le_rfl a y).aestronglyMeasurable) p
  refine (le_of_eq ?_).trans (hnorm.trans_le hpre)
  congr 1

end

end SigmaModel.CostAngleTensor


