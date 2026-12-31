module

public import SigmaModel.Proofs.Point.TailLine.Transfer
public import SigmaModel.Proofs.Spin.Means.Geometry
public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Statements.Spin.Means

/-! Descendant-line moments for PointTailLine, L7836–L7847. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.PointTailLine

private theorem descendants_line {d : ℕ} (hd : 0 < d) :
    spinDescendants d 0 (some (1, ⟨0, hd⟩)) =
      (Finset.range d).image (fun u : ℕ => (![ (u : ℤ), 0] : Lattice)) := by
  classical
  ext x
  simp only [spinDescendants, spinCellOffsets, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Pi.zero_apply, mul_zero, zero_add, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(k 0).val, (k 0).isLt, ?_⟩
    funext i
    fin_cases i
    · rfl
    · simp [hk]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨![⟨u, hu⟩, ⟨0, hd⟩], rfl, ?_⟩
    funext i
    fin_cases i <;> rfl

private theorem descendant_mean {n l d : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    (hd : 0 < d) (Z : ℝ) (q : Config (Site (t 0) (t 0)) n) :
    spinMeanHarmonic l 0 d Z (rectChain t t) 0 (some (1, ⟨0, hd⟩)) q =
      Z⁻¹ • lineMean l d q := by
  classical
  unfold spinMeanHarmonic spinCellMean lineMean
  dsimp only
  rw [SpinMeanProof.descendants_card, descendants_line hd]
  simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
  have hi : Function.Injective (fun u : ℕ => (![ (u : ℤ), 0] : Lattice)) := by
    intro a b h
    have he := congrFun h 0
    change (a : ℤ) = (b : ℤ) at he
    exact_mod_cast he
  rw [Finset.sum_image hi.injOn]
  congr 2
  apply Finset.sum_congr rfl
  intro u _
  change harmonic l (q ((Periods.square (t 0) (t 0)).proj
    (![ (u : ℤ), 0] : Lattice)) : Amb n) = _
  simp [Periods.square]

/-- The moment bound on the microscopic row in an admitted ordinary tower. -/
theorem tower_line {n l L j r : ℕ} [NeZero L] [NeZero r]
    {g : ℕ → StepGrid} {Ag : ℕ → ℝ} {b B : ℕ → ℝ} {β Cm : ℝ}
    (hn : 3 ≤ n) (hCm : 0 ≤ Cm) (hb : 1 ≤ b j)
    (hZ : 0 < spinAmplitude n l (B 0) (B j))
    (hc : (rectChain (towerSide L r j) (towerSide L r j)).IsCompatible g j)
    (hr : ∀ i < j, (g i).IsRegular Ag ∧ 0 < b i)
    (hs : let X := rectChain (towerSide L r j) (towerSide L r j)
      let μ := X.locHistoryLaw (n := n) g b β j
      ∀ (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ j))),
        SpinLpLe μ 16 (fun q => ‖spinMeanHarmonic l 0 (L ^ j)
          (spinAmplitude n l (B 0) (B j)) X Y line (q 0)‖ - 1)
          (Cm * spinNoise (b j) ^ 2)) :
    let t := towerSide L r j
    eLpNorm (fun q => ‖lineMean (n := n) (t := t 0) (w := t 0) l (L ^ j) q‖) 16
      (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal ((1 + Cm) * spinAmplitude n l (B 0) (B j)) := by
  dsimp only
  let t := towerSide L r j
  let X := rectChain t t
  let μ := X.locHistoryLaw (n := n) g b β j
  let Z := spinAmplitude n l (B 0) (B j)
  let f (q : Config (X.Grp 0) n) := ‖lineMean l (L ^ j) q‖
  let hpos : 0 < L ^ j := pow_pos (NeZero.pos L) _
  have h := hs 0 (some (1, ⟨0, hpos⟩))
  let _ : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g Ag b β j X hc hr).1
  have hconst : SpinLpLe μ 16 (fun _ => (1 : ℝ)) 1 :=
    SpinLpLe.uniform stronglyMeasurable_const (fun _ => by norm_num)
  have hsum := h.add (by norm_num) hconst (by positivity) (by norm_num)
  have hnoise : spinNoise (b j) ^ 2 ≤ 1 := by
    rw [SpinPredictionBounds.noise_sq (by linarith)]
    exact inv_le_one_of_one_le₀ hb
  have hnorm : SpinLpLe μ 16 (fun q => ‖spinMeanHarmonic l 0 (L ^ j)
      Z X 0 (some (1, ⟨0, hpos⟩)) (q 0)‖) (1 + Cm) := by
    have he : (fun q : X.LocHistory j n => ‖spinMeanHarmonic l 0 (L ^ j)
        Z X 0 (some (1, ⟨0, hpos⟩)) (q 0)‖ - 1) + (fun _ => (1 : ℝ)) =
        fun q => ‖spinMeanHarmonic l 0 (L ^ j) Z X 0 (some (1, ⟨0, hpos⟩)) (q 0)‖ := by
      funext q
      simp
    change SpinLpLe μ 16 _ _ at hsum
    rw [he] at hsum
    exact hsum.mono (by nlinarith [mul_le_mul_of_nonneg_left hnoise hCm])
  have hsm := hnorm.smul Z
  have he : (Z • (fun q : X.LocHistory j n => ‖spinMeanHarmonic l 0 (L ^ j)
      Z X 0 (some (1, ⟨0, hpos⟩)) (q 0)‖)) = fun q => f (q 0) := by
    funext q
    change Z * ‖spinMeanHarmonic l 0 (L ^ j) Z (rectChain t t) 0
      (some (1, ⟨0, hpos⟩)) (q ⟨0, Nat.zero_lt_succ j⟩)‖ = _
    rw [descendant_mean hpos, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ.le)]
    change Z * (Z⁻¹ * f (q 0)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  rw [he, abs_of_pos hZ, mul_comm Z] at hsm
  have hm := Tools.history_level_eLpNorm (β := β) (b := b) (n := n) hn hc hr
    (0 : Fin (j + 1)) 16 f ((continuous_lineMean (by omega : 2 ≤ n) l (L ^ j)).norm
      |>.measurable.aestronglyMeasurable)
  change eLpNorm (fun q : X.LocHistory j n => f (q 0)) 16 μ =
    eLpNorm f 16 ((rectChain t t).locMarginal g b β 0) at hm
  rw [LocReflectionProof.rectangular_marginal_zero t t g b β (by omega)] at hm
  have hh := hsm.2
  rw [ENNReal.coe_ofNat, hm] at hh
  exact hh

end SigmaModel.PointTailLine
