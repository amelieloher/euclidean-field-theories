module

public import SigmaModel.Proofs.Mass.MeanChord.CommonAncestor
public import SigmaModel.Proofs.Mass.MeanChord.Admitted
public import SigmaModel.Statements.Spin.Setup

/-! Aligned mean chord on a tower, with the common ancestor in L6264–L6267. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MassMeanChord

/-- At a fixed period the scalar endpoint strengths suffice to combine the two
moment estimates, independently of the total number of inspected scales. -/
theorem tower_chord {n L j k J r : ℕ} [NeZero L] [NeZero r]
    {K : StepRules} {φ : ℝ → ℝ} {Agrid : ℕ → ℝ} {β Cmean Ccost : ℝ}
    {b B : ℕ → ℝ} {p : ℝ≥0} (hn : 3 ≤ n) (hL : 8 ≤ L) (hk : j + (k + 1) ≤ J)
    (hp : 1 ≤ p) (hg : K.grid = (fun _ => ordinaryGrid φ L))
    (hc : (rectChain (towerSide L r J) (towerSide L r J)).IsCompatible K.grid J)
    (hr : ∀ i < J, (K.grid i).IsRegular Agrid ∧ 0 < b i)
    (hB : 0 < B j) (hb : B j / 2 ≤ b j) (hB' : B j / 2 ≤ B (j + (k + 1)))
    (hZ : 0 < spinAmplitude n 1 (B 0) (B j)) (hCm : 0 ≤ Cmean) (hCc : 0 ≤ Ccost)
    (hmean : SpinMeanAxes (n := n) K L 1 0 j β b B p Cmean
      (rectChain (towerSide L (towerSide L r J j) j) (towerSide L (towerSide L r J j) j)))
    (hcost : let X := rectChain (towerSide L r J) (towerSide L r J)
      ∀ x : X.Grp j, eLpNorm (fun q : X.LocHistory J n =>
        (q ⟨j, Nat.lt_succ_of_le (by omega : j ≤ J)⟩ x : Amb n) -
        q ⟨j + (k + 1), Nat.lt_succ_of_le hk⟩ (X.liftAncestor K.grid j (k + 1) x))
        (p : ℝ≥0∞) (X.locHistoryLaw K.grid b β J) ≤
          ENNReal.ofReal (Ccost * Real.sqrt ((k + 1 : ℕ) / B (j + (k + 1)))))
    (x y x' y' : ℕ)
    (hx : x ≤ 4 * L ^ k) (hy : y ≤ 4 * L ^ k)
    (hx' : x' ≤ 4 * L ^ k) (hy' : y' ≤ 4 * L ^ k) :
    let R := towerSide L r J 0
    let ℓ := L ^ j
    eLpNorm (fun q => meanDir q (square (((x * ℓ : ℕ) : ZMod R), ((y * ℓ : ℕ) : ZMod R)) ℓ) -
      meanDir q (square (((x' * ℓ : ℕ) : ZMod R), ((y' * ℓ : ℕ) : ZMod R)) ℓ))
      (p : ℝ≥0∞) (torusLaw β R R n) ≤
        ENNReal.ofReal ((8 * Cmean + 4 * Ccost) * Real.sqrt ((1 + (k : ℝ)) / B j)) := by
  dsimp only
  let t := towerSide L r J
  let t' := towerSide L (t j) j
  let X := rectChain t t
  let Y : Lattice := ![(x : ℤ), (y : ℤ)]
  let Y' : Lattice := ![(x' : ℤ), (y' : ℤ)]
  have hs : ∀ i ≤ j, t' i = t i := tower_short (by omega)
  have hd : L ^ j ≤ t' 0 := by
    simp only [t', towerSide, Nat.sub_zero]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos (t j))
  have hobs (Z : Lattice) : SpinLpLe (X.locHistoryLaw (n := n) K.grid b β j) p
      (fun q => meanDir (q 0)
        (square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Z i)) (L ^ j)) -
        (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Z) : Amb n))
      (2 * (Cmean * spinNoise (b j))) :=
    observed_chord_congr hs Z (observed_chord (by omega : 0 < L) hd hZ hmean Z)
  have hlim : 4 * L ^ k < L ^ (k + 1) := by
    calc
      _ < L * L ^ k := Nat.mul_lt_mul_of_pos_right (by omega : 4 < L)
        (pow_pos (by omega : 0 < L) k)
      _ = _ := by rw [pow_succ, mul_comm]
  have hY : ∀ i, 0 ≤ Y i ∧ Y i < (L ^ (k + 1) : ℕ) := by
    intro i
    fin_cases i
    · change 0 ≤ (x : ℤ) ∧ (x : ℤ) < (L ^ (k + 1) : ℕ)
      exact ⟨by positivity, by exact_mod_cast hx.trans_lt hlim⟩
    · change 0 ≤ (y : ℤ) ∧ (y : ℤ) < (L ^ (k + 1) : ℕ)
      exact ⟨by positivity, by exact_mod_cast hy.trans_lt hlim⟩
  have hY' : ∀ i, 0 ≤ Y' i ∧ Y' i < (L ^ (k + 1) : ℕ) := by
    intro i
    fin_cases i
    · change 0 ≤ (x' : ℤ) ∧ (x' : ℤ) < (L ^ (k + 1) : ℕ)
      exact ⟨by positivity, by exact_mod_cast hx'.trans_lt hlim⟩
    · change 0 ≤ (y' : ℤ) ∧ (y' : ℤ) < (L ^ (k + 1) : ℕ)
      exact ⟨by positivity, by exact_mod_cast hy'.trans_lt hlim⟩
  have hC := combine_chords hn (by omega : 0 < L) hg hc hr hk hp
    (F := 2 * (Cmean * spinNoise (b j))) (by unfold spinNoise; positivity)
    (G := Ccost * Real.sqrt ((k + 1 : ℕ) / B (j + (k + 1)))) (by positivity)
    Y Y' hY hY' hobs hcost
  have hscale := chord_scales hB hb hB' k
  have hbound : 2 * (2 * (Cmean * spinNoise (b j)) +
      Ccost * Real.sqrt ((k + 1 : ℕ) / B (j + (k + 1)))) ≤
      (8 * Cmean + 4 * Ccost) * Real.sqrt ((1 + (k : ℝ)) / B j) := by
    nlinarith only [mul_le_mul_of_nonneg_left hscale.1 hCm,
      mul_le_mul_of_nonneg_left hscale.2 hCc]
  have he (a b : ℕ) : (X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) *
      (![ (a : ℤ), (b : ℤ)] : Lattice) i) =
        (((a * L ^ j : ℕ) : ZMod (t 0)), ((b * L ^ j : ℕ) : ZMod (t 0))) := by
    change (Periods.square (t 0) (t 0)).proj _ = _
    simp [Periods.square, mul_comm]
  change eLpNorm (fun q : Config (Site (t 0) (t 0)) n => meanDir q
    (square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Y i)) (L ^ j)) -
    meanDir q (square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Y' i)) (L ^ j)))
    (p : ℝ≥0∞) (torusLaw β (t 0) (t 0) n) ≤ _ at hC
  rw [he x y, he x' y'] at hC
  exact hC.trans (ENNReal.ofReal_le_ofReal hbound)

end SigmaModel.MassMeanChord
