module

public import SigmaModel.Proofs.Mass.MeanChord.Observed
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Cost.AngleChord.Extension
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Statements.Cost.Angles

/-! The two level-j cells can be put in a common ancestor at level j+k+1.
This gives the estimate of L6264–L6267 using only the vertical chords. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MassMeanChord

/-- A nonnegative label in the ordinary cell of the origin has ancestor zero. -/
theorem ancestor_zero {X : TorusChain} {φ : ℝ → ℝ} {L j m J : ℕ}
    (hL : 0 < L) (hc : X.IsCompatible (fun _ => ordinaryGrid φ L) J)
    (hm : j + m ≤ J) (Y : Lattice) (hy : ∀ i, 0 ≤ Y i ∧ Y i < (L ^ m : ℕ)) :
    X.liftAncestor (fun _ => ordinaryGrid φ L) j m ((X.per j).proj Y) =
      (X.per (j + m)).proj 0 := by
  rw [LiftBandFine.ancestor_project hL hc j m hm,
    LiftBandFine.ancestor_pow φ hL]
  congr 1
  exact (ObsFold.mem_block (ordinaryGrid_isLawful φ (pow_pos hL m)) Y).mp
    ((ObsGrid.ordinary_mem_block φ (pow_pos hL m) Y).mpr hy)

/-- With both descendants in the same ancestor, two vertical estimates and the
two short-history estimates bound the microscopic chord. -/
theorem combine_chords {n L j m J : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    {φ : ℝ → ℝ} {g : ℕ → StepGrid} {b A : ℕ → ℝ} {β F G : ℝ} {p : ℝ≥0}
    (hn : 3 ≤ n) (hL : 0 < L) (hg : g = (fun _ => ordinaryGrid φ L))
    (hc : (rectChain t t).IsCompatible g J)
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (hm : j + m ≤ J)
    (hp : 1 ≤ p) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (Y Y' : Lattice) (hy : ∀ i, 0 ≤ Y i ∧ Y i < (L ^ m : ℕ))
    (hy' : ∀ i, 0 ≤ Y' i ∧ Y' i < (L ^ m : ℕ))
    (hobs : let X := rectChain t t
      ∀ Z : Lattice, SpinLpLe (X.locHistoryLaw (n := n) g b β j) p
        (fun q => meanDir (q 0)
          (square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Z i)) (L ^ j)) -
          (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Z) : Amb n)) F)
    (hcost : let X := rectChain t t
      ∀ x : X.Grp j, eLpNorm (fun q : X.LocHistory J n =>
        (q ⟨j, Nat.lt_succ_of_le (by omega : j ≤ J)⟩ x : Amb n) -
        q ⟨j + m, Nat.lt_succ_of_le hm⟩ (X.liftAncestor g j m x))
        (p : ℝ≥0∞) (X.locHistoryLaw g b β J) ≤ ENNReal.ofReal G) :
    let X := rectChain t t
    eLpNorm (fun q : Config (Site (t 0) (t 0)) n =>
      meanDir q (square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Y i)) (L ^ j)) -
      meanDir q (square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Y' i)) (L ^ j)))
      (p : ℝ≥0∞) (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal (2 * (F + G)) := by
  dsimp only
  let X := rectChain t t
  let μ := X.locHistoryLaw (n := n) g b β J
  let Q (Z : Lattice) := square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Z i)) (L ^ j)
  let f (Z : Lattice) (q : X.LocHistory J n) := meanDir (q ⟨0, Nat.zero_lt_succ J⟩) (Q Z)
  let u (Z : Lattice) (q : X.LocHistory J n) : Amb n :=
    q ⟨j, Nat.lt_succ_of_le (by omega : j ≤ J)⟩ ((X.per j).proj Z)
  let w (q : X.LocHistory J n) : Amb n := q ⟨j + m, Nat.lt_succ_of_le hm⟩
    ((X.per (j + m)).proj 0)
  have ho (Z : Lattice) : SpinLpLe μ p (f Z - u Z) F := by
    have he := observed_chord_extend hn hc hr (show j ≤ J by omega)
      (Q Z) ((X.per j).proj Z) (hobs Z)
    exact he
  have hcost' (Z : Lattice) (hz : ∀ i, 0 ≤ Z i ∧ Z i < (L ^ m : ℕ)) :
      SpinLpLe μ p (u Z - w) G := by
    have h := hcost ((X.per j).proj Z)
    have he := ancestor_zero (X := X) hL (hg ▸ hc) hm Z hz
    rw [← hg] at he
    rw [he] at h
    refine ⟨?_, h⟩
    have hcont : Continuous (u Z - w) := by dsimp [u, w]; fun_prop
    exact hcont.stronglyMeasurable
  have htotal (Z : Lattice) (hz : ∀ i, 0 ≤ Z i ∧ Z i < (L ^ m : ℕ)) :
      SpinLpLe μ p (f Z - w) (F + G) := by
    have h := (ho Z).add hp (hcost' Z hz) hF hG
    rw [show f Z - u Z + (u Z - w) = f Z - w by abel] at h
    exact h
  have h := (htotal Y hy).sub hp (htotal Y' hy') (by positivity) (by positivity)
  rw [show f Y - w - (f Y' - w) = f Y - f Y' by abel,
    ← two_mul] at h
  have hmeas : Measurable (fun q : Config (X.Grp 0) n =>
      meanDir q (Q Y) - meanDir q (Q Y')) := (measurable_meanDir _).sub (measurable_meanDir _)
  have hmarg := Tools.history_level_eLpNorm (β := β) hn hc hr ⟨0, Nat.zero_lt_succ J⟩
    (p : ℝ≥0∞) (fun q => meanDir q (Q Y) - meanDir q (Q Y'))
    hmeas.aestronglyMeasurable
  rw [LocReflectionProof.rectangular_marginal_zero t t g b β (by omega)] at hmarg
  exact hmarg.symm.trans_le h.2

/-- The scalar estimates for both legs in L6266. Using a single ancestor of
depth k+1 gives the same square-root budget also at k = 0. -/
theorem chord_scales {b B B' : ℝ} (hB : 0 < B) (hb : B / 2 ≤ b)
    (hB' : B / 2 ≤ B') (k : ℕ) :
    spinNoise b ≤ 2 * Real.sqrt ((1 + (k : ℝ)) / B) ∧
      Real.sqrt ((k + 1 : ℕ) / B') ≤ 2 * Real.sqrt ((1 + (k : ℝ)) / B) := by
  have hbp : 0 < b := by linarith
  have hBp : 0 < B' := by linarith
  have hs : 0 ≤ (1 + (k : ℝ)) / B := by positivity
  constructor
  · apply (sq_le_sq₀ (by unfold spinNoise; positivity) (by positivity)).mp
    rw [SpinPredictionBounds.noise_sq hbp, mul_pow, Real.sq_sqrt hs]
    rw [← one_div, ← mul_div_assoc]
    apply (div_le_div_iff₀ hbp hB).2
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) hbp.le]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hs]
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hBp hB).2
    have h : B ≤ 2 * B' := by linarith
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ 4 * B' - B by linarith)]

end SigmaModel.MassMeanChord
