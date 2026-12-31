module

public import SigmaModel.Statements.Loc.Chords
public import SigmaModel.Statements.Loc.Rectangle
public import SigmaModel.Statements.Loc.PressureAssembly
public import SigmaModel.Statements.Loc.Determinant
public import SigmaModel.Statements.Loc.Tiles
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Assembly of l.loc.chords (L3085-L3109), t.loc.pressure (L3202-L3216) and l.loc.tiles
(L3220-L3240) from the preceding estimates. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private theorem locWeightedSumError {k : ℕ} (F G a : Fin k → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ j, |F j - G j| ≤ C) (ha : (∑ j, |a j|) ≤ 9) :
    |(∑ j, a j * F j) - (∑ j, a j * G j)| ≤ 9 * C := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ j, |a j * (F j - G j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |a j| * C := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
    _ = (∑ j, |a j|) * C := by rw [Finset.sum_mul]
    _ ≤ 9 * C := mul_le_mul_of_nonneg_right ha hC

/-- Assemble the pressure asymptotic from the sampled pin/bulk estimates and the convexity
bracket. The error amplification accounts for signed interpolation coefficients (L3214). -/
theorem locPressureAssembly (mesh : LocPressureMesh.Stmt) : LocPressure.Stmt := by
  intro n hn
  obtain ⟨A, hA⟩ := mesh n hn
  refine ⟨A, ?_⟩
  intro r₀ r₁ hr₀ hr₁
  obtain ⟨C, B₀, hC, hB₀, est⟩ := hA r₀ r₁ hr₀ hr₁
  refine ⟨10 * C, B₀, by positivity, hB₀, ?_⟩
  intro β p hp t w _ _ ht hw hasp B hB hlarge
  obtain ⟨k, t', w', lo, hi, hE, hlo, hhi, hloG, hhiG, hloR, hhiR⟩ :=
    est β p hp t w ht hw hasp B hB hlarge
  let err := (w : ℝ)⁻¹ ^ 2 + B ^ (-(1 / 2 : ℝ)) * (1 + Real.log B) ^ A
  let G := fun j => excess n β p (t' j + 3) (w' j + 3)
  let R := fun j => ((n : ℝ) - 1) / 2 * Real.log B +
    locPressureShape n (((t' j + 3 : ℕ) : ℝ) / (w' j + 3 : ℕ))
  have hB1 : 1 ≤ B := hB₀.le.trans hlarge
  have he : 0 ≤ err := by
    dsimp [err]
    have hlog := Real.log_nonneg hB1
    positivity
  have hlow := locWeightedSumError G R lo (C * err) (mul_nonneg hC.le he) hE hlo
  have hhigh := locWeightedSumError G R hi (C * err) (mul_nonneg hC.le he) hE hhi
  change |(∑ j, lo j * R j) - _| ≤ C * err at hloR
  change |(∑ j, hi j * R j) - _| ≤ C * err at hhiR
  change (∑ j, lo j * G j) ≤ _ at hloG
  change _ ≤ (∑ j, hi j * G j) at hhiG
  rw [abs_le]
  constructor
  · nlinarith [(abs_le.mp hlow).1, (abs_le.mp hloR).1]
  · nlinarith [(abs_le.mp hhigh).2, (abs_le.mp hhiR).2]

/-- Combine the tile geometry with the bounded square excess. The stiffness threshold is
raised to absorb the constant in the pressure estimate at twice the tile size. -/
theorem locTileScaleAssembly (geom : LocDyadicTileGeometry.Stmt)
    (pressure : LocSquareExcess.Stmt) : LocTileScale.Stmt := by
  intro n L hn hL hdyadic
  obtain ⟨B₁, hB₁, hgeom⟩ := geom n L hn hL hdyadic
  obtain ⟨C, B₂, _, _, hpressure⟩ := pressure n hn
  let d : ℝ := ((n : ℝ) - 1) / 2
  let B₀ := max (max B₁ B₂) (Real.exp (C + d * Real.log 2))
  have h₁ : B₁ ≤ B₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₂ : B₂ ≤ B₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨B₀, hB₁.trans_le h₁, ?_⟩
  intro β p hp j B hremaining hlarge hsize
  obtain ⟨W, hW0, hW, hWd, hlo, hhi, hdvd, B', hrem', hB', hB'upper⟩ :=
    hgeom β j B hremaining (h₁.trans hlarge) hsize
  let _ := hW0
  refine ⟨W, hW0, hW, hWd, hlo, hhi, hdvd, ?_⟩
  have hw : 3 ≤ 2 * W := by omega
  have hremNat : IsRemaining n β (↑(2 * W : ℕ)) B' := by
    push_cast
    exact hrem'
  have hp' := hpressure β p hp (2 * W) hw B' hremNat ((h₂.trans hlarge).trans hB')
  have hpos : 0 < B := lt_trans (by norm_num : (0 : ℝ) < 1) (hB₁.trans_le (h₁.trans hlarge))
  have hlog : Real.log B' ≤ Real.log 2 + Real.log B := by
    rw [← Real.log_mul (by norm_num) hpos.ne']
    exact Real.log_le_log (hpos.trans_le hB') hB'upper
  have hC : C + d * Real.log 2 ≤ Real.log B := by
    rw [← Real.log_exp (C + d * Real.log 2)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hlarge)
  have hd : 0 ≤ d := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d]
    linarith
  change excess n β p (2 * W) (2 * W) ≤ (d + 1) * Real.log B
  change excess n β p (2 * W) (2 * W) ≤ d * Real.log B' + C at hp'
  nlinarith [mul_le_mul_of_nonneg_left hlog hd]

theorem locTilesAssembly (tiles : LocTileMoment.Stmt) (geom : LocDyadicTileGeometry.Stmt)
    (pressure : LocSquareExcess.Stmt) : LocTiles.Stmt :=
  ⟨tiles, locTileScaleAssembly geom pressure⟩

private theorem locIterateChord (q A : ℝ≥0∞) (hq : q + q = 1) (d : ℕ → ℝ≥0∞)
    (h j : ℕ) (step : ∀ k, j ≤ k → k < j + h → d k ≤ A + q * d (k + 1)) :
    d j ≤ A + A + q ^ h * d (j + h) := by
  induction h generalizing j with
  | zero => simp
  | succ h ih =>
    have hs := step j le_rfl (by omega)
    have ht := ih (j + 1) fun k hj hk => step k (by omega) (by omega)
    rw [show j + (h + 1) = j + 1 + h by omega]
    calc
      _ ≤ A + q * d (j + 1) := hs
      _ ≤ A + q * (A + A + q ^ h * d (j + 1 + h)) := by gcongr
      _ = A + A + q ^ (h + 1) * d (j + 1 + h) := by
        rw [mul_add, mul_add, ← add_mul, hq, one_mul, pow_succ', mul_assoc]
        exact (add_assoc A A _).symm

/-- Iterate the spatial estimate from the prepared window and apply the consequences
at L3032-L3033. A parent comparison is taken only at the first step. -/
theorem locChordsAssembly (window : LocChordWindow.Stmt)
    (consequences : LocChordConsequences.Stmt) : LocChords.Stmt := by
  refine ⟨?_, consequences⟩
  obtain ⟨D, hD, hw⟩ := window
  refine ⟨D, hD, ?_⟩
  simp only [LocWeightedChords.AtExponent, ite_true] at hw
  simp only [LocWeightedChords.AtExponent, Bool.false_eq_true, ite_false]
  intro n hn φ A F
  obtain ⟨L₀, hL₀⟩ := hw n hn φ A F
  refine ⟨L₀, ?_⟩
  intro L _ hL hLL hDyad K C_L σ κ C hK hF hκ hC P Dlog Cstrength hP hstrength C₁ hC₁
  obtain ⟨c, Kc, b₀, hc, hKc, hb₀, step⟩ :=
    hL₀ L hL hLL hDyad K C_L σ κ C hK hF hκ hC P Dlog Cstrength hP hstrength C₁ hC₁
  let K' := (1 + 3 * Kc) * Kc
  have hKc₀ : 0 ≤ Kc := by linarith
  have hK' : 1 ≤ K' := by dsimp [K']; nlinarith
  refine ⟨c, K', b₀, hc, hK', hb₀, ?_⟩
  intro H hH s β b B Y J t w _ _ hs hadmitted hav i hb hh hj hside W hfuture hLp hW p hEven hp hlo
  have hs' :=
    step H hH s β b B Y J t w hs hadmitted hav i hb hh hj hside W hfuture hLp hW p hEven hp hlo
  obtain ⟨hstart, hstep, hterminal⟩ := hs'
  let X := rectChain t w
  let μ := X.locHistoryLaw (n := n) K.grid b β J
  let lag := locLag C₁ (b i)
  let budget := ENNReal.ofReal (Kc * Real.sqrt p) * locMoment μ (p : ℝ) W (fun _ => 1) +
    ENNReal.ofReal (Kc * Real.exp (-c * Real.log (b i) ^ 8 / p)) * eLpNorm W 2 μ ^ (p : ℝ)⁻¹
  let d := fun k : ℕ =>
    if hk : i.val + k ≤ J then
      let j : Fin (J + 1) := ⟨i.val + k, Nat.lt_succ_of_le hk⟩
      ⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b j e)
    else 0
  have hlag1 : 1 ≤ lag := hh
  have hlag : 1 + (lag - 1) = lag := by omega
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    simp only [one_div, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)
  have hd : d 1 ≤ budget + budget + budget := by
    have hi := locIterateChord (1 / 2) budget hhalf d (lag - 1) 1
      (fun k h₁ h₂ => hstep k h₁ (show k < lag by simpa only [hlag] using h₂))
    rw [hlag] at hi
    exact hi.trans (add_le_add_right hterminal _)
  intro e
  calc
    _ ≤ budget + ENNReal.ofReal Kc * d 1 := hstart e
    _ ≤ budget + ENNReal.ofReal Kc * (budget + budget + budget) := by gcongr
    _ = ENNReal.ofReal (1 + 3 * Kc) * budget := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      rw [show ENNReal.ofReal 3 = (3 : ℝ≥0∞) by norm_num]
      ring
    _ = _ := by
      dsimp [budget, K']
      rw [mul_add]
      simp only [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + 3 * Kc)]
      simp [μ, X, mul_assoc]

/-- Combine the Laplacian determinant with its symbol correction (L3134-L3150). -/
theorem locDeterminantAssembly (shape : LocShapeSeries.Stmt) (lap : LocLaplaceLogDet.Stmt)
    (corr : LocLogDetCorrection.Stmt) : LocLogDet.Stmt := by
  refine ⟨shape.1, ?_⟩
  intro F r₀ r₁ hr₀ hr₁
  obtain ⟨C₀, hC₀, hLap⟩ := lap r₀ r₁ hr₀ hr₁
  obtain ⟨C₁, hC₁, hCorr⟩ := corr F r₀ r₁ hr₀ hr₁
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro κ hκ
  obtain ⟨hi, hC⟩ := hCorr κ hκ
  refine ⟨hi, ?_⟩
  intro t w _ _ ht hw hasp
  let r := (t : ℝ) / w
  let a := (t : ℝ) * w
  let l := locReducedLog laplaceForm t w - a * locAverageLog laplaceForm -
    2 * Real.log t - locRectShape r
  let c := locReducedLog κ t w - locReducedLog laplaceForm t w -
    a * (locAverageLog κ - locAverageLog laplaceForm)
  have hl : |l| ≤ C₀ / (w : ℝ) ^ 2 := hLap t w ht hw hasp
  have hc : |c| ≤ C₁ / (w : ℝ) ^ 2 := hC t w ht hw hasp
  calc
    _ = |l + c| := by congr 1; dsimp [l, c, r, a]; ring
    _ ≤ |l| + |c| := abs_add_le _ _
    _ ≤ C₀ / (w : ℝ) ^ 2 + C₁ / (w : ℝ) ^ 2 := add_le_add hl hc
    _ = _ := by rw [add_div]

/-- Reassemble the separately used conclusions of l.loc.rectangle (L2770-L2776). -/
def LocRectangle.Stmt : Prop :=
  LocPressureExists.Stmt ∧ LocRectanglePressure.Stmt ∧ LocRectanglePrefix.Stmt ∧
    LocBondMoment.Stmt

end SigmaModel


