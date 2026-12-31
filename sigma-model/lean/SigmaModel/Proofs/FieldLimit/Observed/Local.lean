module

public import SigmaModel.Statements.FieldLimit.Observed
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms
public import SigmaModel.Proofs.Mob.Telescope.Window
public import SigmaModel.Proofs.Cost.AngleTensor.Lp

/-! The microscopic direction error and the margin at L7981–L7985. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldObserved

theorem window_of_margin {L N j R : ℕ} [NeZero R] (hL : 4 ≤ L)
    {b Q : ℝ} (h : LocMargin L N j R R b Q) :
    MobRectWindow L N j R R b Q := by
  obtain ⟨J, hj, hJ, hd, hd', hb⟩ := h
  have hsize : L ^ (j + 1) ≤ R :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne R)) hd)
  have hpow : 1 ≤ L ^ j := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ] at hsize
  have hs : 2 * L ^ j ≤ R := by nlinarith
  refine ⟨by omega, by nlinarith, by nlinarith, hs, by omega, J, hj, hJ, hd, hd', hb⟩

theorem local_error {n L j t w : ℕ} [NeZero L] {ρ : ℝ → ℝ} {c β : ℝ}
    {B : ℕ → ℝ} (hL : 2 ≤ L) (hρ : IsMobMollifier ρ) (hc : 0 < c)
    (hs : ∀ k ≤ j, 1 < B k ∧ 3 * c * mobEpsilon (B k) < 1 / 2)
    {p : ℝ≥0} (hp : 1 ≤ p) {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (a : Site t w) (μ : Measure (Config (Site t w) n))
    (hd : eLpNorm (fun q : Config (Site t w) n =>
      mobDirection (L := L) ρ c B j (ambient (mobCellSpins a q)) -
        meanDir q (square a (L ^ j))) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal D)
    (hm : eLpNorm (fun q : Config (Site t w) n =>
      mobMean (mobAmplitude n β (B j)) (square a (L ^ j)) q -
        meanDir q (square a (L ^ j))) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal M) :
    SpinLpLe μ p (fun q => mobDirection (L := L) ρ c B j (ambient (mobCellSpins a q)) -
      mobMean (mobAmplitude n β (B j)) (square a (L ^ j)) q) (D + M) := by
  have hdir := (MobDirectionSmooth.proof n L hL ρ hρ c hc B j hs).1.continuous
  have hy : Measurable (fun q : Config (Site t w) n =>
      mobDirection (L := L) ρ c B j (ambient (mobCellSpins a q))) := by
    apply hdir.measurable.comp
    exact Measurable.of_eval fun x =>
      continuous_subtype_val.measurable.comp (measurable_pi_apply (mobSite a x))
  have hx := MobMeanProof.measurable_mobMean (n := n)
    (mobAmplitude n β (B j)) (square a (L ^ j))
  have he := measurable_meanDir (n := n) (square a (L ^ j))
  have H₁ : SpinLpLe μ p _ D := ⟨(hy.sub he).stronglyMeasurable, hd⟩
  have H₂ : SpinLpLe μ p _ M := ⟨(hx.sub he).stronglyMeasurable, hm⟩
  convert H₁.sub hp H₂ hD hM using 1
  funext q
  simp only [Pi.sub_apply]
  abel

end SigmaModel.FieldObserved
