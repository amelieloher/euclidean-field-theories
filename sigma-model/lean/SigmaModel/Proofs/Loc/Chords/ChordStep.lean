module

public import SigmaModel.Proofs.Loc.Chords.ChartError
public import SigmaModel.Proofs.Loc.Chords.PredictionMoment
public import SigmaModel.Proofs.Loc.Chords.Readout
public import SigmaModel.Proofs.Loc.Chords.Terminal

/-! One good-chart chord and its exceptional complement (L3095–L3098). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocChordWindow

open Bg

private theorem chartReadChord {G : Type*} {n : ℕ} (u : Config G n) (e : Sph n)
    (x : G) (y : Option G) {b K : ℝ} (hb : 0 < b) (hs : 0 ≤ Real.log b)
    (hchart : ∀ v, v = x ∨ y = some v →
      0 ≤ inner ℝ (e : Amb n) (u v : Amb n) ∧
        ‖Real.sqrt b • spinProj e (u v : Amb n)‖ ≤ K * Real.log b ^ 30) :
    let r := y.elim e u
    let A := K ^ 2 * (2 : ℝ) ^ 60 * (Nat.factorial 60 : ℝ)
    Real.sqrt b * ‖(u x : Amb n) - r‖ ≤
      ‖locRead x y (fun v => Real.sqrt b • spinProj e (u v : Amb n))‖ + 2 * A := by
  dsimp only
  let A := K ^ 2 * (2 : ℝ) ^ 60 * (Nat.factorial 60 : ℝ)
  let r := y.elim e u
  have hH (v : G) (hv : v = x ∨ y = some v) :
      Real.sqrt b * |1 - inner ℝ (e : Amb n) (u v : Amb n)| ≤ A :=
    (heightError e (u v) hb (hchart v hv).1 (hchart v hv).2).trans (chartDeficitBound hb hs)
  have hr : Real.sqrt b * |1 - inner ℝ (e : Amb n) r| ≤ A := by
    cases y with
    | none =>
      have he : inner ℝ (e : Amb n) e = 1 := by simp
      simpa [r, he] using (show 0 ≤ A by dsimp [A]; positivity)
    | some y => exact hH y (Or.inr rfl)
  have htr : Real.sqrt b • spinProj e (u x : Amb n) -
      Real.sqrt b • spinProj e (r : Amb n) =
      locRead x y (fun v => Real.sqrt b • spinProj e (u v : Amb n)) := by
    cases y <;> simp [r, locRead, proj_self]
  have h := chordWithProjection e (u x) r b
  rw [htr, mul_add] at h
  exact h.trans (add_le_add_right (by linarith only [hH x (Or.inl rfl), hr]) _)

private theorem momentFourTerms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p A : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) {W f r g e : Ω → ℝ}
    (hW : Measurable W) (hr : Measurable r) (hg : Measurable g) (he : Measurable e)
    (hf : ∀ q, 0 ≤ f q) (hpoint : ∀ q, f q ≤ r q + g q + A + e q) :
    locMoment μ p W f ≤ locMoment μ p W r + locMoment μ p W g +
      ENNReal.ofReal A * locMoment μ p W (fun _ => 1) + locMoment μ p W e := by
  have hm := moment_mono_of_abs (μ := μ) (W := W) (Y := f)
    (Z := fun q => r q + g q + A + e q) (zero_le_one.trans hp) (fun q => by
      rw [abs_of_nonneg (hf q), abs_of_nonneg ((hf q).trans (hpoint q))]
      exact hpoint q)
  have ha := moment_scale (μ := μ) (Y := fun (_ : Ω) => 1)
    (zero_lt_one.trans_le hp) hW measurable_const hA
  simp only [mul_one] at ha
  refine hm.trans ((moment_add hp hW ((hr.add hg).add measurable_const) he).trans ?_)
  apply add_le_add_left
  refine (moment_add hp hW (hr.add hg) (measurable_const (a := A))).trans ?_
  exact add_le_add (moment_add hp hW hr hg) ha.le

theorem oneChordMoment {n J : ℕ} {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
    (i : Fin J) (g : ℕ → StepGrid) (b : ℕ → ℝ) (C : Lattice → Lattice → ℝ)
    (x : (rectChain t w).Grp i) (y : Option ((rectChain t w).Grp i))
    {μ : Measure ((rectChain t w).LocHistory J n)} {W : (rectChain t w).LocHistory J n → ℝ}
    (hW : Measurable W) {p K c : ℝ} (hp : 1 ≤ p) (hK : 0 < K) (hc : 0 < c)
    (hb : 0 < b i) (hs : 1 ≤ Real.log (b i))
    (hlarge : max (2 * Real.log K / c) (8 / c) ≤ Real.log (b i))
    (hp' : p ≤ 2 * Real.log (b i) ^ (3 / 2 : ℝ))
    {S : Set ((rectChain t w).LocHistory J n)} (hS : MeasurableSet S)
    (hbad : μ Sᶜ ≤ ENNReal.ofReal (K * Real.exp (-c * Real.log (b i) ^ 12))) {B : ℝ≥0∞} :
    let X := rectChain t w
    let pole (q : X.LocHistory J n) :=
      q i.succ ((X.per i).blockOf (g i) (X.per (i.val + 1)) x)
    let R (q : X.LocHistory J n) :=
      locFreeResidual g b C (X := X) i x y (q i.castSucc) (q i.succ)
    let P := foldKernel (X.per i).lift (X.per (i.val + 1)).proj ((g i).pred C)
    let L (v : X.Grp (i.val + 1)) := locRead x y (fun u => P u v)
    let o := (X.per i).blockOf (g i) (X.per (i.val + 1)) x
    let cost (q : X.LocHistory J n) :=
      Real.sqrt (b i) *
        ‖(q i.castSucc x : Amb n) - ((y.elim (pole q) (q i.castSucc) : Sph n) : Amb n)‖
    let A := K ^ 2 * (2 : ℝ) ^ 60 * (Nat.factorial 60 : ℝ)
    (∀ q ∈ S, ∀ v, v = x ∨ y = some v →
      0 ≤ inner ℝ (pole q : Amb n) (q i.castSucc v : Amb n) ∧
      ‖Real.sqrt (b i) • spinProj (pole q) (q i.castSucc v : Amb n)‖ ≤
        K * Real.log (b i) ^ 30) →
    (∀ j : Fin n,
      locMoment μ p W (fun q => inner ℝ (spinProj (pole q) (EuclideanSpace.single j 1)) (R q))
        ≤ B) →
    locMoment μ p W cost ≤
      (n : ℝ≥0∞) * B +
        ENNReal.ofReal (∑ Y, |L Y| * (siteDist o Y : ℝ)) *
          (⨆ e, locMoment μ p W (locSpatialChord b i.succ e)) +
      ENNReal.ofReal (2 * A) * locMoment μ p W (fun _ => 1) +
      ENNReal.ofReal (2 * Real.exp (-(Real.log (b i) ^ 8) / p)) * eLpNorm W 2 μ ^ p⁻¹ := by
  intro X pole R P L o cost A hchart hres
  let predCost (q : X.LocHistory J n) : ℝ :=
    ∑ Y, |L Y| * ‖Real.sqrt (b (i.val + 1)) • spinProj (pole q) (q i.succ Y : Amb n)‖
  let err : X.LocHistory J n → ℝ := Sᶜ.indicator (fun _ => 2 * Real.sqrt (b i))
  have he : Measurable pole := (measurable_pi_apply o).comp (measurable_pi_apply i.succ)
  have hr : Measurable R := residual_measurable g b C i x y
  have hpred : Measurable predCost := by
    apply Finset.measurable_sum
    intro v _
    apply measurable_const.mul
    apply Continuous.measurable
    unfold spinProj
    dsimp [pole]
    fun_prop
  have herr : Measurable err := measurable_const.indicator hS.compl
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpoint (q : X.LocHistory J n) : cost q ≤ ‖R q‖ + predCost q + 2 * A + err q := by
    by_cases hq : q ∈ S
    · rw [show err q = 0 by simp [err, hq], add_zero]
      have hread := readPredictionBound P
        (fun v => Real.sqrt (b i) • spinProj (pole q) (q i.castSucc v : Amb n))
        (fun v => Real.sqrt (b (i.val + 1)) • spinProj (pole q) (q i.succ v : Amb n)) x y
      exact (chartReadChord (q i.castSucc) (pole q) x y hb (zero_le_one.trans hs)
        (hchart q hq)).trans (add_le_add_left hread _)
    · rw [show err q = 2 * Real.sqrt (b i) by simp [err, hq]]
      have hn := norm_sub_le (q i.castSucc x : Amb n)
        ((y.elim (pole q) (q i.castSucc) : Sph n) : Amb n)
      rw [spinNorm, spinNorm, one_add_one_eq_two] at hn
      refine (show cost q ≤ 2 * Real.sqrt (b i) by
        simpa only [cost, mul_comm (2 : ℝ)] using
          mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans ?_
      exact le_add_of_nonneg_left (by positivity)
  have hcost (q) : 0 ≤ cost q := by dsimp [cost]; positivity
  have hmain := momentFourTerms (μ := μ) hp (show 0 ≤ 2 * A by positivity) hW hr.norm
    hpred herr hcost hpoint
  have ht := momentVectorResidual hW he hr (residual_tangent g b C i x y) hp hres
  have hP := coarsePredictionMoment (μ := μ) hW hp (b i.succ)
    (V := fun q : X.LocHistory J n => q i.succ) (measurable_pi_apply i.succ) o L
  have herr₀ : μ Sᶜ ≤ ENNReal.ofReal (Real.exp (-(c / 2 * Real.log (b i) ^ 12))) :=
    hbad.trans (ENNReal.ofReal_le_ofReal (by
      simpa only [neg_mul] using chartTailAbsorb hs hc hK ((le_max_left _ _).trans hlarge)))
  have herr' := momentFromTail hW hS.compl hp (M := 2 * Real.sqrt (b i)) (a := 0)
    (by positivity) (Y := err)
    (fun q hq => by simp [err, Set.indicator_of_notMem hq])
    (fun q => by
      by_cases hq : q ∈ S <;> simp [err, hq, abs_of_nonneg (Real.sqrt_nonneg (b i))]) herr₀
  simp only [ENNReal.ofReal_zero, zero_mul, zero_add] at herr'
  exact hmain.trans (add_le_add (add_le_add_left (add_le_add ht hP) _) (herr'.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (chartErrorAbsorb hb hc (zero_lt_one.trans_le hp) hs
        ((le_max_right _ _).trans hlarge) hp')) _)))

end SigmaModel.LocChordWindow
