module

public import SigmaModel.Proofs.Mob.TrialGradient.Direction

/-! Microscopic averaged direction comparison at the trial scales, L5533. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.MobTrialGradientProof

theorem cell_direction_moment {R n s d : ℕ} [NeZero R] (hn : 3 ≤ n) (β : ℝ)
    (p : ℝ≥0) (hp : 1 ≤ p) (a : Site R R) (hs : 0 < s) (hd : 0 < d)
    (hR : s*d ≤ R) {u v C Cs ε : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hC : 0 ≤ C) (hCs : 0 ≤ Cs) (hε : 0 ≤ ε)
    (hr : v/u ≤ 1) (hr' : |v/u-1| ≤ Cs*ε^2)
    (hfine : ∀ o : MobOffset d,
      let D := square (cellCorner (s := s) a o) s
      let μ := torusLaw β R R n
      eLpNorm (fun q => mobMean u D q - meanDir q D) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (C*ε^2) ∧
      eLpNorm (fun q => meanDir q D - mobRightDir (cellCorner (s := s) a o) s q)
        (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (C*ε))
    (hcoarse :
      let Q := square a (s*d)
      let μ := torusLaw β R R n
      eLpNorm (fun q => mobMean v Q q - meanDir q Q) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (C*ε^2) ∧
      eLpNorm (fun q => meanDir q Q - mobRightDir a (s*d) q)
        (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (C*ε)) :
    SpinLpLe (torusLaw β R R n) p
      (fun q => average fun o : MobOffset d =>
        ‖mobRightDir (cellCorner (s := s) a o) s q - mobRightDir a (s*d) q‖)
      ((2*C+Real.sqrt (6*(C+Cs)))*ε) := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let Ω := Config (Site R R) n
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let D (o : MobOffset d) := square (cellCorner (s := s) a o) s
  let Q := square a (s*d)
  let f (o : MobOffset d) (q : Ω) := meanDir q (D o)
  let x (o : MobOffset d) (q : Ω) := mobMean u (D o) q
  let w (o : MobOffset d) (q : Ω) := mobRightDir (cellCorner (s := s) a o) s q
  let m (q : Ω) := meanDir q Q
  let z (q : Ω) := mobMean v Q q
  let e (q : Ω) := mobRightDir a (s*d) q
  have hf (o : MobOffset d) : StronglyMeasurable (f o) := (measurable_meanDir _).stronglyMeasurable
  have hx (o : MobOffset d) : StronglyMeasurable (x o) :=
    (measurable_mobMean _ _).stronglyMeasurable
  have hw (o : MobOffset d) : StronglyMeasurable (w o) := (measurable_meanDir _).stronglyMeasurable
  have hm : StronglyMeasurable m := (measurable_meanDir _).stronglyMeasurable
  have hz : StronglyMeasurable z := (measurable_mobMean _ _).stronglyMeasurable
  have he : StronglyMeasurable e := (measurable_meanDir _).stronglyMeasurable
  have hfn (o : MobOffset d) (q : Ω) : ‖f o q‖ ≤ 1 := meanDir_norm_le _ _
  have hmn (q : Ω) : ‖m q‖ ≤ 1 := meanDir_norm_le _ _
  have hunit : ∀ᵐ q ∂μ, ‖m q‖ = 1 := by
    have hQ : Q.Nonempty :=
      ⟨a, CostTuples.mem_square_coords.mpr ⟨0, Nat.mul_pos hs hd, 0,
        Nat.mul_pos hs hd, by simp [CostTuples.squareCorner]⟩⟩
    filter_upwards [MeanSpinNonzero.proof n (by omega) β R Q hQ] with q hq
    exact hq.2
  let M := (C+Cs)*ε^2
  have hM : 0 ≤ M := by positivity
  have hmf (o : MobOffset d) : SpinLpLe μ p (f o - x o) M := by
    have h : SpinLpLe μ p (x o-f o) (C*ε^2) := ⟨(hx o).sub (hf o), (hfine o).1⟩
    have h' := h.neg
    rw [neg_sub] at h'
    exact h'.mono (by dsimp [M]; gcongr; linarith)
  have hmz : SpinLpLe μ p (z-m) M :=
    (show SpinLpLe μ p (z-m) (C*ε^2) from ⟨hz.sub hm, hcoarse.1⟩).mono
      (by dsimp [M]; gcongr; linarith)
  have hnest (q : Ω) : average (fun o => x o q) = (v/u) • z q :=
    nested_mean a hs hd hR hu hv q
  have hchord := nested_chord_moment hp f x m z (div_nonneg hv.le hu.le) hr hM
    hfn hmn hunit hf hm hnest hmf hmz (hr'.trans (by dsimp [M]; gcongr; linarith))
  have hchord' : SpinLpLe μ p (fun q => average fun o => ‖f o q-m q‖)
      (Real.sqrt (6*(C+Cs))*ε) := by
    have hE : Real.sqrt (6*M) = Real.sqrt (6*(C+Cs))*ε := by
      unfold M
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hε]
    rwa [hE] at hchord
  have hfw (o : MobOffset d) : SpinLpLe μ p (w o-f o) (C*ε) := by
    have h : SpinLpLe μ p (f o-w o) (C*ε) := ⟨(hf o).sub (hw o), (hfine o).2⟩
    simpa only [neg_sub] using h.neg
  have hme : SpinLpLe μ p (m-e) (C*ε) := ⟨hm.sub he, hcoarse.2⟩
  have h := neighbour_chord_moment hp f w m e (by positivity : 0 ≤ C*ε)
    (by positivity : 0 ≤ Real.sqrt (6*(C+Cs))*ε) hw he hfw hchord' hme
  exact h.mono (by ring_nf; exact le_rfl)

end SigmaModel.MobTrialGradientProof


