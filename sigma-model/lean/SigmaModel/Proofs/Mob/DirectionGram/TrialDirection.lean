module

public import SigmaModel.Proofs.Mob.TrialGradient.DirectionData

/-! Averaged fine-cell directions in the pairing estimate, L5533 and L5555–L5557. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MobTrialPairing

open MobTrialGradientProof

noncomputable section

/-- A uniform fine-cell approximation to microscopic directions yields a
chord estimate after averaging over the partition. -/
theorem direction_moment {R n s d : ℕ} [NeZero R] (hn : 3 ≤ n)
    (β : ℝ) (p : ℝ≥0) (hp : 1 ≤ p) (a : Site R R)
    (hs : 0 < s) (hd : 0 < d) (hR : s*d ≤ R)
    (y : (MobOffset s → Amb n) → Amb n) (hy : Continuous y)
    (hyn : ∀ q : Config (MobOffset s) n, ‖y (ambient q)‖ ≤ 1)
    {u v Cm Cy Cs ε : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hCm : 0 ≤ Cm) (hCy : 0 ≤ Cy) (hCs : 0 ≤ Cs) (hε : 0 ≤ ε)
    (hr : v/u ≤ 1) (hr' : |v/u-1| ≤ Cs*ε^2)
    (hfine : ∀ o : MobOffset d, let D := square (cellCorner (s := s) a o) s
      eLpNorm (fun q => mobMean u D q - meanDir q D) (p : ℝ≥0∞)
        (torusLaw β R R n) ≤ ENNReal.ofReal (Cm*ε^2))
    (hclose : ∀ o : MobOffset d, let a' := cellCorner (s := s) a o
      eLpNorm (fun q => y (ambient (mobCellSpins a' q)) -
        meanDir q (square a' s)) (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (Cy*ε^2))
    (hcoarse : eLpNorm (fun q => mobMean v (square a (s*d)) q -
        meanDir q (square a (s*d))) (p : ℝ≥0∞) (torusLaw β R R n) ≤
          ENNReal.ofReal (Cm*ε^2))
    (hadj : eLpNorm (fun q => meanDir q (square a (s*d)) - mobRightDir a (s*d) q)
        (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (Cm*ε)) :
    SpinLpLe (torusLaw β R R n) p
      (fun q => average fun o : MobOffset d =>
        ‖y (ambient (mobCellSpins (cellCorner (s := s) a o) q)) -
          mobRightDir a (s*d) q‖) ((2*Cm + Real.sqrt (6*(Cm+Cy+Cs)))*ε) := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let Ω := Config (Site R R) n
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let D (o : MobOffset d) := square (cellCorner (s := s) a o) s
  let Q := square a (s*d)
  let f (o : MobOffset d) (q : Ω) := y (ambient (mobCellSpins (cellCorner (s := s) a o) q))
  let g (o : MobOffset d) (q : Ω) := meanDir q (D o)
  let x (o : MobOffset d) (q : Ω) := mobMean u (D o) q
  let m (q : Ω) := meanDir q Q
  let z (q : Ω) := mobMean v Q q
  let e (q : Ω) := mobRightDir a (s*d) q
  have hf (o : MobOffset d) : StronglyMeasurable (f o) :=
    (hy.comp (continuous_pi fun x => continuous_subtype_val.comp
      (continuous_apply (mobSite (cellCorner (s := s) a o) x)))).stronglyMeasurable
  have hg (o : MobOffset d) : StronglyMeasurable (g o) :=
    (SigmaModel.measurable_meanDir _).stronglyMeasurable
  have hx (o : MobOffset d) : StronglyMeasurable (x o) :=
    (measurable_mobMean _ _).stronglyMeasurable
  have hm : StronglyMeasurable m := (SigmaModel.measurable_meanDir _).stronglyMeasurable
  have hz : StronglyMeasurable z := (measurable_mobMean _ _).stronglyMeasurable
  have he : StronglyMeasurable e := (SigmaModel.measurable_meanDir _).stronglyMeasurable
  have hunit : ∀ᵐ q ∂μ, ‖m q‖ = 1 := by
    have hQ : Q.Nonempty := ⟨a, CostTuples.mem_square_coords.mpr
      ⟨0, Nat.mul_pos hs hd, 0, Nat.mul_pos hs hd, by simp [CostTuples.squareCorner]⟩⟩
    filter_upwards [MeanSpinNonzero.proof n (by omega) β R Q hQ] with q hq
    exact hq.2
  let M := (Cm+Cy+Cs)*ε^2
  have hM : 0 ≤ M := by positivity
  have hfx (o : MobOffset d) : SpinLpLe μ p (f o-x o) M := by
    have h₁ : SpinLpLe μ p (f o-g o) (Cy*ε^2) := ⟨(hf o).sub (hg o), hclose o⟩
    have h₂ : SpinLpLe μ p (x o-g o) (Cm*ε^2) := ⟨(hx o).sub (hg o), hfine o⟩
    have h₂' := h₂.neg
    rw [neg_sub] at h₂'
    have h := h₁.add hp h₂' (by positivity) (by positivity)
    rw [sub_add_sub_cancel] at h
    exact h.mono (by dsimp [M]; nlinarith)
  have hz' : SpinLpLe μ p (z-m) M :=
    (show SpinLpLe μ p (z-m) (Cm*ε^2) from ⟨hz.sub hm, hcoarse⟩).mono
      (by dsimp [M]; gcongr; linarith)
  have hnest (q : Ω) : average (fun o => x o q) = (v/u) • z q :=
    nested_mean a hs hd hR hu hv q
  have hchord := nested_chord_moment hp f x m z (div_nonneg hv.le hu.le) hr hM
    (fun _ _ => hyn _) (fun q => meanDir_norm_le q Q) hunit hf hm hnest hfx hz'
    (hr'.trans (by dsimp [M]; gcongr; linarith))
  have hchord' : SpinLpLe μ p (fun q => average fun o => ‖f o q-m q‖)
      (Real.sqrt (6*(Cm+Cy+Cs))*ε) := by
    have hE : Real.sqrt (6*M) = Real.sqrt (6*(Cm+Cy+Cs))*ε := by
      unfold M
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hε]
    rwa [hE] at hchord
  have hzero (o : MobOffset d) : SpinLpLe μ p (f o-f o) (Cm*ε) := by
    rw [sub_self]
    exact SpinLpLe.uniform stronglyMeasurable_zero (fun q => by simp; positivity)
  have hme : SpinLpLe μ p (m-e) (Cm*ε) := ⟨hm.sub he, hadj⟩
  exact (neighbour_chord_moment hp f f m e (by positivity) (by positivity) hf he hzero
    hchord' hme).mono (by ring_nf; exact le_rfl)

end

end SigmaModel.MobTrialPairing

