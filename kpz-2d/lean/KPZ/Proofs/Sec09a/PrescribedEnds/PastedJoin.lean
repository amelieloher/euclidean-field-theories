module

public import KPZ.Proofs.Sec09a.PrescribedEnds.Buffers
public import KPZ.Proofs.Sec09a.PrescribedEnds.Join
import KPZ.Proofs.Common.GaussianKernels

/-!
# Joining a recentered crossing to the buffers

The two new offsets and their difference are the three quadratic losses
in the proof of Lemma 9.6. The crossing transports the original free height
and retains the original kinetic energy.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure B} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {ξ' : NoiseSpace ⊤ → B → ℝ}
  {η : Mollifier} {d v a b u : ℝ}

/-- The pair of dyadic indices determines the affine shear of the crossing. -/
@[expose] public noncomputable def indexPair (i : ℕ) (x y : Plane) : EndIndices :=
  (squareIndex i x, squareIndex i y)

/-- The configuration on the original experiment with the fresh buffers appended. -/
@[expose] public noncomputable def pastedConfig (i : ℕ) (a b u : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (ξ' : NoiseSpace ⊤ → B → ℝ) (x y : Ω → Plane)
    (p : Ω × B) : NoiseSpace ⊤ → ℝ :=
  noiseConfig (crossingSplice i a b u ξ ξ' (indexPair i (x p.1) (y p.1))) p

/-- Two-ended heights commute with a pullback on the sample space. -/
public theorem height_precomp {W V : Type} [MeasurableSpace W] [MeasurableSpace V]
    {l : ℝ≥0∞} (η : Mollifier) (d v : ℝ) (χ : NoiseSpace l → W → ℝ) (f : V → W)
    (a b : ℝ) (x y : Plane) (p : V) :
    twoEndedHeight η d v (fun h z => χ h (f z)) a b x y p =
      twoEndedHeight η d v χ a b x y (f p) := by
  have he (x y : Plane) :
      twoEndedMass η d v (fun h z => χ h (f z)) a b x y p =
        twoEndedMass η d v χ a b x y (f p) := by
    simp only [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    rfl
  have hh : (∀ x y, twoEndedMass η d v (fun h z => χ h (f z)) a b x y p ≠ ⊤) ↔
      ∀ x y, twoEndedMass η d v χ a b x y (f p) ≠ ⊤ :=
    forall_congr' fun x => forall_congr' fun y => by rw [he x y]
  unfold twoEndedHeight
  rw [hh, he]

private theorem left_active_off {a b u : ℝ} :
    Icc (0 + 1) (u - 1) ×ˢ (univ : Set Plane) ⊆ (timeSlab u (u + (b - a)))ᶜ := by
  intro z hz h
  exact (not_le_of_gt (show z.1 < u by linarith [hz.1.2])) h.1.1

private theorem right_active_off {a b u : ℝ} :
    Icc (u + (b - a) + 1) (b - a + 2 * u - 1) ×ˢ (univ : Set Plane) ⊆
      (timeSlab u (u + (b - a)))ᶜ := by
  intro z hz h
  exact (not_le_of_gt (show u + (b - a) < z.1 by linarith [hz.1.1])) h.1.2

private theorem join_arith {i : ℕ} (hs : 0 < b - a) (hu : 0 < u) (hus : u ≤ b - a)
    (X Y : Plane) (l m r F E : ℝ)
    (hjoin : l + Real.log (heatKernel u (X - squareCentre i (squareIndex i X))) +
      (m + Real.log (heatKernel (b - a)
        ((Y - squareCentre i (squareIndex i Y)) - (X - squareCentre i (squareIndex i X))))) +
      (r + Real.log (heatKernel u (-(Y - squareCentre i (squareIndex i Y))))) -
        1 / 3 - |E| ≤ F) :
    l + r + (m + Real.log (heatKernel (b - a) (Y - X))) +
      ‖Y - X‖ ^ 2 / (2 * (b - a)) - (4 : ℝ) ^ (i + 1) / u -
        2 * Real.log (2 * Real.pi * u) - 1 / 3 - |E| ≤ F := by
  have hcost := three_quadratic_cost hu hus (squareCentre_dist_sq i X) (squareCentre_dist_sq i Y)
  simp only [KPZ.log_heatKernel hu, KPZ.log_heatKernel hs, norm_neg] at hjoin ⊢
  linarith only [hjoin, hcost]

/-- Pointwise lower bound with the actual path endpoints and their two fresh buffers. -/
public theorem ae_pasted_join (i : ℕ) (hu : 2 ≤ u) (hus : u ≤ b - a)
    (hd : 0 < d) (hv : 0 < v) (hξ : IsRegularWhiteNoise ⊤ ξ μ)
    (hξ' : IsRegularWhiteNoise ⊤ ξ' P) (X Y : Ω → Plane) :
    let s := b - a
    let T := s + 2 * u
    let x (p : Ω) := X p - squareCentre i (squareIndex i (X p))
    let y (p : Ω) := Y p - squareCentre i (squareIndex i (Y p))
    ∀ᵐ p ∂(μ.prod P),
      coordinateHeight η d v ⊤ 0 u 0 (x p.1) (noiseConfig ξ' p.2) +
      coordinateHeight η d v ⊤ (u + s) T (y p.1) 0 (noiseConfig ξ' p.2) +
      freeHeight η d v ξ a b (X p.1) (Y p.1) p.1 +
      ‖Y p.1 - X p.1‖ ^ 2 / (2 * s) - (4 : ℝ) ^ (i + 1) / u -
      2 * Real.log (2 * Real.pi * u) - 1 / 3 -
      |coordinateJoinError η d v ⊤ (joinTimes s u) 0 0 (pastedConfig i a b u ξ ξ' X Y p)| ≤
        coordinateHeight η d v ⊤ 0 T 0 0 (pastedConfig i a b u ξ ξ' X Y p) := by
  let s := b - a
  let T := s + 2 * u
  let χ (m : EndIndices) := crossingSplice i a b u ξ ξ' m
  have hs : 2 ≤ s := hu.trans hus
  have hab : a + 2 ≤ b := by dsimp [s] at hs; linarith
  have hT : 0 + 2 ≤ T := by dsimp [T]; linarith
  have hl : 0 + 2 ≤ u := by linarith
  have hr : u + s + 2 ≤ T := by dsimp [T]; linarith
  have hwhite (m : EndIndices) : IsRegularWhiteNoise ⊤ (χ m) (μ.prod P) :=
    regular_crossingSplice i a b u m hξ hξ'
  have hj := ae_all_iff.2 (fun m : EndIndices => ae_join_three (hwhite m) η hd hv hs hu)
  have hc := ae_all_iff.2 (fun m : EndIndices =>
    ae_coordinateHeight η hd hv.le le_top hT (hwhite m).toIsWhiteNoise)
  have hleft := ae_all_iff.2 (fun m : EndIndices =>
    ae_crossing_buffer (η := η) (a := a) (b := b) i m hd hv.le hl hξ hξ' left_active_off)
  have hright := ae_all_iff.2 (fun m : EndIndices =>
    ae_crossing_buffer (η := η) i m hd hv.le hr hξ hξ' right_active_off)
  have hmid := ae_all_iff.2 (fun m : EndIndices => ae_crossing_middle i u hab m η hd hv.le hξ hξ')
  filter_upwards [hj, hc, hleft, hright, hmid] with p hj hc hleft hright hmid
  let x := X p.1 - squareCentre i (squareIndex i (X p.1))
  let y := Y p.1 - squareCentre i (squareIndex i (Y p.1))
  let m := indexPair i (X p.1) (Y p.1)
  have h := hj m x y
  have hm := hmid m (X p.1) (Y p.1)
  have hma : twoEndedHeight η d v (χ m) u (u + s) x y p =
      twoEndedHeight η d v ξ a b (X p.1) (Y p.1) p.1 :=
    hm.trans (height_precomp η d v ξ Prod.fst a b (X p.1) (Y p.1) p)
  unfold freeHeight at h ⊢
  rw [hleft m 0 x, hright m y 0, hma] at h
  have hs₁ : u + s - u = s := by ring
  have hs₂ : T - (u + s) = u := by dsimp [T]; ring
  rw [sub_zero, hs₁, hs₂, sub_zero, zero_sub, ← hc m 0 0] at h
  exact join_arith (by linarith : 0 < s) (by linarith : 0 < u) hus (X p.1) (Y p.1)
    _ _ _ _ _ h

end KPZ.PrescribedEnds
