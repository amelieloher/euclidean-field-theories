module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.PathComparison

/-!
# Comparing a frozen integral to a running test

Apply Fubini to the frozen path integral and estimate the difference between
the two time slices before integrating over the time step.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Interval

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ} {T : ℝ}

/-- The expectation of a frozen test integrated over the step differs from its
running counterpart by the local error. The frozen weight time can also be the
last time of the step, as in the contribution of the deterministic time derivative. -/
public theorem weighted_test_integral_comparison (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    {u : TimeStep T → ℝ} (hu : ∀ q, u q ∈ Icc q.start q.finish)
    {G : TimeStep T → ℝ → (Fin n → Path) → ℝ} {H : ℝ → (Fin n → Path) → ℝ}
    (hG : ∀ q, Measurable (Function.uncurry (G q))) (hH : Measurable (Function.uncurry H))
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ p : AcrossStep T, ∀ X, ‖G p.1.1 p.1.2 X‖ ≤ B ∧ ‖H p.1.2 X‖ ≤ B)
    (hGH : ∀ p : AcrossStep T, ∀ X,
      ‖G p.1.1 p.1.2 X - H p.1.2 X‖ ≤ D * Real.sqrt p.1.1.length)
    {Z : TimeStep T → Ω → ℝ} {Y : ℝ → Ω → ℝ}
    (hmZ : ∀ q, Measurable (Z q)) (hmY : Measurable (Function.uncurry Y))
    (hZ : MomentBound P Z (fun _ => 1))
    (hY : MomentBound P (fun p : AcrossStep T => Y p.1.2) (fun _ => 1))
    (hZY : MomentBound P (fun (p : AcrossStep T) ω => Z p.1.1 ω - Y p.1.2 ω)
      (fun p => ENNReal.ofReal (Real.sqrt p.1.1.length))) :
    (fun q => (∫ ω, Z q ω * testAt η d v ξ (u q) Λ
        (fun X => ∫ r in q.start..q.finish, G q r X) ω ∂P) -
      ∫ r in q.start..q.finish, ∫ ω, Y r ω * testAt η d v ξ r Λ (H r) ω ∂P) =O[⊤]
      TimeStep.errorRate := by
  let s (p : AcrossStep T) := p.1.1.start
  let t (p : AcrossStep T) := p.1.2
  let u' (p : AcrossStep T) := u p.1.1
  let ρ (p : AcrossStep T) := ENNReal.ofReal (Real.sqrt p.1.1.length)
  let A (p : AcrossStep T) := testAt η d v ξ (u p.1.1) Λ (G p.1.1 p.1.2)
  let A' (p : AcrossStep T) := testAt η d v ξ (t p) Λ (H (t p))
  let Z' (p : AcrossStep T) := Z p.1.1
  let Y' (p : AcrossStep T) := Y p.1.2
  have hs (p : AcrossStep T) : 0 ≤ s p := p.1.1.start_nonneg
  have hst (p : AcrossStep T) : s p ≤ t p := p.2.1.le
  have hsv (p : AcrossStep T) : s p ≤ u' p := (hu p.1.1).1
  have ht (p : AcrossStep T) : t p ≤ T := p.2.2.trans p.1.1.finish_le
  have hvT (p : AcrossStep T) : u' p ≤ T := (hu p.1.1).2.trans p.1.1.finish_le
  have hmg (p : AcrossStep T) : Measurable (G p.1.1 p.1.2) := by
    change Measurable (Function.uncurry (G p.1.1) ∘ Prod.mk p.1.2)
    exact (hG p.1.1).comp measurable_prodMk_left
  have hmh (p : AcrossStep T) : Measurable (H (t p)) := by
    change Measurable (Function.uncurry H ∘ Prod.mk (t p))
    exact hH.comp measurable_prodMk_left
  have hA : MomentBound P A (fun _ => 1) :=
    (test_moment_family (η := η) hξ hd hv hdl Λ hT hs hsv hvT hmg
      (D := fun _ => B) (fun _ => hB) (fun p X => (hb p X).1)).1.scale_rate
        (D := B.toNNReal) fun _ => by rw [ENNReal.ofNNReal_toNNReal, mul_one]
  have hA' : MomentBound P A' (fun _ => 1) :=
    (test_moment_family (η := η) hξ hd hv hdl Λ hT hs hst ht hmh
      (D := fun _ => B) (fun _ => hB) (fun p X => (hb p X).2)).1.scale_rate
        (D := B.toNNReal) fun _ => by rw [ENNReal.ofNNReal_toNNReal, mul_one]
  have hFrozen := (test_moment_family (η := η) hξ hd hv hdl Λ hT hs hsv hvT hmh
    (D := fun _ => B) (fun _ => hB) (fun p X => (hb p X).2)).2
  have hRunning := (test_moment_family (η := η) hξ hd hv hdl Λ hT hs hst ht hmh
    (D := fun _ => B) (fun _ => hB) (fun p X => (hb p X).2)).2
  have hShift := (test_moment_family (η := η) hξ hd hv hdl Λ hT hs hsv hvT
    (G := fun p X => G p.1.1 p.1.2 X - H (t p) X) (fun p => (hmg p).sub (hmh p))
    (D := fun p => D * Real.sqrt p.1.1.length) (fun _ => mul_nonneg hD (Real.sqrt_nonneg _))
    hGH).1
  have hF : MomentBound P (fun p ω => testAt η d v ξ (u' p) Λ (H (t p)) ω -
      testAt η d v ξ (s p) Λ (H (t p)) ω) ρ :=
    hFrozen.scale_rate (D := B.toNNReal) fun p => by
      rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (sub_le_sub_right (hu p.1.1).2 _)) hB)
  have hR : MomentBound P (fun p ω => A' p ω -
      testAt η d v ξ (s p) Λ (H (t p)) ω) ρ :=
    hRunning.scale_rate (D := B.toNNReal) fun p => by
      rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (sub_le_sub_right p.2.2 _)) hB)
  have hS : MomentBound P (fun p => testAt η d v ξ (u' p) Λ
      (fun X => G p.1.1 p.1.2 X - H (t p) X)) ρ :=
    hShift.scale_rate (D := D.toNNReal) fun p => by
      rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul hD]
  have hΔ : MomentBound P (fun p ω => A p ω - A' p ω) ρ := by
    refine ((hS.add hF).sub hR).congr fun p => ?_
    have hV : 0 ≤ u' p := (hs p).trans (hsv p)
    filter_upwards [(integrable_tupleWeight_prod hξ hd hv hdl Λ hV).prod_left_ae]
      with ω hω
    rw [test_sub hω (hmg p) (hmh p) (fun X => (hb p X).1) (fun X => (hb p X).2)]
    dsimp only [A, A', u', t]
    ring
  have hZ' : MomentBound P Z' (fun _ => 1) := hZ.reindex fun (p : AcrossStep T) => p.1.1
  have hE := MomentBound.mul_increment hY hA hZY hΔ
  refine (across_step_isBigO hE).congr_left fun q => ?_
  let J (p : ℝ × Ω) := Z q p.2 * testAt η d v ξ (u q) Λ (G q p.1) p.2
  let J' (p : ℝ × Ω) := Y p.1 p.2 * testAt η d v ξ p.1 Λ (H p.1) p.2
  let L : Measure ℝ := volume.restrict (Ioc q.start q.finish)
  let j (p : Ioc q.start q.finish) : AcrossStep T := ⟨(q, p), p.property⟩
  let g (p : (ℝ × Ω) × (Fin n → Path)) := (p.1.1, p.2)
  have hg : Measurable g := measurable_fst.fst.prodMk measurable_snd
  have hmG : Measurable (Function.uncurry (fun p : ℝ × Ω => G q p.1)) := by
    change Measurable (Function.uncurry (G q) ∘ g)
    exact (hG q).comp hg
  have hmH : Measurable (Function.uncurry (fun p : ℝ × Ω => H p.1)) := by
    change Measurable (Function.uncurry H ∘ g)
    exact hH.comp hg
  have hmJ : Measurable J := ((hmZ q).comp measurable_snd).mul
    (measurable_pathTest hw Λ measurable_const measurable_snd hmG)
  have hmJ' : Measurable J' := hmY.mul (measurable_pathTest hw Λ measurable_fst measurable_snd hmH)
  have iJ : Integrable J (L.prod P) := by
    apply integrable_slices measurableSet_Ioc hmJ
    have hm : MomentBound P (fun p ω => Z' p ω * A p ω) (fun _ => 1) := by
      simpa only [one_mul] using hZ'.mul hA
    exact hm.reindex j
  have iJ' : Integrable J' (L.prod P) := by
    apply integrable_slices measurableSet_Ioc hmJ'
    have hm : MomentBound P (fun p ω => Y' p ω * A' p ω) (fun _ => 1) := by
      simpa only [one_mul] using hY.mul hA'
    exact hm.reindex j
  have hfub := weighted_test_time_integral hξ hd hv hdl hw Λ q.ordered
    (q.start_nonneg.trans (hu q).1) (hG q) hB (fun r hr X => (hb ⟨(q, r), hr⟩ X).1)
    (hmZ q) (hZ.reindex fun (_ : Unit) => q)
  rw [hfub]
  simp only [intervalIntegral.integral_of_le q.ordered]
  change (∫ r, (if hr : r ∈ Ioc q.start q.finish then
      ∫ ω, J (r, ω) - J' (r, ω) ∂P else 0) ∂L) =
    (∫ r, ∫ ω, J (r, ω) ∂P ∂L) - ∫ r, ∫ ω, J' (r, ω) ∂P ∂L
  rw [← integral_sub iJ.integral_prod_left iJ'.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc q.start q.finish) measurableSet_Ioc,
    iJ.prod_right_ae, iJ'.prod_right_ae] with r hr h₁ h₂
  rw [dite_eq_left hr, integral_sub h₁ h₂]

/-- A bounded running test multiplied by a coefficient with uniform moments
is integrable in time and noise together. -/
public theorem running_test_integrable (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {G : ℝ → (Fin n → Path) → ℝ}
    (hG : Measurable (Function.uncurry G)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r ∈ Icc 0 T, ∀ X, ‖G r X‖ ≤ B)
    {Y : ℝ → Ω → ℝ} (hmY : Measurable (Function.uncurry Y))
    (hY : MomentBound P (fun r : Icc (0 : ℝ) T => Y r) (fun _ => 1)) :
    Integrable (fun p : ℝ × Ω => Y p.1 p.2 * testAt η d v ξ p.1 Λ (G p.1) p.2)
      ((volume.restrict (Icc 0 T)).prod P) := by
  let f (p : ℝ × Ω) := Y p.1 p.2 * testAt η d v ξ p.1 Λ (G p.1) p.2
  let g (p : (ℝ × Ω) × (Fin n → Path)) := (p.1.1, p.2)
  have hg : Measurable g := measurable_fst.fst.prodMk measurable_snd
  have hmG : Measurable (Function.uncurry (fun p : ℝ × Ω => G p.1)) := by
    change Measurable (Function.uncurry G ∘ g)
    exact hG.comp hg
  have hm : Measurable f := hmY.mul (measurable_pathTest hw Λ measurable_fst measurable_snd hmG)
  have hG' (r : Icc 0 T) : Measurable (G r) := by
    change Measurable (Function.uncurry G ∘ Prod.mk (r : ℝ))
    exact hG.comp measurable_prodMk_left
  have hA := (test_moment_family (η := η) hξ hd hv hdl Λ hT
    (s := fun r : Icc 0 T => r) (t := fun r : Icc 0 T => r)
    (fun r => r.2.1) (fun _ => le_rfl) (fun r => r.2.2)
    hG' (D := fun _ => B) (fun _ => hB) (fun r X => hb r r.2 X)).1
  have hA' := hA.scale_rate (b := fun _ => 1) (D := B.toNNReal) fun _ => by
    rw [ENNReal.ofNNReal_toNNReal, mul_one]
  refine integrable_slices measurableSet_Icc hm ?_
  simpa only [one_mul] using hY.mul hA'

end KPZ.Foundations.InterpolationMain
