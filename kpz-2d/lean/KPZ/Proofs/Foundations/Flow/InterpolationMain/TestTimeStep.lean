module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.TimeMoments
import KPZ.Proofs.Foundations.Flow.InterpolationMain.IntegralComparison

/-!
# The change of the deterministic test

Use the backward integral equation for the test with the path weights fixed
at the end of the step, then replace the frozen coefficients by their running
values.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Interval

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ} {T : ℝ}

public theorem test_time_step (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    {F B : ℝ → (Fin n → Path) → ℝ}
    (hmF : Measurable (Function.uncurry F)) (hmB : Measurable (Function.uncurry B))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ t ∈ Icc 0 T, ∀ X, ‖F t X‖ ≤ C ∧ ‖B t X‖ ≤ C)
    (hF : ∀ t ∈ Icc 0 T, ∀ X, F t X = F T X + ∫ r in t..T, B r X)
    {E V : ℝ → Ω → ℝ} (hE : TimeMoments P T E) (hV : TimeMoments P T V) :
    let L := fun r ω => (E r ω * V r ω) * testAt η d v ξ r Λ (B r) ω
    Integrable (Function.uncurry L) ((volume.restrict (Icc 0 T)).prod P) ∧
    (fun q : TimeStep T => (∫ ω, (E q.start ω * V q.finish ω) *
      (testAt η d v ξ q.finish Λ (F q.finish) ω - testAt η d v ξ q.finish Λ (F q.start) ω) ∂P) +
      ∫ r in q.start..q.finish, ∫ ω, L r ω ∂P) =O[⊤] TimeStep.errorRate := by
  intro L
  let Z (q : TimeStep T) (ω : Ω) := E q.start ω * V q.finish ω
  let Y (r : ℝ) (ω : Ω) := E r ω * V r ω
  have hY : TimeMoments P T Y := hE.mul hV
  refine ⟨running_test_integrable hξ hd hv hdl hT hw Λ hmB hC
    (fun r hr X => (hBound r hr X).2) hY.measurable hY.size, ?_⟩
  have hsI (q : TimeStep T) : q.start ∈ Icc 0 T := ⟨q.start_nonneg, q.ordered.trans q.finish_le⟩
  have htI (q : TimeStep T) : q.finish ∈ Icc 0 T := ⟨q.start_nonneg.trans q.ordered, q.finish_le⟩
  have hrI (p : AcrossStep T) : p.1.2 ∈ Icc 0 T :=
    ⟨p.1.1.start_nonneg.trans p.2.1.le, p.2.2.trans p.1.1.finish_le⟩
  have hZ : MomentBound P Z (fun _ => 1) := by
    simpa only [one_mul, Function.comp_apply, Z] using (hE.size_at hsI).mul (hV.size_at htI)
  let ρ (p : AcrossStep T) := ENNReal.ofReal (Real.sqrt p.1.1.length)
  have he : MomentBound P (fun (p : AcrossStep T) ω => E p.1.1.start ω - E p.1.2 ω) ρ := by
    have hh := (hE.increment_at (s := fun p : AcrossStep T => p.1.1.start)
      (t := fun p => p.1.2) (fun p => p.1.1.start_nonneg) (fun p => p.2.1.le)
      (fun p => (hrI p).2)).mono_rate (b := ρ) (fun p =>
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (sub_le_sub_right p.2.2 _)))
    simpa only [neg_sub] using hh.neg
  have hval : MomentBound P (fun (p : AcrossStep T) ω => V p.1.1.finish ω - V p.1.2 ω) ρ :=
    (hV.increment_at (s := fun p : AcrossStep T => p.1.2) (t := fun p => p.1.1.finish)
      (fun p => (hrI p).1) (fun p => p.2.2) (fun p => p.1.1.finish_le)).mono_rate fun p =>
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (sub_le_sub_left p.2.1.le _))
  have hZY : MomentBound P (fun (p : AcrossStep T) ω => Z p.1.1 ω - Y p.1.2 ω) ρ :=
    MomentBound.mul_increment (hE.size_at hrI) (hV.size_at (fun p => htI p.1.1)) he hval
  have h := weighted_test_integral_comparison hξ hd hv hdl hT hw Λ
    (u := TimeStep.finish) (fun q => ⟨q.ordered, le_rfl⟩)
    (G := fun _ => B) (H := B) (fun _ => hmB) hmB hC (D := 0) le_rfl
    (fun p X => ⟨(hBound p.1.2 (hrI p) X).2, (hBound p.1.2 (hrI p) X).2⟩)
    (fun _ _ => by simp) (fun q => (hE.slice q.start).mul (hV.slice q.finish))
    hY.measurable hZ (hY.size_at hrI) hZY
  refine (isBigO_neg_left.mpr h).congr_left fun q => ?_
  have hEq : (∫ ω, Z q ω *
      (testAt η d v ξ q.finish Λ (F q.finish) ω - testAt η d v ξ q.finish Λ (F q.start) ω) ∂P) =
      -(∫ ω, Z q ω * testAt η d v ξ q.finish Λ
        (fun X => ∫ r in q.start..q.finish, B r X) ω ∂P) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [(integrable_tupleWeight_prod hξ hd hv hdl Λ (htI q).1).prod_left_ae]
      with ω hω
    have hm (r : ℝ) : Measurable (F r) := by
      change Measurable (Function.uncurry F ∘ Prod.mk r)
      exact hmF.comp measurable_prodMk_left
    rw [← test_sub hω (hm q.finish) (hm q.start)
      (fun X => (hBound _ (htI q) X).1) (fun X => (hBound _ (hsI q) X).1)]
    simp_rw [backward_integral_increment hmB (fun r hr X => (hBound r hr X).2) hF
      q.start_nonneg q.ordered q.finish_le]
    have hneg := testAt_const_mul (ξ := ξ) (η := η) (d := d) (v := v) Λ q.finish ω (-1)
      (fun X => ∫ r in q.start..q.finish, B r X)
    simp only [neg_one_mul] at hneg
    rw [hneg, mul_neg]
  change -((∫ ω, Z q ω * testAt η d v ξ q.finish Λ
      (fun X => ∫ r in q.start..q.finish, B r X) ω ∂P) -
    ∫ r in q.start..q.finish, ∫ ω, L r ω ∂P) = _
  rw [hEq]
  ring

end KPZ.Foundations.InterpolationMain
