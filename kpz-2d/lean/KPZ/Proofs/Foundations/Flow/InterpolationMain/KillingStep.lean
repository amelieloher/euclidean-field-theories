module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.TimeMoments

/-!
# The killing term in a weak time step

Expand the killing factor and move the time of the other factors inside the
integrated rate. The exponential expansion costs order `(t - s)^2`.
Changing the time of the other factors costs order `(t - s)^(3/2)`.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Interval

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {k : ℕ} {T : ℝ}

public theorem killing_step
    (μ : Fin k → Measure Path) [∀ a, IsFiniteMeasure (μ a)] (θ : Fin k → ℝ)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hcb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    {X : ℝ → Ω → ℝ} (hX : TimeMoments P T X) :
    let E := killing η d v ξ μ θ
    let Q := killingRate η d v ξ μ θ
    (fun q : TimeStep T => (∫ ω, (E q.finish ω - E q.start ω) * X q.finish ω ∂P) +
      ∫ r in q.start..q.finish, ∫ ω, Q r ω * (E r ω * X r ω) ∂P) =O[⊤] TimeStep.errorRate := by
  intro E Q
  have hE : TimeMoments P T E := killing_timeMoments μ θ hw hc hK hcb
  let s := TimeStep.start (T := T)
  let t := TimeStep.finish (T := T)
  let J (q : TimeStep T) (ω : Ω) := ∫ r in s q..t q, Q r ω
  let R (q : TimeStep T) (ω : Ω) := (E (t q) ω - E (s q) ω + E (s q) ω * J q ω) * X (t q) ω
  have hsI (q : TimeStep T) : s q ∈ Icc 0 T := ⟨q.start_nonneg, q.ordered.trans q.finish_le⟩
  have htI (q : TimeStep T) : t q ∈ Icc 0 T := ⟨q.start_nonneg.trans q.ordered, q.finish_le⟩
  have hXₜ := hX.size_at htI
  have hEₛ := hE.size_at hsI
  have hEₜ := hE.size_at htI
  have hR : MomentBound P R (fun q => ENNReal.ofReal (q.length ^ 2)) := by
    have h := (killing_moment_family (P := P) (T := T) μ θ hw hc hK hcb
      (s := s) (t := t) TimeStep.start_nonneg TimeStep.ordered TimeStep.finish_le).2.2.2
    simpa only [mul_one, Function.comp_apply, R, J, E, Q, s, t, TimeStep.length] using h.mul hXₜ
  have eR := (hR.integral_isBigO fun q => sq_nonneg q.length).trans TimeStep.isBigO_square
  let r (p : AcrossStep T) := p.1.2
  let s' (p : AcrossStep T) := s p.1.1
  let t' (p : AcrossStep T) := t p.1.1
  let ρ (p : AcrossStep T) := ENNReal.ofReal (Real.sqrt p.1.1.length)
  have hr (p : AcrossStep T) : r p ∈ Icc 0 T :=
    ⟨p.1.1.start_nonneg.trans p.2.1.le, p.2.2.trans p.1.1.finish_le⟩
  have hEΔ : MomentBound P (fun p ω => E (r p) ω - E (s' p) ω) ρ :=
    (hE.increment_at (s := s') (t := r) (fun p => p.1.1.start_nonneg) (fun p => p.2.1.le)
      (fun p => (hr p).2)).mono_rate fun p =>
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (sub_le_sub_right p.2.2 _))
  have hXΔ : MomentBound P (fun p ω => X (r p) ω - X (t' p) ω) ρ := by
    have h := (hX.increment_at (s := r) (t := t') (fun p => (hr p).1) (fun p => p.2.2)
      (fun p => p.1.1.finish_le)).mono_rate (b := ρ) fun p =>
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (sub_le_sub_left p.2.1.le _))
    simpa only [neg_sub] using h.neg
  have hΔ : MomentBound P (fun p ω => E (r p) ω * X (r p) ω - E (s' p) ω * X (t' p) ω) ρ :=
    MomentBound.mul_increment (hE.size_at (fun p => hsI p.1.1)) (hX.size_at hr) hEΔ hXΔ
  have hQ : MomentBound P (Q ∘ r) (fun _ => 1) :=
    (killing_moment_family μ θ hw hc hK hcb (s := r) (t := r) (fun p => (hr p).1)
      (fun _ => le_rfl) (fun p => (hr p).2)).2.1
  have hS : MomentBound P (fun p ω => Q (r p) ω *
      (E (r p) ω * X (r p) ω - E (s' p) ω * X (t' p) ω)) ρ := by
    simpa only [one_mul, Function.comp_apply] using hQ.mul hΔ
  refine (eR.add (across_step_isBigO hS)).congr_left fun q => ?_
  let U (p : ℝ × Ω) := Q p.1 p.2 * (E p.1 p.2 * X p.1 p.2)
  let V (p : ℝ × Ω) := Q p.1 p.2 * (E (s q) p.2 * X (t q) p.2)
  let L : Measure ℝ := volume.restrict (Ioc (s q) (t q))
  let j (p : Ioc (s q) (t q)) : AcrossStep T := ⟨(q, p), p.property⟩
  have hmQ : Measurable (Function.uncurry Q) := measurable_killingRate μ θ hw hc
  have hmU : Measurable U := hmQ.mul (hE.measurable.mul hX.measurable)
  have hmV : Measurable V := hmQ.mul (((hE.slice (s q)).mul (hX.slice (t q))).comp measurable_snd)
  have iU : Integrable U (L.prod P) := by
    have h : MomentBound P (fun p ω => U (r p, ω)) (fun _ => 1) := by
      simpa only [one_mul, Function.comp_apply, U] using hQ.mul ((hE.mul hX).size_at hr)
    exact integrable_slices measurableSet_Ioc hmU (h.reindex j)
  have iV : Integrable V (L.prod P) := by
    have h₀ : MomentBound P (fun p ω => E (s' p) ω * X (t' p) ω) (fun _ => 1) := by
      simpa only [one_mul, Function.comp_apply, s', t'] using
        (hE.size_at (fun p : AcrossStep T => hsI p.1.1)).mul
          (hX.size_at (fun p : AcrossStep T => htI p.1.1))
    have h : MomentBound P (fun p ω => Q (r p) ω * (E (s' p) ω * X (t' p) ω)) (fun _ => 1) := by
      simpa only [one_mul, Function.comp_apply] using hQ.mul h₀
    exact integrable_slices measurableSet_Ioc hmV (h.reindex j)
  have eV : (∫ ω, (E (s q) ω * J q ω) * X (t q) ω ∂P) =
      ∫ r, ∫ ω, V (r, ω) ∂P ∂L := calc
    _ = ∫ ω, ∫ r, V (r, ω) ∂L ∂P := by
      apply integral_congr_ae
      refine ae_of_all _ fun ω => ?_
      dsimp only [V, J]
      rw [intervalIntegral.integral_of_le q.ordered, integral_mul_const]
      ring
    _ = _ := (integral_integral_swap iV).symm
  have hiV' : Integrable (fun ω => (E (s q) ω * J q ω) * X (t q) ω) P := by
    have e (ω : Ω) : (∫ r, V (r, ω) ∂L) = (E (s q) ω * J q ω) * X (t q) ω := by
      dsimp only [V, J]
      rw [intervalIntegral.integral_of_le q.ordered, integral_mul_const]
      ring
    exact iV.integral_prod_right.congr (ae_of_all _ e)
  have iX : Integrable (fun ω => (E (t q) ω - E (s q) ω) * X (t q) ω) P :=
    ((hEₜ.sub hEₛ).mul hXₜ).integrable_at (i := q) (by simp)
  have eR' : (∫ ω, R q ω ∂P) = (∫ ω, (E (t q) ω - E (s q) ω) * X (t q) ω ∂P) +
      ∫ ω, (E (s q) ω * J q ω) * X (t q) ω ∂P := by
    simp only [R, add_mul]
    exact integral_add iX hiV'
  have eS : (∫ z in s q..t q, if hz : z ∈ Ioc (s q) (t q)
      then ∫ ω, Q z ω * (E z ω * X z ω - E (s q) ω * X (t q) ω) ∂P else 0) =
      (∫ z, ∫ ω, U (z, ω) ∂P ∂L) - ∫ z, ∫ ω, V (z, ω) ∂P ∂L := by
    rw [intervalIntegral.integral_of_le q.ordered, ← integral_sub iU.integral_prod_left
      iV.integral_prod_left]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (s q) (t q)) measurableSet_Ioc,
      iU.prod_right_ae, iV.prod_right_ae] with z hz h₁ h₂
    rw [dite_eq_left hz]
    simp only [mul_sub]
    exact integral_sub h₁ h₂
  change (∫ ω, R q ω ∂P) + _ = _
  rw [eR', eS, eV, intervalIntegral.integral_of_le q.ordered]
  change _ = (∫ ω, (E (t q) ω - E (s q) ω) * X (t q) ω ∂P) + ∫ z, ∫ ω, U (z, ω) ∂P ∂L
  ring

end KPZ.Foundations.InterpolationMain
