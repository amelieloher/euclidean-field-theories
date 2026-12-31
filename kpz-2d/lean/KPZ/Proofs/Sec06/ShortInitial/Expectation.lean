module

public import KPZ.Proofs.Sec06.ShortInitial.Moments

/-! Expectation of the polynomial replacement and uniform error in variation. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

private theorem average_bound {α : Type} [MeasurableSpace α] {M : Measure α}
    {E H Z : α → ℝ} {C B u : ℝ} (k q n : ℕ) (hq : q ≤ n)
    (hu : 0 < u) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hE : Integrable E M) (hH : Integrable (fun z => H z ^ 2) M)
    (hZ : Integrable (fun z => Z z ^ (4*k+4)) M)
    (hH' : (∫ z, H z ^ 2 ∂M) ≤ B) (hZ' : (∫ z, Z z ^ (4*k+4) ∂M) ≤ C * u^(2*k+2))
    (hb : ∀ᵐ z ∂M, |E z| ≤ q * |H z| * |Z z|^(2*k+2)) :
    |∫ z, E z ∂M| ≤ n * (B+C) * u^(k+1) := by
  let t := u^(k+1)
  have ht : 0 < t := pow_pos hu _
  have ht' : u^(2*k+2) = t^2 := by unfold t; rw [← pow_mul]; congr 1; omega
  have hpt : ∀ᵐ z ∂M, t * |E z| ≤ (q : ℝ) * (t^2 * H z ^ 2 + Z z ^ (4*k+4)) := by
    filter_upwards [hb] with z hz
    refine (mul_le_mul_of_nonneg_left hz ht.le).trans ?_
    have hs : (|Z z|^(2*k+2))^2 = Z z ^ (4*k+4) := by
      rw [← pow_mul, show (2*k+2)*2 = 4*k+4 by omega]
      exact (show Even (4*k+4) from ⟨2*k+2, by omega⟩).pow_abs _
    rw [show t * (q * |H z| * |Z z|^(2*k+2)) =
        (q : ℝ) * ((t * |H z|) * |Z z|^(2*k+2)) by ring]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := sq_nonneg (t * |H z| - |Z z|^(2*k+2))
    rw [sub_sq, mul_pow, sq_abs, hs] at h
    linarith only [h, show 0 ≤ t^2 * H z^2 by positivity,
      show 0 ≤ Z z^(4*k+4) from hs ▸ sq_nonneg _]
  have hi := integral_mono_ae (hE.abs.const_mul t)
    (((hH.const_mul (t^2)).add hZ).const_mul (q : ℝ)) hpt
  simp only [Pi.add_apply, integral_const_mul, integral_add (hH.const_mul (t^2)) hZ] at hi
  rw [ht'] at hZ'
  apply le_of_mul_le_mul_left _ ht
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) ht.le).trans (hi.trans ?_)
  calc
    _ ≤ (n : ℝ) * (t^2 * B + C * t^2) := by
      refine mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hH' (sq_nonneg t)) hZ') (Nat.cast_nonneg q) |>.trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
    _ = _ := by unfold t; ring

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v T u C : ℝ} {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

private theorem bounded_observation {a : ObservationShape} {ν : PositionMeasures a.positions}
    (hν : IsObservation η d v μ P ξ T a ν)
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) (hp : IsPeriodicTest l f)
    {M : ℝ} (hM : 0 < M) (hb : ∀ X, |f X| ≤ M) :
    Integrable (observationSampleIntegral η d v ξ T a f) (observationInputLaw μ P) ∧
    integrateSigned ν f = ∫ z, observationSampleIntegral η d v ξ T a f z ∂observationInputLaw μ P := by
  obtain ⟨hi,he⟩ := hν.2 (fun X => M⁻¹ * f X) (measurable_const.mul hf)
    (fun β hβ X => congrArg (M⁻¹ * ·) (hp β hβ X)) (fun X => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM, mul_one]
      exact hb X)
  have hs : observationSampleIntegral η d v ξ T a (fun X => M⁻¹ * f X) =
      fun z => M⁻¹ * observationSampleIntegral η d v ξ T a f z := by
    funext z
    unfold observationSampleIntegral
    rw [integral_const_mul, mul_left_comm]
  rw [hs] at hi he
  rw [signed_mul, integral_const_mul] at he
  refine ⟨?_, mul_left_cancel₀ (inv_ne_zero hM.ne') he⟩
  have hh := hi.const_mul M
  simpa only [mul_inv_cancel_left₀ hM.ne'] using hh

public theorem expectation_bound (hl : 1 ≤ l) (hlt : l < ⊤) (hT : T ∈ Icc 0 1)
    (a : ObservationShape) (k n : ℕ) (ha : a.size ≤ n) (hu : 0 < u)
    (hC : 0 ≤ C) {B : ℝ} (hB : 0 ≤ B)
    (hprob : ∀ᵐ z ∂observationInputLaw μ P,
      IsPeriodic l z.1 ∧ ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i))
    (hH : Integrable (fun z => heightFactor η d v ξ T a z ^ 2) (observationInputLaw μ P) ∧
      (∫ z, heightFactor η d v ξ T a z ^ 2 ∂observationInputLaw μ P) ≤ B)
    (hZ : Integrable (fun z => (normalizer l T z.1 - 1)^(4*k+4)) (observationInputLaw μ P) ∧
      (∫ z, (normalizer l T z.1 - 1)^(4*k+4) ∂observationInputLaw μ P) ≤ C * u^(2*k+2))
    {ρ : PositionMeasures a.positions} (hρ : IsObservation η d v μ P ξ T a ρ)
    (ν : ∀ s, PositionMeasures (augmented a s).positions)
    (hν : ∀ s ∈ terms a k, IsObservation η d v μ P ξ T (augmented a s) (ν s))
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) (hp : IsPeriodicTest l f)
    (hb : ∀ X, |f X| ≤ 1) :
    |integrateSigned ρ f - integrateSigned (assemble a k l T ν) f| ≤ n * (B+C) * u^(k+1) := by
  let g (s : ℕ) := fun X => weight a s l T X * f (forget a s X)
  let Y (s : ℕ) := observationSampleIntegral η d v ξ T (augmented a s) (g s)
  let M := observationInputLaw μ P
  have hY (s) (hs : s ∈ terms a k) :
      Integrable (Y s) M ∧ integrateSigned (ν s) (g s) = ∫ z, Y s z ∂M := by
    obtain ⟨hm, hper, hbound⟩ := lifted_test a s hl hT hf hp hb
    exact bounded_observation (hν s hs) hm hper (by positivity) hbound
  have hI (s) (hs : s ∈ terms a k) : Integrable (fun z => scalar a k s * Y s z) M :=
    (hY s hs).1.const_mul _
  have he : integrateSigned (assemble a k l T ν) f =
      ∫ z, ∑ s ∈ terms a k, scalar a k s * Y s z ∂M := by
    rw [assemble_integral a k hl T ν hf hb, integral_finsetSum _ hI]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [integral_const_mul]
    exact congrArg (scalar a k s * ·) (hY s hs).2
  obtain ⟨hi, hv⟩ := hρ.2 f hf hp hb
  rw [he, hv, ← integral_sub hi (integrable_finsetSum _ hI)]
  have hq : a.initialShort ≤ n := by
    unfold ObservationShape.size ObservationShape.positions at ha
    omega
  exact average_bound (H := heightFactor η d v ξ T a) (Z := fun z => normalizer l T z.1 - 1)
    k _ _ hq hu hC hB (hi.sub (integrable_finsetSum _ hI)) hH.1 hZ.1 hH.2 hZ.2
    (hprob.mono fun _ hz => sample_replacement hl hlt hT a k hz hf hp hb)

end KPZ.ShortInitial
