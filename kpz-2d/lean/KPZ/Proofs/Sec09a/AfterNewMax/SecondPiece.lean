module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Statements.Foundations.Transform
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Sec09a.Box.Select
import KPZ.Proofs.Sec09a.Box.Slabs

/-!
# Lemma 9.16: the last piece `[t-s,t]` has the law of `[0,s]`

From the proof of Lemma 9.16, with (8.8)
(Section 8.3, `Foundations.TwoEndedInvariance`): time shift by `t₀`, and the shear,
which moves the start of a piece at no cost for the (non-free) height `𝔉`.

* `shift_exceed_prob`: the probability that a continuous field exceeds a level somewhere on a set of
  end points does not change under the time shift (a dense sequence of the set and the finite
  families of `TwoEndedInvariance`).
* `shear_prob`: the height `𝔉_{t₀,t₀+s}(x,y)` has the law of `𝔉_{0,s}(0,0)`, for all `x, y`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.AfterNewMax

/-- The time shift preserves the probability that the field exceeds a level on a set of ends. -/
theorem shift_exceed_prob {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) {s : ℝ} (hs : 2 ≤ s) (t₀ : ℝ) (U : Set (Plane × Plane))
    (hU : U.Nonempty) (L : ℝ) :
    P {ω | ∃ z ∈ U, L < twoEndedHeight η d v ξ t₀ (t₀ + s) z.1 z.2 ω} =
      P {ω | ∃ z ∈ U, L < twoEndedHeight η d v ξ 0 s z.1 z.2 ω} := by
  obtain ⟨e, he, hdense⟩ := Box.exists_dense_seq_exceed U hU
  have hcont : ∀ a b : ℝ, a + 2 ≤ b → ∀ ω, Continuous fun z : Plane × Plane =>
      twoEndedHeight η d v ξ a b z.1 z.2 ω := fun a b hab ω =>
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.2.2 ω
  have hmeas : ∀ a b : ℝ, a + 2 ≤ b → ∀ z : Plane × Plane,
      Measurable fun ω => twoEndedHeight η d v ξ a b z.1 z.2 ω := fun a b hab z =>
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.1 z.1 z.2
  have hset : ∀ a b : ℝ, a + 2 ≤ b → {ω | ∃ z ∈ U, L < twoEndedHeight η d v ξ a b z.1 z.2 ω} =
      ⋃ N : ℕ, {ω | ∃ j < N, L < twoEndedHeight η d v ξ a b (e j).1 (e j).2 ω} := by
    intro a b hab
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hlt⟩
      obtain ⟨m, hm⟩ := hdense _ (hcont a b hab ω) L ⟨z, hz, hlt⟩
      exact ⟨m + 1, m, Nat.lt_succ_self m, hm⟩
    · rintro ⟨N, j, -, hj⟩
      exact ⟨e j, he j, hj⟩
  have hmono : ∀ a b : ℝ, Monotone fun N : ℕ =>
      {ω | ∃ j < N, L < twoEndedHeight η d v ξ a b (e j).1 (e j).2 ω} := by
    intro a b N N' hNN' ω ⟨j, hj, h⟩
    exact ⟨j, lt_of_lt_of_le hj hNN', h⟩
  have hfin : ∀ N : ℕ, P {ω | ∃ j < N, L < twoEndedHeight η d v ξ t₀ (t₀ + s) (e j).1 (e j).2 ω} =
      P {ω | ∃ j < N, L < twoEndedHeight η d v ξ 0 s (e j).1 (e j).2 ω} := by
    intro N
    have hinv := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ 0 0 t₀ N
      (fun _ => 0) (fun _ => s) (fun k => (e k).1) (fun k => (e k).2) (fun _ => by linarith)).1
    have hF : (fun ω (k : Fin N) => twoEndedHeight η d v ξ (0 + t₀) (s + t₀)
        ((e k).1 + 0 + (0 : ℝ) • (0 : Plane)) ((e k).2 + 0 + s • (0 : Plane)) ω) =
        fun ω (k : Fin N) => twoEndedHeight η d v ξ t₀ (t₀ + s) (e k).1 (e k).2 ω := by
      funext ω k
      simp [add_comm]
    simp only [hF] at hinv
    have hm1 : Measurable fun ω (k : Fin N) => twoEndedHeight η d v ξ t₀ (t₀ + s) (e k).1 (e k).2 ω :=
      measurable_pi_iff.2 fun k => hmeas t₀ (t₀ + s) (by linarith) (e k)
    have hm2 : Measurable fun ω (k : Fin N) => twoEndedHeight η d v ξ 0 s (e k).1 (e k).2 ω :=
      measurable_pi_iff.2 fun k => hmeas 0 s (by linarith) (e k)
    have hS : MeasurableSet {f : Fin N → ℝ | ∃ k : Fin N, L < f k} :=
      by
        rw [show {f : Fin N → ℝ | ∃ k : Fin N, L < f k} = ⋃ k : Fin N, {f : Fin N → ℝ | L < f k} by
          ext; simp]
        exact MeasurableSet.iUnion fun k => measurableSet_lt measurable_const (measurable_pi_apply k)
    have := congrArg (fun μ => μ {f : Fin N → ℝ | ∃ k : Fin N, L < f k}) hinv
    simp only [Measure.map_apply hm1 hS, Measure.map_apply hm2 hS] at this
    have e1 : (fun ω (k : Fin N) => twoEndedHeight η d v ξ t₀ (t₀ + s) (e k).1 (e k).2 ω) ⁻¹'
        {f : Fin N → ℝ | ∃ k : Fin N, L < f k} =
        {ω | ∃ j < N, L < twoEndedHeight η d v ξ t₀ (t₀ + s) (e j).1 (e j).2 ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, k.2, hk⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩⟩
    have e2 : (fun ω (k : Fin N) => twoEndedHeight η d v ξ 0 s (e k).1 (e k).2 ω) ⁻¹'
        {f : Fin N → ℝ | ∃ k : Fin N, L < f k} =
        {ω | ∃ j < N, L < twoEndedHeight η d v ξ 0 s (e j).1 (e j).2 ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, k.2, hk⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩⟩
    rw [e1, e2] at this
    exact this
  rw [hset t₀ (t₀ + s) (by linarith), hset 0 s (by linarith),
    (hmono t₀ (t₀ + s)).measure_iUnion, (hmono 0 s).measure_iUnion]
  exact iSup_congr hfin

/-- The height of a piece of length `s` has the law of `𝔉_s`, whatever the position and the ends. -/
theorem shear_prob {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) {s : ℝ} (hs : 2 ≤ s) (t₀ : ℝ) (x y : Plane) (L : ℝ) :
    P {ω | L ≤ twoEndedHeight η d v ξ t₀ (t₀ + s) x y ω} =
      P {ω | L ≤ twoEndedHeight η d v ξ 0 s 0 0 ω} := by
  have h := Box.height_event_law (η := η) hd hv (le_top : ENNReal.ofReal d ≤ ⊤) hξ
    (s := t₀) (t := t₀ + s) (by linarith) x y (S := Set.Ici L) measurableSet_Ici
  rw [add_sub_cancel_left] at h
  exact h

end KPZ.AfterNewMax
